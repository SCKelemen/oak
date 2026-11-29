package typechecker

// Layout introspection, compile-time assertion, and code addresses
// (docs/spec/40-records.md §6b, docs/spec/94-assembler.md §7):
//
//	size_of[T]()          u32 — the size of a record, tagged union or primitive
//	align_of[T]()         u32 — its alignment
//	offset_of[T](field)   u32 — a declared field's offset
//	static_assert(cond)   compile-time: cond is a constant over the above
//	address_of(f)         u64 — the code address of an asm-backed function
//
// The checker rewrites the indexed spellings to plain identifiers and
// records the queried type position-keyed (the resolution pattern of
// typechecker/mono.go), so lowering never sees an index to rewrite. The
// numbers are Oak's: the compiler's layout model answers every recorded
// query after checking (AnswerLayoutQueries, compiler/layout_queries.go),
// the interpreter and the static_assert stage read the answers
// (LayoutValue), and the C backend, which emits sizeof/_Alignof/offsetof
// over the emitted type, holds the C compiler to each of them
// (AnsweredLayoutQueries).

import (
	"sort"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// LayoutQuery is one recorded size_of/align_of/offset_of resolution.
type LayoutQuery struct {
	Kind     string // "size_of" | "align_of" | "offset_of"
	TypeName string // declared record name (or instantiation) or primitive
	Record   bool   // TypeName is a declared record (emitted struct)
	Field    string // offset_of only
	// Value is the number Oak's layout model gives the query, in bytes,
	// once Answered is set (AnswerLayoutQueries). A query over a type the
	// model cannot place stays unanswered.
	Value    uint32
	Answered bool
}

// LayoutQueryAt reports the recorded query for a rewritten builtin call.
func (tc *TypeChecker) LayoutQueryAt(tok token.Token) (LayoutQuery, bool) {
	query, ok := tc.layoutQueries[positionKey(tok)]
	return query, ok
}

// AnswerLayoutQueries gives every recorded query the number answer computes
// for it (docs/spec/40-records.md section 6b). answer is Oak's layout model
// and reports false for a type it cannot place; it sees each query without
// any earlier answer, and must not depend on the order of the calls.
func (tc *TypeChecker) AnswerLayoutQueries(answer func(LayoutQuery) (uint32, bool)) {
	for key, query := range tc.layoutQueries {
		query.Value, query.Answered = 0, false
		if value, ok := answer(query); ok {
			query.Value, query.Answered = value, true
		}
		tc.layoutQueries[key] = query
	}
}

// LayoutValue reports the layout model's number for the query recorded at a
// rewritten builtin's callee token: what size_of, align_of and offset_of
// evaluate to in the interpreter (object.Environment.SetCheckedTypes).
func (tc *TypeChecker) LayoutValue(tok token.Token) (uint32, bool) {
	query, ok := tc.layoutQueries[positionKey(tok)]
	return query.Value, ok && query.Answered
}

// AnsweredLayoutQuery is one distinct answered query, with a callee token
// it was recorded at: LayoutQueryAt of that token is the query.
type AnsweredLayoutQuery struct {
	Query LayoutQuery
	Token token.Token
}

// AnsweredLayoutQueries lists every distinct answered query once, ordered
// by type, kind and field, for the C backend's agreement assertions: one
// per number the model gave, however many places asked for it.
func (tc *TypeChecker) AnsweredLayoutQueries() []AnsweredLayoutQuery {
	type identity struct {
		kind, typeName, field string
		record                bool
	}
	first := map[identity]tokenKey{}
	for key, query := range tc.layoutQueries {
		if !query.Answered {
			continue
		}
		id := identity{query.Kind, query.TypeName, query.Field, query.Record}
		if earlier, seen := first[id]; !seen || tokenKeyLess(key, earlier) {
			first[id] = key
		}
	}
	answered := make([]AnsweredLayoutQuery, 0, len(first))
	for _, key := range first {
		answered = append(answered, AnsweredLayoutQuery{
			Query: tc.layoutQueries[key],
			Token: token.Token{SemanticContext: key.context, Line: key.line, Column: key.column, Literal: key.literal},
		})
	}
	sort.Slice(answered, func(i, j int) bool {
		a, b := answered[i].Query, answered[j].Query
		switch {
		case a.TypeName != b.TypeName:
			return a.TypeName < b.TypeName
		case a.Kind != b.Kind:
			return a.Kind < b.Kind
		case a.Field != b.Field:
			return a.Field < b.Field
		}
		return !a.Record && b.Record
	})
	return answered
}

// tokenKeyLess orders position keys, so the token a distinct query reports
// does not depend on map iteration.
func tokenKeyLess(a, b tokenKey) bool {
	switch {
	case a.context != b.context:
		return a.context < b.context
	case a.line != b.line:
		return a.line < b.line
	case a.column != b.column:
		return a.column < b.column
	}
	return a.literal < b.literal
}

// AdoptLayoutQueries copies another checker's recorded layout queries, so
// a checker validating a tree that checker already rewrote (the
// post-specialization optimizer's candidate, compiler/compilation.go)
// reads `size_of()` — the plain spelling the rewrite left — as the query
// recorded at its position rather than as an undefined name.
func (tc *TypeChecker) AdoptLayoutQueries(from *TypeChecker) {
	if from == nil || len(from.layoutQueries) == 0 {
		return
	}
	if tc.layoutQueries == nil {
		tc.layoutQueries = make(map[tokenKey]LayoutQuery, len(from.layoutQueries))
	}
	for key, query := range from.layoutQueries {
		tc.layoutQueries[key] = query
	}
}

// IsAsmBacked reports whether name is an asm-backed declaration.
func (tc *TypeChecker) IsAsmBacked(name string) bool {
	return tc.asmBackedFunctions[name]
}

var layoutBuiltinNames = map[string]bool{"size_of": true, "align_of": true, "offset_of": true}

// resolveLayoutBuiltin recognizes the layout and address builtins,
// reporting (type, true) when the call was one (even on error).
func (tc *TypeChecker) resolveLayoutBuiltin(expr *ast.InvocationExpression) (Type, bool) {
	if ident, ok := expr.Function.(*ast.Identifier); ok {
		switch ident.Value {
		case "address_of":
			return tc.checkAddressOf(expr), true
		case "static_assert":
			return tc.checkStaticAssert(expr), true
		}
		if layoutBuiltinNames[ident.Value] {
			// The plain spelling a previous check left behind (the indexed
			// form rewritten, the query recorded at this position): a
			// re-check of the same tree resolves it from the record.
			if _, recorded := tc.layoutQueries[positionKey(ident.Token)]; recorded {
				return &PrimitiveType{Name: "u32"}, true
			}
		}
		return nil, false
	}
	indexExpr, isIndex := expr.Function.(*ast.IndexExpression)
	if !isIndex || indexExpr.Dot {
		return nil, false
	}
	callee, isIdent := indexExpr.Left.(*ast.Identifier)
	if !isIdent || !layoutBuiltinNames[callee.Value] {
		return nil, false
	}
	u32 := &PrimitiveType{Name: "u32"}
	queried := tc.parseTypeExpression(indexExpr.Index)
	if queried == nil {
		return nil, true
	}
	query := LayoutQuery{Kind: callee.Value}
	switch t := queried.(type) {
	case *RecordType:
		if t.Name == "" {
			tc.addError(expr, "%s requires a declared record or primitive type, not an anonymous shape", callee.Value)
			return nil, true
		}
		if len(t.Fields) == 0 {
			// A record with no fields is never storage, so no lane has a
			// layout to report for it (docs/spec/40-records.md section 11).
			tc.addError(expr, "%s requires a type that has storage: %s has no fields and is not a value type", callee.Value, t.Name)
			return nil, true
		}
		query.TypeName = t.Name
		query.Record = true
	case *PrimitiveType:
		query.TypeName = normalizePrimitiveName(t.Name)
	case *ADTType:
		// A tagged union is an emitted struct too: a u32 tag, then the
		// payload union (docs/spec/92-ffi.md section 2.6).
		query.TypeName = t.Name
		query.Record = true
	default:
		tc.addError(expr, "%s requires a declared record, tagged union, or primitive type, got %s", callee.Value, queried)
		return nil, true
	}
	switch callee.Value {
	case "size_of", "align_of":
		if len(expr.Arguments) != 0 {
			tc.addError(expr, "%s[T] takes no arguments", callee.Value)
			return nil, true
		}
	case "offset_of":
		record, isRecord := queried.(*RecordType)
		adt, isADT := queried.(*ADTType)
		if !isRecord && !isADT {
			tc.addError(expr, "offset_of requires a declared record or tagged union type")
			return nil, true
		}
		if len(expr.Arguments) != 1 {
			tc.addError(expr, "offset_of[T] takes exactly one field name")
			return nil, true
		}
		fieldIdent, isField := expr.Arguments[0].(*ast.Identifier)
		if !isField {
			tc.addError(expr.Arguments[0], "offset_of[T] takes a bare field name")
			return nil, true
		}
		if isADT {
			if fieldIdent.Value != "tag" && fieldIdent.Value != "payload" {
				tc.addError(expr.Arguments[0], "offset_of: tagged union %s has the fields tag and payload (docs/spec/92-ffi.md section 2.6), not %s", adt.Name, fieldIdent.Value)
				return nil, true
			}
		} else if _, exists := record.Fields[fieldIdent.Value]; !exists {
			tc.addError(expr.Arguments[0], "offset_of: %s has no field %s", record.Name, fieldIdent.Value)
			return nil, true
		}
		query.Field = fieldIdent.Value
	}
	// Rewrite to the plain identifier so lowering never treats size_of[T]
	// as an element index; the query travels position-keyed.
	rewritten := &ast.Identifier{Token: callee.Token, Value: callee.Value}
	expr.Function = rewritten
	if tc.layoutQueries == nil {
		tc.layoutQueries = make(map[tokenKey]LayoutQuery)
	}
	tc.layoutQueries[positionKey(callee.Token)] = query
	return u32, true
}

// checkAddressOf admits only asm-backed functions: stable code symbols
// with no Oak body to inline, the vector-table case. No other address is
// exposed, and no arithmetic on it is a pointer.
func (tc *TypeChecker) checkAddressOf(expr *ast.InvocationExpression) Type {
	u64 := &PrimitiveType{Name: "u64"}
	if len(expr.Arguments) != 1 {
		tc.addError(expr, "address_of takes exactly one asm-backed function name")
		return u64
	}
	target, isIdent := expr.Arguments[0].(*ast.Identifier)
	if !isIdent || !tc.asmBackedFunctions[target.Value] {
		tc.addError(expr.Arguments[0], "address_of admits only asm-backed functions (docs/spec/94-assembler.md §7): stable code symbols such as an exception vector table")
		return u64
	}
	return u64
}

// checkStaticAssert requires a Bool condition built only from layout
// builtins, literals, and operators: a constant the compiler evaluates and
// decides in the Check stage (compiler/static_assert.go), with the
// program's own arithmetic and the layout model's numbers.
func (tc *TypeChecker) checkStaticAssert(expr *ast.InvocationExpression) Type {
	if len(expr.Arguments) != 1 {
		tc.addError(expr, "static_assert takes exactly one condition")
		return &UnitType{}
	}
	condType := tc.checkExpression(expr.Arguments[0])
	if condType != nil && !condType.Equals(&BoolType{}) {
		tc.addCodedError(expr.Arguments[0], CodeConditionNotBool, "static_assert condition must be Bool, got %s", condType)
	}
	if !tc.layoutConstant(expr.Arguments[0]) {
		tc.addError(expr.Arguments[0], "static_assert condition must be a compile-time constant over size_of/align_of/offset_of, literals, and operators; runtime conditions use assert")
	}
	return &UnitType{}
}

func (tc *TypeChecker) layoutConstant(expr ast.Expression) bool {
	switch e := expr.(type) {
	case *ast.IntegerLiteral, *ast.Boolean:
		return true
	case *ast.PrefixExpression:
		return tc.layoutConstant(e.Right)
	case *ast.InfixExpression:
		return tc.layoutConstant(e.Left) && tc.layoutConstant(e.Right)
	case *ast.InvocationExpression:
		ident, isIdent := e.Function.(*ast.Identifier)
		if !isIdent {
			return false
		}
		if layoutBuiltinNames[ident.Value] {
			return true
		}
		// Primitive constructors over constants: u32(16).
		if _, isPrim := conversionPrimitives[ident.Value]; isPrim && len(e.Arguments) == 1 {
			return tc.layoutConstant(e.Arguments[0])
		}
	}
	return false
}
