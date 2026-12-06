package typechecker

// Layout introspection, compile-time assertion, and code addresses
// (docs/spec/40-records.md §6b, docs/spec/94-assembler.md §7):
//
//	size_of[T]()          u32 — the size of a type
//	align_of[T]()         u32 — its alignment
//	offset_of[T](field)   u32 — a field's offset in a record or tagged union
//	static_assert(cond)   compile-time: cond is a constant over the above
//	address_of(f)         u64 — the code address of an asm-backed function
//
// T is any type. The layout model places it or the build stops: a
// primitive, Bool, a declared record or tagged union, an instance of a
// generic one at any nesting, a refinement (its base), an atomic cell, and
// an array, view or span of these have a layout; a string, for one, has
// none (compiler/static_assert.go reports it).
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
	"fmt"
	"sort"
	"strconv"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// LayoutQuery is one recorded size_of/align_of/offset_of resolution.
type LayoutQuery struct {
	Kind string // "size_of" | "align_of" | "offset_of"
	// TypeName names the queried type: a primitive or Bool, a declared
	// record or tagged union, an instance of a generic one by its symbol
	// (Option_u8), and any other type by its spelling over those names
	// ([4]Option_u8).
	TypeName string
	// Spelling is the queried type as the source writes it, which is what
	// a diagnostic prints: Option[u8] and [4]Option[u8], where TypeName has
	// the symbol (SourceSpelling, docs/spec/15-diagnostics.md section 4).
	Spelling string
	Record   bool   // TypeName is a record or tagged union (an emitted struct)
	Field    string // offset_of only
	// Type is the queried type as an expression, for a type TypeName only
	// spells: an array, a view, a span, an atomic cell. The layout model
	// places the expression and the C backend spells its C type from it.
	// It is nil for a named type, and for a type the backends have no
	// expression for, which has no layout.
	Type ast.Expression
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
	// By the type's name as the program wrote it: the order is the order
	// of the emitted assertions, and a type the root holds under an
	// internal spelling (ast.GivenUpName) stands where its own name does.
	sort.Slice(answered, func(i, j int) bool {
		a, b := answered[i].Query, answered[j].Query
		switch {
		case ast.SourceSpelling(a.TypeName) != ast.SourceSpelling(b.TypeName):
			return ast.SourceSpelling(a.TypeName) < ast.SourceSpelling(b.TypeName)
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

// OffsetOfField reads a call as the query `offset_of[T](field)` and gives
// its callee and the identifier that names the field, or nil for both
// where the call is no such query: the callee is the name before one
// bracket, and the one argument is a bare name. That is how
// resolveLayoutBuiltin reads the form, which asks here. After two
// brackets the call is a call of an element, `offset_of[0][0](x)` of a
// value `offset_of` that has elements, and its argument is a value.
//
// The field is a field's label and no name in scope: the checker reads it
// off the query and never looks it up. A pass that gives a declaration
// another spelling and rewrites the identifiers that mean it leaves the
// field as it is written (compiler/unscoped_names.go): beside a
// declaration `count: u32 = 7`, `offset_of[Rec](count)` asks for the
// field `count` of Rec.
func OffsetOfField(call *ast.InvocationExpression) (callee, field *ast.Identifier) {
	if call == nil || len(call.Arguments) != 1 {
		return nil, nil
	}
	applied, isApplied := call.Function.(*ast.IndexExpression)
	if !isApplied || applied == nil || applied.Dot {
		return nil, nil
	}
	callee, isName := applied.Left.(*ast.Identifier)
	if !isName || callee == nil || callee.Value != "offset_of" {
		return nil, nil
	}
	field, isField := call.Arguments[0].(*ast.Identifier)
	if !isField || field == nil {
		return nil, nil
	}
	return callee, field
}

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
	// The query asks the checker, and every lane writes its answer: the
	// name of a value stands for its type here as it did (type_names.go).
	queried := tc.admitValueNames(func() Type { return tc.parseTypeExpression(indexExpr.Index) })
	if queried == nil {
		return nil, true
	}
	query := LayoutQuery{Kind: callee.Value, Spelling: tc.SourceSpelling(queried)}
	query.TypeName, query.Record = tc.layoutTypeName(queried)
	switch queried.(type) {
	case *PrimitiveType, *BoolType:
	default:
		if !query.Record {
			// A type with no name of its own travels as the expression
			// the backends read. One that has no such expression (a
			// string, a function, an anonymous shape) keeps its spelling
			// alone, and the layout model has no placement for that.
			query.Type, _ = tc.layoutTypeExpression(queried)
		}
	}
	switch callee.Value {
	case "size_of", "align_of":
		if len(expr.Arguments) != 0 {
			tc.addError(expr, "%s[T] takes no arguments", callee.Value)
			return nil, true
		}
	case "offset_of":
		record, isRecord := queried.(*RecordType)
		isUnion := query.Record && !isRecord
		if !query.Record {
			tc.addError(expr, "offset_of requires a record or tagged union, declared or an instance of a generic one, and %s is neither", query.Spelling)
			return nil, true
		}
		if len(expr.Arguments) != 1 {
			tc.addError(expr, "offset_of[T] takes exactly one field name")
			return nil, true
		}
		_, fieldIdent := OffsetOfField(expr)
		if fieldIdent == nil {
			tc.addError(expr.Arguments[0], "offset_of[T] takes a bare field name")
			return nil, true
		}
		if isUnion {
			if fieldIdent.Value != "tag" && fieldIdent.Value != "payload" {
				tc.addError(expr.Arguments[0], "offset_of: tagged union %s has the fields tag and payload (docs/spec/92-ffi.md section 2.6), not %s", query.Spelling, fieldIdent.Value)
				return nil, true
			}
		} else if _, exists := record.Fields[fieldIdent.Value]; !exists {
			tc.addError(expr.Arguments[0], "offset_of: %s has no field %s", query.Spelling, fieldIdent.Value)
			return nil, true
		}
		query.Field = fieldIdent.Value
	}
	// Rewrite to the plain identifier so lowering never treats size_of[T]
	// as an element index; the query travels position-keyed.
	rewritten := &ast.Identifier{Token: callee.Token, Value: callee.Value}
	expr.Function = rewritten
	// The plain name is the query's: the callee was the name applied to a
	// type when the binding was reset, and a stage behind the checker
	// reads the binding, never the spelling, which a function of the
	// program may have (docs/spec/83-modules.md section 3.4).
	expr.CheckedBinding = ast.CallIntrinsic
	if tc.layoutQueries == nil {
		tc.layoutQueries = make(map[tokenKey]LayoutQuery)
	}
	tc.layoutQueries[positionKey(callee.Token)] = query
	return u32, true
}

// layoutTypeName names a queried type for its query, and reports whether
// the name is that of a record or tagged union, which the backends emit as
// a struct of that name: a declared one, or an instance of a generic one,
// named by the symbol of its specialization (Box[u8] is Box_u8, Option[u8]
// is Option_u8). An array, a view and a span are spelled over the name of
// their element, so two queries of one type are one query however each was
// written; any other type is spelled as the checker prints it.
func (tc *TypeChecker) layoutTypeName(queried Type) (name string, record bool) {
	switch t := queried.(type) {
	case *PrimitiveType:
		return normalizePrimitiveName(t.Name), false
	case *BoolType:
		return "Bool", false
	case *RecordType:
		if t.Name != "" {
			return t.Name, true
		}
	case *ADTType:
		// A tagged union is an emitted struct too: a u32 tag, then the
		// payload union (docs/spec/92-ffi.md section 2.6).
		return t.Name, true
	case *GenericType:
		// An instance of a generic sum is the specialization the checker
		// records for the backends to emit (typechecker/mono.go).
		if symbol, named := tc.resolutionName(t.Name, t.TypeArgs); named {
			return symbol, true
		}
	case *ArrayType:
		element, _ := tc.layoutTypeName(t.ElementType)
		switch {
		case t.IsSpan:
			return "[*]" + element, false
		case t.IsSlice:
			return "[]" + element, false
		}
		return fmt.Sprintf("[%d]%s", t.Length, element), false
	}
	return fmt.Sprint(queried), false
}

// layoutTypeExpression spells a queried type as the type syntax the layout
// model and the C backend read (compiler/layout_queries.go member,
// codegen parseTypeExpression): a named type by its name, an instance by
// its symbol, and the parser's index forms for an array, a view, a span
// and an atomic cell. The spelling comes from the checked type, so it does
// not depend on how the source wrote it or what a template substituted.
func (tc *TypeChecker) layoutTypeExpression(queried Type) (ast.Expression, bool) {
	switch t := queried.(type) {
	case *ArrayType:
		element, ok := tc.layoutTypeExpression(t.ElementType)
		if !ok {
			return nil, false
		}
		switch {
		case t.IsSpan:
			return &ast.IndexExpression{TypeForm: ast.IndexArrayType, Left: element, Index: &ast.Identifier{Value: "*"}}, true
		case t.IsSlice:
			return &ast.IndexExpression{TypeForm: ast.IndexArrayType, Left: element, Index: &ast.Identifier{Value: ""}}, true
		case t.Length >= 0:
			digits := strconv.FormatInt(t.Length, 10)
			length := &ast.IntegerLiteral{Token: token.Token{TokenKind: token.INT, Literal: digits}, Value: t.Length}
			return &ast.IndexExpression{TypeForm: ast.IndexArrayType, Left: element, Index: length}, true
		}
		return nil, false
	case *AtomicType:
		carrier, ok := tc.layoutTypeExpression(t.Element)
		if !ok {
			return nil, false
		}
		return &ast.IndexExpression{Left: &ast.Identifier{Value: "Atomic"}, Index: carrier}, true
	case *SimdType:
		return &ast.Identifier{Value: t.String()}, true
	case *PrimitiveType, *BoolType:
		name, _ := tc.layoutTypeName(t)
		return &ast.Identifier{Value: name}, true
	}
	if name, record := tc.layoutTypeName(queried); record {
		return &ast.Identifier{Value: name}, true
	}
	return nil, false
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
		if _, isPrim := conversionPrimitives[writtenCalleeOf(e, ident, tc.namesRefinement)]; isPrim && len(e.Arguments) == 1 {
			return tc.layoutConstant(e.Arguments[0])
		}
	}
	return false
}
