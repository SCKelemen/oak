package nativegen

import (
	"fmt"
	"reflect"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// Vector-helper inlining for the native lane (docs/spec/94-assembler.md
// section 9). The source-level inliner (compiler/inline.go) expands scalar
// leaf helpers for both backends; the vector helpers of a SIMD kernel —
// functions whose signature carries a fixed vector, calling each other in
// a tree the C compiler flattens into one loop — are expanded here, on the
// native lane only, before lowering. A call `f(a, b)` becomes a block that
// binds each parameter to its argument (a plain identifier argument the
// callee never assigns substitutes directly, so no copy is made) and runs
// the callee's body with every bound name renamed apart; a call in
// statement position splices the block. The verifier compares the lowering
// with the original body, so the expansion must preserve meaning, and it
// does: a call is exactly that binding. With registers released at a
// local's last use (nativegen/liveness.go) the flattened kernel's vectors
// stay in registers. Refused: recursion, receivers, type parameters,
// variadic parameters, extern or asm bodies, matches that bind payloads.

const (
	inlineDepth  = 6
	inlineBudget = 800 // statements added per function
)

type inliner struct {
	functions map[string]*ast.FunctionStatement
	root      string
	stack     []string
	counter   int
	added     int
	locals    map[string]bool // caller-owned bindings, including expanded parameters and locals
}

// inlineBody returns fn's body with the vector helpers it calls expanded,
// or the body itself when nothing applies.
func inlineBody(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement) ast.Expression {
	if fn.Body == nil || !mentionsInlinableCall(fn.Body, functions) {
		return fn.Body
	}
	in := &inliner{functions: functions, root: fn.Name.Value, locals: map[string]bool{}}
	for _, param := range fn.Parameters {
		in.locals[param.Name.Value] = true
	}
	walk(fn.Body, func(node ast.Node) {
		if d, ok := node.(*ast.VariableDeclaration); ok && d.Name != nil {
			in.locals[d.Name.Value] = true
		}
	})
	return in.expr(cloneNode(fn.Body).(ast.Expression))
}

// mentionsInlinableCall reports a call to a vector helper or to a small
// aggregate helper (aggregateHelper) anywhere in the body.
func mentionsInlinableCall(body ast.Node, functions map[string]*ast.FunctionStatement) bool {
	found := false
	walk(body, func(n ast.Node) {
		if call, ok := n.(*ast.InvocationExpression); ok {
			if ident, isIdent := call.Function.(*ast.Identifier); isIdent {
				if callee, declared := functions[ident.Value]; declared && (VectorContract(callee) || aggregateHelper(callee) || instructionHelper(callee, functions)) {
					found = true
				}
			}
		}
	})
	return found
}

// aggregateHelper reports a small helper that takes or returns a record or
// an owned array — the shape the source-level inliner leaves alone, since
// an aggregate temporary is a binding of its own there — expanded on the
// native lane only (docs/spec/94-assembler.md §9 "Aggregate helpers"): a
// body of at most aggregateInlineStatements statements and no loop, every
// parameter a scalar, record, owned array, span, or view, the result a
// scalar, record, or owned array (or unit), no dispatch, no effects row.
// The call's copies and the callee's prologue and epilogue go; the
// verifier still compares against the body as written, the callee taken
// at its Oak body.
func aggregateHelper(fn *ast.FunctionStatement) bool {
	if fn == nil || fn.Body == nil || fn.Name == nil || fn.Name.Value == "main" || fn.Receiver != nil || len(fn.TypeParams) > 0 || fn.ExternSymbol != "" || fn.AsmBacked || len(fn.Dispatch) > 0 || len(fn.Effects) > 0 || fn.EffectsDeclared || len(fn.Forbids) > 0 || fn.Kernel || fn.Theorem {
		return false
	}
	aggregate := false
	for _, p := range fn.Parameters {
		if p == nil || p.Variadic || p.Type == nil || p.Name == nil {
			return false
		}
		switch {
		case isScalarSyntax(p.Type):
		case isAggregateSyntax(p.Type):
			aggregate = true
		case isSpanSyntax(p.Type):
		default:
			return false
		}
	}
	if fn.ReturnType != nil && fn.ReturnType.String() != "()" {
		switch {
		case isScalarSyntax(fn.ReturnType):
		case isAggregateSyntax(fn.ReturnType):
			aggregate = true
		default:
			return false
		}
	}
	if !aggregate {
		return false
	}
	// A result the checker types by its context (a literal, an expression
	// of literals, a conditional or block of them) has in the helper the
	// type the helper declares; in the caller's place it would take the
	// caller's context instead. No aggregate is such a result.
	if contextTypedResult(fn.Body) {
		return false
	}
	statements := 1
	if block, isBlock := fn.Body.(*ast.BlockExpression); isBlock {
		if block.Block == nil {
			return false
		}
		statements = len(block.Block.Statements)
	}
	if statements > aggregateInlineStatements {
		return false
	}
	loops := false
	walk(fn.Body, func(n ast.Node) {
		switch n.(type) {
		case *ast.WhileStatement, *ast.FunctionLiteral:
			loops = true
		}
	})
	return !loops
}

// contextTypedResult reports a body whose value the checker types by its
// context: an expression of literals alone, or a conditional or block
// every result of which is one.
func contextTypedResult(body ast.Expression) bool {
	switch e := body.(type) {
	case *ast.BlockExpression:
		result := e.Result()
		return result != nil && contextTypedResult(result)
	case *ast.MatchExpression:
		for _, arm := range e.Arms {
			if arm == nil || arm.Body == nil || !contextTypedResult(arm.Body) {
				return false
			}
		}
		return len(e.Arms) > 0
	}
	if _, isFloat := body.(*ast.FloatLiteral); isFloat {
		return true
	}
	return typechecker.IsLiteralOnlyExpression(body)
}

// instructionHelper reports a scalar function whose body is one expression
// over its parameters — literals, operators, conversions, the scalar arm64
// instruction functions, and calls to other instruction helpers — that
// reaches at least one instruction function: `lz: (x: u32): u32 =
// arm64.clz32(x)`, or `bit_len: (x: u32): u32 = u32(32) - lz(x)`. Such a
// body is a handful of instructions, fewer than the call it replaces, so
// the native lane expands it at every call (docs/spec/94-assembler.md §9
// "Instruction realizations"); the source-level inliner leaves a `pub`
// helper alone. The verifier compares against the caller's body as
// written, the callee taken at its body.
func instructionHelper(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement) bool {
	return instructionHelperWithin(fn, functions, 0)
}

// unsignedNames are the types an instruction helper computes over.
var unsignedNames = map[string]bool{"u8": true, "u16": true, "u32": true, "u64": true}

// unsignedSyntax reports a type spelling a fixed-width unsigned integer.
func unsignedSyntax(typ ast.Expression) bool { return typ != nil && unsignedNames[typ.String()] }

// instructionHelperDepth bounds the chain of helpers one helper may call.
const instructionHelperDepth = 4

func instructionHelperWithin(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, depth int) bool {
	if fn == nil || fn.Body == nil || fn.Name == nil || fn.Name.Value == "main" || fn.Receiver != nil || len(fn.TypeParams) > 0 || fn.ExternSymbol != "" || fn.AsmBacked || len(fn.Dispatch) > 0 || len(fn.Effects) > 0 || fn.EffectsDeclared || len(fn.Forbids) > 0 || fn.Kernel || fn.Theorem {
		return false
	}
	if depth > instructionHelperDepth || !unsignedSyntax(fn.ReturnType) {
		return false
	}
	params := map[string]bool{}
	for _, p := range fn.Parameters {
		if p == nil || p.Variadic || p.Name == nil || !unsignedSyntax(p.Type) {
			return false
		}
		params[p.Name.Value] = true
	}
	instructions := 0
	var pure func(e ast.Expression) bool
	pure = func(e ast.Expression) bool {
		switch x := e.(type) {
		case *ast.IntegerLiteral:
			return true
		case *ast.Identifier:
			return params[x.Value]
		case *ast.InfixExpression:
			switch x.Operator {
			case "+", "-", "*", "&", "|", "^", "<<", ">>":
				return pure(x.Left) && pure(x.Right)
			}
			return false
		case *ast.PrefixExpression:
			return x.Operator == "^" && pure(x.Right)
		case *ast.InvocationExpression:
			for _, arg := range x.Arguments {
				if !pure(arg) {
					return false
				}
			}
			if member, isLibrary := libraryMember(x); isLibrary {
				_, unary := scalarInstructions[member]
				_, binary := binaryInstructions[member]
				instructions++
				return unary || binary
			}
			ident, isIdent := x.Function.(*ast.Identifier)
			if !isIdent {
				return false
			}
			if callee, declared := functions[ident.Value]; declared {
				instructions++
				return callee != fn && len(callee.Parameters) == len(x.Arguments) && instructionHelperWithin(callee, functions, depth+1)
			}
			if unsignedNames[ident.Value] && len(x.Arguments) == 1 {
				return true // a widening or same-width conversion
			}
			_, op, _, isConversion := typechecker.ConversionParts(ident.Value)
			return isConversion && op == "trunc" && len(x.Arguments) == 1
		}
		return false
	}
	return pure(fn.Body) && instructions > 0
}

// aggregateInlineStatements bounds the body of an aggregate helper the
// native lane expands.
const aggregateInlineStatements = 8

// isScalarSyntax reports a type spelling a builtin scalar.
func isScalarSyntax(typ ast.Expression) bool {
	_, ok := scalarOf(typ)
	return ok
}

// isAggregateSyntax reports a type spelling a record or union by name (any
// identifier that is not a scalar; the lowering refuses a name it cannot
// place) or an owned array `[N]T`.
func isAggregateSyntax(typ ast.Expression) bool {
	if isScalarSyntax(typ) {
		return false
	}
	if name, isName := typ.(*ast.Identifier); isName {
		// A builtin the lane does not place (u128, int, uint, a storage
		// float) is not a record: read as one, a helper returning it was
		// expanded, and its literal body stood in the caller without the
		// type the helper gave it.
		return !typechecker.BuiltinTypeName(name.Value)
	}
	if _, ok := asm.TypeApplicationName(typ); ok {
		if index, isIndex := typ.(*ast.IndexExpression); !isIndex || index.Dot {
			return true
		}
	}
	index, isIndex := typ.(*ast.IndexExpression)
	if !isIndex || index.Dot {
		return false
	}
	n, isLit := index.Index.(*ast.IntegerLiteral)
	return isLit && n.Value > 0
}

// isSpanSyntax reports `[]T` or `[*]T`.
func isSpanSyntax(typ ast.Expression) bool {
	index, isIndex := typ.(*ast.IndexExpression)
	if !isIndex || index.Dot {
		return false
	}
	marker, isMarker := index.Index.(*ast.Identifier)
	return isMarker && (marker.Value == "" || marker.Value == "*")
}

// writableSpanParam reports a parameter of span type `[*]T`, through which
// a callee reaches the caller's memory.
func writableSpanParam(fn *ast.FunctionStatement) bool {
	for _, p := range fn.Parameters {
		if index, isIndex := p.Type.(*ast.IndexExpression); isIndex && !index.Dot {
			if marker, isMarker := index.Index.(*ast.Identifier); isMarker && marker.Value == "*" {
				return true
			}
		}
	}
	return false
}

// fieldPath reports an argument that is a field path rooted at a local:
// `next.h`, `a.b.c` (no element index along the way), and the root's name.
func fieldPath(expr ast.Expression) (string, bool) {
	for {
		switch e := expr.(type) {
		case *ast.Identifier:
			return e.Value, true
		case *ast.IndexExpression:
			if !e.Dot {
				return "", false
			}
			expr = e.Left
		default:
			return "", false
		}
	}
}

// mentionsName reports a free mention of a name anywhere in a node.
func mentionsIdentifier(node ast.Node, name string) bool {
	found := false
	walk(node, func(n ast.Node) {
		if id, isIdent := n.(*ast.Identifier); isIdent && id.Value == name {
			found = true
		}
	})
	return found
}

// inlinable decides whether a callee is expanded at a call site.
func (in *inliner) inlinable(name string) (*ast.FunctionStatement, bool) {
	callee, declared := in.functions[name]
	if !declared || callee.Body == nil || callee.Receiver != nil || len(callee.TypeParams) > 0 || callee.ExternSymbol != "" || callee.AsmBacked {
		return nil, false
	}
	if (!VectorContract(callee) && !aggregateHelper(callee) && !instructionHelper(callee, in.functions)) || name == in.root || len(in.stack) >= inlineDepth {
		return nil, false
	}
	for _, active := range in.stack {
		if active == name {
			return nil, false
		}
	}
	for _, p := range callee.Parameters {
		if p.Variadic || p.Type == nil || p.Name == nil {
			return nil, false
		}
	}
	if callee.ReturnType == nil || !bodyInlinable(callee.Body) {
		return nil, false
	}
	statements := 1
	if block, isBlock := callee.Body.(*ast.BlockExpression); isBlock {
		if block.Block == nil {
			return nil, false
		}
		statements = len(block.Block.Statements)
	}
	return callee, in.added+statements <= inlineBudget
}

// bodyInlinable refuses bodies whose matches bind payloads (their bound
// names are not collected for renaming).
func bodyInlinable(body ast.Node) bool {
	ok := true
	walk(body, func(n ast.Node) {
		if m, isMatch := n.(*ast.MatchExpression); isMatch {
			if _, _, isBool := boolConditional(m); !isBool {
				ok = false
			}
		}
	})
	return ok
}

func (in *inliner) expr(e ast.Expression) ast.Expression {
	switch x := e.(type) {
	case nil:
		return nil
	case *ast.InvocationExpression:
		for i := range x.Arguments {
			x.Arguments[i] = in.expr(x.Arguments[i])
		}
		ident, isIdent := x.Function.(*ast.Identifier)
		if !isIdent {
			return x
		}
		callee, ok := in.inlinable(ident.Value)
		if !ok || len(callee.Parameters) != len(x.Arguments) || callee.ReturnType.String() == "()" {
			return x
		}
		return in.expand(callee, x)
	case *ast.InfixExpression:
		x.Left, x.Right = in.expr(x.Left), in.expr(x.Right)
	case *ast.PrefixExpression:
		x.Right = in.expr(x.Right)
	case *ast.IndexExpression:
		x.Left = in.expr(x.Left)
		if !x.Dot {
			x.Index = in.expr(x.Index)
		}
	case *ast.MatchExpression:
		x.Scrutinee = in.expr(x.Scrutinee)
		for i := range x.Arms {
			x.Arms[i].Body = in.expr(x.Arms[i].Body)
		}
	case *ast.BlockExpression:
		if x.Block != nil {
			x.Block.Statements = in.statements(x.Block.Statements)
		}
	}
	return e
}

func (in *inliner) statements(stmts []ast.Statement) []ast.Statement {
	var out []ast.Statement
	for _, stmt := range stmts {
		switch s := stmt.(type) {
		case *ast.ExpressionStatement:
			if call, isCall := s.Expression.(*ast.InvocationExpression); isCall && !s.Discard {
				for i := range call.Arguments {
					call.Arguments[i] = in.expr(call.Arguments[i])
				}
				if ident, isIdent := call.Function.(*ast.Identifier); isIdent {
					if callee, ok := in.inlinable(ident.Value); ok && len(callee.Parameters) == len(call.Arguments) && callee.ReturnType.String() == "()" {
						out = append(out, in.expand(callee, call).Block.Statements...)
						continue
					}
				}
			}
			s.Expression = in.expr(s.Expression)
			out = append(out, s)
		case *ast.VariableDeclaration:
			s.Value = in.expr(s.Value)
			out = append(out, s)
		case *ast.AssignmentStatement:
			if call, isCall := s.Value.(*ast.InvocationExpression); isCall && s.Name != nil {
				if ident, isIdent := call.Function.(*ast.Identifier); isIdent {
					if callee, ok := in.inlinable(ident.Value); ok && len(callee.Parameters) == len(call.Arguments) {
						if at, inPlace := inPlaceParameter(callee, call, s.Name.Value); inPlace {
							for i := range call.Arguments {
								call.Arguments[i] = in.expr(call.Arguments[i])
							}
							out = append(out, in.expandInPlace(callee, call, at, s.Name.Value)...)
							continue
						}
					}
				}
			}
			s.Value = in.expr(s.Value)
			out = append(out, s)
		case *ast.IndexAssignmentStatement:
			s.Value = in.expr(s.Value)
			out = append(out, s)
		case *ast.WhileStatement:
			s.Condition = in.expr(s.Condition)
			if s.Body != nil {
				s.Body.Statements = in.statements(s.Body.Statements)
			}
			out = append(out, s)
		case *ast.IfStatement:
			s.Condition = in.expr(s.Condition)
			if s.Consequence != nil {
				s.Consequence.Statements = in.statements(s.Consequence.Statements)
			}
			in.alternative(s.Alternative)
			out = append(out, s)
		default:
			out = append(out, stmt)
		}
	}
	return out
}

func (in *inliner) alternative(alt ast.Statement) {
	switch a := alt.(type) {
	case *ast.BlockStatement:
		a.Statements = in.statements(a.Statements)
	case *ast.IfStatement:
		a.Condition = in.expr(a.Condition)
		if a.Consequence != nil {
			a.Consequence.Statements = in.statements(a.Consequence.Statements)
		}
		in.alternative(a.Alternative)
	}
}

func readOnlyArgumentCall(call *ast.InvocationExpression) bool {
	id, named := call.Function.(*ast.Identifier)
	if named {
		return isConversion(id.Value) || id.Value == "len" || spanExpression(call)
	}
	if member, isSIMD := simdCallee(call); isSIMD {
		op, shape, known := simdOpParts(member)
		return known && shape.admitsOp(op) && op != "store"
	}
	return false
}

func lastArgumentWrite(args []ast.Expression) int {
	return ast.LastPotentialArgumentWrite(args, readOnlyArgumentCall, nil)
}

func operandsMayWrite(exprs ...ast.Expression) bool {
	for _, expr := range exprs {
		if expr != nil && ast.ExpressionMayWrite(expr, readOnlyArgumentCall, nil) {
			return true
		}
	}
	return false
}

// aggregateReadPrecedesWrite checks one by-value aggregate. Pure scalar
// initializers snapshot their values before a helper can write through a
// span. A scalar store also evaluates its place and value before writing.
// Once a statement could write, the rest of the body must not read the
// aggregate through its original storage.
func aggregateReadPrecedesWrite(fn *ast.FunctionStatement, name string) bool {
	noCalls := func(*ast.InvocationExpression) bool { return false }
	onlyReads := func(expr ast.Expression) bool { return !ast.ExpressionMayWrite(expr, noCalls, nil) }
	block, ok := fn.Body.(*ast.BlockExpression)
	if !ok {
		return isScalarSyntax(fn.ReturnType) && onlyReads(fn.Body)
	}
	if block.Block == nil {
		return false
	}
	stmts := block.Block.Statements
	for len(stmts) > 0 {
		decl, scalarInit := stmts[0].(*ast.VariableDeclaration)
		if !scalarInit || !isScalarSyntax(decl.Type) || !onlyReads(decl.Value) {
			break
		}
		stmts = stmts[1:]
	}
	for len(stmts) > 0 {
		mentioned := false
		mentionIdents(stmts[len(stmts)-1], func(id string) { mentioned = mentioned || id == name })
		if mentioned {
			break
		}
		stmts = stmts[:len(stmts)-1]
	}
	if len(stmts) == 0 {
		return true
	}
	if len(stmts) != 1 {
		return false
	}
	if tail, ok := stmts[0].(*ast.ExpressionStatement); ok {
		return isScalarSyntax(fn.ReturnType) && onlyReads(tail.Expression)
	}
	store, ok := stmts[0].(*ast.IndexAssignmentStatement)
	if !ok || store.Target == nil || store.Target.Dot || !onlyReads(store.Target) || !onlyReads(store.Value) {
		return false
	}
	dest, ok := store.Target.Left.(*ast.Identifier)
	if !ok {
		return false
	}
	for _, param := range fn.Parameters {
		if param.Name.Value == dest.Value {
			span, ok := spanOf(param.Type)
			return ok && span.writable && !span.atomic
		}
	}
	return false
}

// bindArguments binds actuals in source order. A delayed read must have a
// caller-local root, stay stable through the following actuals and the
// expanded body, and be total even if the formal has no uses.
func (in *inliner) bindArguments(callee *ast.FunctionStatement, call *ast.InvocationExpression, prefix string, rename map[string]string, inPlace int) (map[string]ast.Expression, []*ast.VariableDeclaration) {
	assigned := map[string]bool{}
	walk(callee.Body, func(n ast.Node) {
		if a, ok := n.(*ast.AssignmentStatement); ok && a.Name != nil {
			assigned[a.Name.Value] = true
		}
	})
	lastWrite := lastArgumentWrite(call.Arguments)
	writableSpan := writableSpanParam(callee)
	substitute := map[string]ast.Expression{}
	var declared []*ast.VariableDeclaration
	for i, p := range callee.Parameters {
		if i == inPlace {
			continue // the returned record already occupies its destination
		}
		arg, name := call.Arguments[i], p.Name.Value
		fresh := prefix + name
		rename[name] = fresh
		if i >= lastWrite && !assigned[name] {
			aggregate := isAggregateSyntax(p.Type)
			readOnly := !aggregate || !recordParamTouched(callee, name) &&
				(!writableSpan || inPlace < 0 && aggregateReadPrecedesWrite(callee, name))
			if id, ok := arg.(*ast.Identifier); ok && in.locals[id.Value] && readOnly {
				rename[name] = id.Value
				continue
			}
			if !writableSpan && isScalarSyntax(p.Type) {
				if element, ok := in.ownedElementRead(arg); ok {
					substitute[fresh] = element
					continue
				}
			}
			if inPlace < 0 && aggregate && readOnly {
				if root, path := fieldPath(arg); path && in.locals[root] && !mentionsIdentifier(callee.Body, root) {
					substitute[fresh] = arg
					continue
				}
			}
		}
		in.locals[fresh] = true
		declared = append(declared, &ast.VariableDeclaration{
			Token: call.Token, Name: &ast.Identifier{Token: p.Name.Token, Value: fresh},
			Type: cloneNode(p.Type).(ast.Expression), Value: arg,
		})
	}
	return substitute, declared
}

// expand builds the block for one call: parameters bound to their
// arguments in order — an identifier argument the callee never assigns
// substitutes for the parameter, the others are declared — then the
// renamed body's statements, its result last.
func (in *inliner) expand(callee *ast.FunctionStatement, call *ast.InvocationExpression) *ast.BlockExpression {
	in.counter++
	prefix := fmt.Sprintf("$inl%d_", in.counter) // $ cannot occur in a source identifier
	body := cloneNode(callee.Body).(ast.Expression)
	rename := map[string]string{}
	substitute, declared := in.bindArguments(callee, call, prefix, rename, -1)
	walk(body, func(n ast.Node) {
		if d, isDecl := n.(*ast.VariableDeclaration); isDecl && d.Name != nil {
			rename[d.Name.Value] = prefix + d.Name.Value
			in.locals[prefix+d.Name.Value] = true
		}
	})
	renameBound(body, rename)
	if len(substitute) > 0 {
		substituteBound(body, substitute)
	}
	block := &ast.BlockExpression{Token: call.Token, Block: &ast.BlockStatement{Token: call.Token}}
	for _, d := range declared {
		block.Block.Statements = append(block.Block.Statements, d)
	}
	in.added += len(declared)
	in.stack = append(in.stack, callee.Name.Value)
	if inner, isBlock := body.(*ast.BlockExpression); isBlock && inner.Block != nil {
		inner.Block.Statements = in.statements(inner.Block.Statements)
		block.Block.Statements = append(block.Block.Statements, inner.Block.Statements...)
		in.added += len(inner.Block.Statements)
	} else {
		block.Block.Statements = append(block.Block.Statements, &ast.ExpressionStatement{Token: call.Token, Expression: in.expr(body)})
		in.added++
	}
	in.stack = in.stack[:len(in.stack)-1]
	return block
}

// renameBound applies the renaming to every identifier except field names
// (`p.x`), which are not bindings.
func renameBound(node ast.Node, rename map[string]string) {
	var visit func(v reflect.Value, fieldOfDot bool)
	visit = func(v reflect.Value, fieldOfDot bool) {
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if v.IsNil() {
				return
			}
			if id, ok := v.Interface().(*ast.Identifier); ok {
				if to, bound := rename[id.Value]; bound && !fieldOfDot {
					id.Value = to
				}
				return
			}
			if access, ok := v.Interface().(*ast.IndexExpression); ok {
				visit(reflect.ValueOf(access.Left), false)
				visit(reflect.ValueOf(access.Index), access.Dot)
				return
			}
			visit(v.Elem(), false)
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					visit(v.Field(i), false)
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				visit(v.Index(i), false)
			}
		case reflect.Map:
			iter := v.MapRange()
			for iter.Next() {
				visit(iter.Value(), false)
			}
		}
	}
	visit(reflect.ValueOf(node), false)
}

// substituteBound replaces every expression-position identifier naming a
// key of subst with a fresh copy of its expression; field names (`p.x`) and
// binding positions (typed *ast.Identifier fields) are left alone.
func substituteBound(node ast.Node, subst map[string]ast.Expression) {
	var visit func(v reflect.Value, fieldOfDot bool)
	visit = func(v reflect.Value, fieldOfDot bool) {
		switch v.Kind() {
		case reflect.Interface:
			if v.IsNil() {
				return
			}
			if id, ok := v.Interface().(*ast.Identifier); ok {
				if to, bound := subst[id.Value]; bound && !fieldOfDot && v.CanSet() {
					v.Set(reflect.ValueOf(cloneNode(to)))
				}
				return
			}
			if access, ok := v.Interface().(*ast.IndexExpression); ok {
				visit(reflect.ValueOf(access).Elem().FieldByName("Left"), false)
				visit(reflect.ValueOf(access).Elem().FieldByName("Index"), access.Dot)
				return
			}
			visit(v.Elem(), false)
		case reflect.Pointer:
			if v.IsNil() {
				return
			}
			if _, ok := v.Interface().(*ast.Identifier); ok {
				return // a typed identifier field: a binding or a field name
			}
			visit(v.Elem(), false)
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					visit(v.Field(i), false)
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				visit(v.Index(i), false)
			}
		case reflect.Map:
			iter := v.MapRange()
			for iter.Next() {
				visit(iter.Value(), false)
			}
		}
	}
	visit(reflect.ValueOf(node), false)
}

// cloneNode deep-copies syntax so an expansion never shares nodes with the
// callee's declaration.
func cloneNode(node ast.Node) ast.Node {
	return cloneValue(reflect.ValueOf(node)).Interface().(ast.Node)
}

func cloneValue(v reflect.Value) reflect.Value {
	switch v.Kind() {
	case reflect.Interface:
		if v.IsNil() {
			return reflect.Zero(v.Type())
		}
		out := reflect.New(v.Type()).Elem()
		out.Set(cloneValue(v.Elem()))
		return out
	case reflect.Pointer:
		if v.IsNil() {
			return reflect.Zero(v.Type())
		}
		out := reflect.New(v.Type().Elem())
		out.Elem().Set(cloneValue(v.Elem()))
		return out
	case reflect.Struct:
		out := reflect.New(v.Type()).Elem()
		out.Set(v)
		for i := 0; i < v.NumField(); i++ {
			if out.Field(i).CanSet() && v.Type().Field(i).IsExported() {
				out.Field(i).Set(cloneValue(v.Field(i)))
			}
		}
		return out
	case reflect.Slice:
		if v.IsNil() {
			return reflect.Zero(v.Type())
		}
		out := reflect.MakeSlice(v.Type(), v.Len(), v.Len())
		for i := 0; i < v.Len(); i++ {
			out.Index(i).Set(cloneValue(v.Index(i)))
		}
		return out
	case reflect.Map:
		if v.IsNil() {
			return reflect.Zero(v.Type())
		}
		out := reflect.MakeMapWithSize(v.Type(), v.Len())
		iter := v.MapRange()
		for iter.Next() {
			out.SetMapIndex(iter.Key(), cloneValue(iter.Value()))
		}
		return out
	}
	return v
}

// ownedElementRead recognizes an argument that reads an element of the
// root function's owned array — a local or parameter of type `[N]T` — at
// a constant index: the expression to substitute for the parameter.
func (in *inliner) ownedElementRead(arg ast.Expression) (ast.Expression, bool) {
	index, isIndex := arg.(*ast.IndexExpression)
	if !isIndex || index.Dot {
		return nil, false
	}
	base, isIdent := index.Left.(*ast.Identifier)
	if !isIdent {
		return nil, false
	}
	position, isConst := constantValue(index.Index)
	if !isConst || position < 0 {
		return nil, false
	}
	root := in.functions[in.root]
	if root == nil {
		return nil, false
	}
	owned := func(typ ast.Expression) bool {
		if !isArraySyntax(typ) {
			return false
		}
		length := typ.(*ast.IndexExpression).Index.(*ast.IntegerLiteral).Value
		return position < length
	}
	for _, p := range root.Parameters {
		if p != nil && p.Name != nil && p.Name.Value == base.Value {
			if owned(p.Type) {
				return arg, true
			}
			return nil, false
		}
	}
	found := false
	walk(root.Body, func(n ast.Node) {
		if d, isDecl := n.(*ast.VariableDeclaration); isDecl && d.Name != nil && d.Name.Value == base.Value && d.Type != nil && owned(d.Type) {
			found = true
		}
	})
	return arg, found
}

// isArraySyntax reports an owned array type `[N]T`, N a literal.
func isArraySyntax(typ ast.Expression) bool {
	index, isIndex := typ.(*ast.IndexExpression)
	if !isIndex || index.Dot {
		return false
	}
	n, isLit := index.Index.(*ast.IntegerLiteral)
	return isLit && n.Value > 0
}

// inPlaceParameter recognizes `v = f(…, v, …)` where f copies that
// parameter into the local it returns and never reads it again:
//
//	f: (state: T, …): T { next: T = state; …; next }
//
// The parameter is mentioned exactly once, as the whole initializer of
// f's return-slot local (returnSlotLocal); no other argument mentions v.
// Expanded in place (expandInPlace), the call's copy in and copy out are
// identities on v and go: the body runs on the caller's variable itself.
// The index of that parameter is returned.
func inPlaceParameter(callee *ast.FunctionStatement, call *ast.InvocationExpression, target string) (int, bool) {
	slot := returnSlotLocal(callee)
	if slot == "" {
		return 0, false
	}
	at := -1
	for i, arg := range call.Arguments {
		if isName(arg, target) {
			if at >= 0 {
				return 0, false
			}
			at = i
		} else if mentionsName(arg, target) {
			return 0, false
		}
	}
	if at < 0 || at < lastArgumentWrite(call.Arguments) {
		return 0, false
	}
	param := callee.Parameters[at].Name.Value
	if !isAggregateSyntax(callee.Parameters[at].Type) || callee.Parameters[at].Type.String() != callee.ReturnType.String() {
		return 0, false
	}
	mentions := 0
	walk(callee.Body, func(n ast.Node) {
		if id, isId := n.(*ast.Identifier); isId && id.Value == param {
			mentions++
		}
	})
	block, isBlock := callee.Body.(*ast.BlockExpression)
	if mentions != 1 || !isBlock || block.Block == nil {
		return 0, false
	}
	for _, stmt := range block.Block.Statements {
		if decl, isDecl := stmt.(*ast.VariableDeclaration); isDecl && decl.Name != nil && decl.Name.Value == slot {
			return at, isName(decl.Value, param)
		}
	}
	return 0, false
}

// expandInPlace splices `target = f(args)` as f's body run on target: the
// other parameters bind as expand binds them, the return-slot local is
// renamed to target and its declaration from the parameter dropped (an
// identity copy), and the trailing result expression dropped (an
// identity assignment). What remains reads and writes target where f read
// and wrote its copy — the same values, since f never read the parameter
// again (inPlaceParameter).
func (in *inliner) expandInPlace(callee *ast.FunctionStatement, call *ast.InvocationExpression, at int, target string) []ast.Statement {
	in.counter++
	prefix := fmt.Sprintf("$inl%d_", in.counter)
	body := cloneNode(callee.Body).(*ast.BlockExpression)
	slot := returnSlotLocal(callee)
	rename := map[string]string{slot: target}
	substitute, declared := in.bindArguments(callee, call, prefix, rename, at)
	walk(body, func(n ast.Node) {
		if d, isDecl := n.(*ast.VariableDeclaration); isDecl && d.Name != nil && d.Name.Value != slot {
			rename[d.Name.Value] = prefix + d.Name.Value
			in.locals[prefix+d.Name.Value] = true
		}
	})
	renameBound(body, rename)
	if len(substitute) > 0 {
		substituteBound(body, substitute)
	}
	var out []ast.Statement
	for _, d := range declared {
		out = append(out, d)
	}
	in.added += len(declared)
	in.stack = append(in.stack, callee.Name.Value)
	stmts := body.Block.Statements
	stmts = stmts[:len(stmts)-1] // the trailing `next`, now `target = target`
	var kept []ast.Statement
	for _, stmt := range stmts {
		if decl, isDecl := stmt.(*ast.VariableDeclaration); isDecl && decl.Name != nil && decl.Name.Value == target {
			continue // `next: T = state`, now an identity copy
		}
		kept = append(kept, stmt)
	}
	kept = in.statements(kept)
	out = append(out, kept...)
	in.added += len(kept)
	in.stack = in.stack[:len(in.stack)-1]
	return out
}
