package lowering

import (
	"reflect"
	"strconv"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/hostform"
	"github.com/SCKelemen/oak/typechecker"
)

// LowerProgram performs lowering/desugaring transformations on the AST
// This transforms high-level operations (indexing, slicing) into core intrinsics
// that the C backend can easily handle
func LowerProgram(program *ast.Program, tc *typechecker.TypeChecker) *ast.Program {
	lowered := &ast.Program{
		Statements:           make([]ast.Statement, 0, len(program.Statements)),
		LeadingTriviaTokens:  program.LeadingTriviaTokens,
		TrailingTriviaTokens: program.TrailingTriviaTokens,
	}

	for _, stmt := range program.Statements {
		lowered.Statements = append(lowered.Statements, lowerStatement(stmt, tc))
	}

	return lowered
}

// lowerStatement lowers a statement
func lowerStatement(stmt ast.Statement, tc *typechecker.TypeChecker) ast.Statement {
	switch s := stmt.(type) {
	case *ast.VariableDeclaration:
		return lowerVariableDeclaration(s, tc)
	case *ast.ExpressionStatement:
		// A statement-position Bool match (the condition sugar of
		// docs/spec/10-syntax.md §3a, or an explicit true/false match)
		// lowers to the internal branch statement, so side-effecting
		// branches emit as C if/else.
		if match, isMatch := s.Expression.(*ast.MatchExpression); isMatch {
			if branch, isBranch := lowerBoolMatchStatement(match, tc); isBranch {
				return branch
			}
		}
		return &ast.ExpressionStatement{
			BaseNode:   s.BaseNode,
			Token:      s.Token,
			Expression: lowerExpression(s.Expression, tc),
			Discard:    s.Discard,
		}
	case *ast.FunctionStatement:
		return lowerFunctionStatement(s, tc)
	case *ast.BlockStatement:
		return lowerBlockStatement(s, tc)
	case *ast.AssignmentStatement:
		return &ast.AssignmentStatement{
			BaseNode: s.BaseNode,
			Token:    s.Token,
			Name:     s.Name,
			Value:    lowerExpression(s.Value, tc),
		}
	case *ast.IndexAssignmentStatement:
		// The target stays an index expression (the store lowering is a
		// backend decision); its parts are lowered. Dot rides along: a
		// field name is not an expression and is never index-lowered.
		targetIndex := s.Target.Index
		if !s.Target.Dot {
			targetIndex = lowerSequenceBound(s.Target.Index, tc)
		}
		return &ast.IndexAssignmentStatement{
			BaseNode: s.BaseNode,
			Token:    s.Token,
			Target: &ast.IndexExpression{
				BaseNode: s.Target.BaseNode,
				Token:    s.Target.Token,
				Left:     lowerExpression(s.Target.Left, tc),
				Index:    targetIndex,
				Dot:      s.Target.Dot,
			},
			Value: lowerExpression(s.Value, tc),
		}
	case *ast.IfStatement:
		loweredIf := &ast.IfStatement{
			BaseNode:  s.BaseNode,
			Token:     s.Token,
			Condition: lowerExpression(s.Condition, tc),
		}
		if s.Consequence != nil {
			loweredIf.Consequence = lowerBlockStatement(s.Consequence, tc)
		}
		switch alternative := s.Alternative.(type) {
		case *ast.IfStatement:
			loweredIf.Alternative = lowerStatement(alternative, tc)
		case *ast.BlockStatement:
			loweredIf.Alternative = lowerBlockStatement(alternative, tc)
		}
		return loweredIf
	case *ast.WhileStatement:
		lowered := &ast.WhileStatement{
			BaseNode:  s.BaseNode,
			Token:     s.Token,
			Condition: lowerExpression(s.Condition, tc),
		}
		if s.Body != nil {
			if body, ok := lowerStatement(s.Body, tc).(*ast.BlockStatement); ok {
				lowered.Body = body
			} else {
				lowered.Body = s.Body
			}
		}
		return lowered
	case *ast.UnsafeBlock:
		lowered := &ast.UnsafeBlock{
			BaseNode: s.BaseNode,
			Token:    s.Token,
		}
		if s.Body != nil {
			if body, ok := lowerStatement(s.Body, tc).(*ast.BlockStatement); ok {
				lowered.Body = body
			} else {
				lowered.Body = s.Body
			}
		}
		return lowered
	default:
		// Other statement types don't need lowering
		return stmt
	}
}

// lowerVariableDeclaration lowers variable declarations
func lowerVariableDeclaration(vd *ast.VariableDeclaration, tc *typechecker.TypeChecker) *ast.VariableDeclaration {
	if vd.Value != nil {
		return &ast.VariableDeclaration{
			BaseNode:    vd.BaseNode,
			Token:       vd.Token,
			Name:        vd.Name,
			Type:        tc.LoweredDeclarationAnnotation(vd),
			Value:       lowerExpression(vd.Value, tc),
			Section:     vd.Section,
			Measured:    vd.Measured,
			Threadgroup: vd.Threadgroup,
			// Set by the native backend before the lowering runs: the C
			// emitter reads it off the lowered declaration.
			NativeAddressed: vd.NativeAddressed,
		}
	}
	return vd
}

// lowerFunctionStatement lowers function statements
func lowerFunctionStatement(fn *ast.FunctionStatement, tc *typechecker.TypeChecker) *ast.FunctionStatement {
	if fn == nil {
		return nil
	}
	if fn.Name == nil {
		return nil
	}
	// Extern bindings have no Oak body to lower (docs/spec/92-ffi.md).
	if fn.ExternSymbol != "" {
		return fn
	}
	// A template is lowered as its instances: the checker has replaced
	// every template of the package by them, and left one declared inside
	// a body in the body beside them, typed by nothing
	// (typechecker.DeclaresTemplate, docs/spec/20-types.md section 11.2).
	// No lane emits the declaration, so it stays as it is written.
	if typechecker.DeclaresTemplate(fn) {
		return fn
	}
	// A kernel with lanes, threadgroup memory, or barriers runs on the host
	// in its host form (docs/spec/56-kernels.md section 2a): the body
	// once per lane per position, phase by phase. The kernel analysis has
	// already reported a body the form cannot take.
	if fn.Kernel {
		if host, err := hostform.Rewrite(fn); err == nil && host != nil {
			fn = host
		}
	}
	if fn.Body != nil {
		// Body is an Expression - just lower it recursively. A block body's
		// final statement is the function's return position: a match there
		// must stay a match (the backend emits it with arms in return
		// position), never the statement-form branch conversion.
		var loweredBody ast.Expression
		if block, isBlock := fn.Body.(*ast.BlockExpression); isBlock && block.Block != nil && len(block.Block.Statements) > 0 {
			loweredBody = lowerFunctionBodyBlock(block, tc)
		} else {
			loweredBody = lowerExpression(fn.Body, tc)
		}
		return &ast.FunctionStatement{
			BaseNode:     fn.BaseNode,
			Token:        fn.Token,
			EndToken:     fn.EndToken,
			TypeParams:   fn.TypeParams,
			Name:         fn.Name,
			Receiver:     fn.Receiver,
			Lowering:     fn.Lowering, // the protocol projection's compiler-known lowering rides along
			Parameters:   fn.Parameters,
			ReturnType:   fn.ReturnType,
			Body:         loweredBody,
			AsmBacked:    fn.AsmBacked,
			AsmArch:      fn.AsmArch,
			NativeBacked: fn.NativeBacked,
			Exported:     fn.Exported,
			Opaque:       fn.Opaque,
			Kernel:       fn.Kernel,
			// The dispatch clause is the backend's to lower (docs/spec/
			// 93-simd.md section 6): the probe, the branch, the mode.
			Dispatch: fn.Dispatch,
			// The C ABI symbol of an explicit export travels with the
			// definition to the backend (docs/spec/92-ffi.md section 2.9).
			ExportSymbol: fn.ExportSymbol,
		}
	}
	return fn
}

// lowerBoolMatchStatement converts a statement-position match whose arms
// are Bool-literal (or trailing wildcard) patterns into the internal branch
// statement (ast.IfStatement — no surface keyword; the surface form is the
// `?` condition sugar). Reports false for any other match shape.
func lowerBoolMatchStatement(match *ast.MatchExpression, tc *typechecker.TypeChecker) (ast.Statement, bool) {
	if match.Scrutinee == nil || len(match.Arms) == 0 || len(match.Arms) > 2 {
		return nil, false
	}
	var trueBody, falseBody ast.Expression
	for i, arm := range match.Arms {
		switch pattern := arm.Pattern.(type) {
		case *ast.LiteralPattern:
			boolLit, isBool := pattern.Value.(*ast.Boolean)
			if !isBool {
				return nil, false
			}
			if boolLit.Value {
				trueBody = arm.Body
			} else {
				falseBody = arm.Body
			}
		case *ast.WildcardPattern:
			// A trailing wildcard covers the remaining case.
			if i != len(match.Arms)-1 {
				return nil, false
			}
			if trueBody == nil {
				trueBody = arm.Body
			} else {
				falseBody = arm.Body
			}
		default:
			return nil, false
		}
	}
	if trueBody == nil {
		return nil, false
	}

	branch := &ast.IfStatement{
		BaseNode:    match.BaseNode,
		Token:       match.Token,
		Condition:   lowerExpression(match.Scrutinee, tc),
		Consequence: branchBlock(trueBody, tc),
	}
	if falseBlock := branchBlock(falseBody, tc); falseBlock != nil && len(falseBlock.Statements) > 0 {
		branch.Alternative = falseBlock
	}
	return branch, true
}

// branchBlock normalizes a lowered arm body into a block of statements.
func branchBlock(body ast.Expression, tc *typechecker.TypeChecker) *ast.BlockStatement {
	if body == nil {
		return nil
	}
	lowered := lowerExpression(body, tc)
	if block, isBlock := lowered.(*ast.BlockExpression); isBlock {
		if block.Block == nil {
			return &ast.BlockStatement{}
		}
		return block.Block
	}
	return &ast.BlockStatement{
		Statements: []ast.Statement{&ast.ExpressionStatement{Expression: lowered}},
	}
}

// lowerFunctionBodyBlock lowers a value-position block (function bodies,
// match arm and branch bodies), keeping the final statement's expression
// form intact — the block's value.
func lowerFunctionBodyBlock(body *ast.BlockExpression, tc *typechecker.TypeChecker) *ast.BlockExpression {
	statements := body.Block.Statements
	lowered := make([]ast.Statement, 0, len(statements))
	for _, stmt := range statements[:len(statements)-1] {
		lowered = appendLoweredStatement(lowered, stmt, tc)
	}
	last := statements[len(statements)-1]
	if exprStmt, isExpr := last.(*ast.ExpressionStatement); isExpr {
		lowered = append(lowered, &ast.ExpressionStatement{
			BaseNode:   exprStmt.BaseNode,
			Token:      exprStmt.Token,
			Expression: lowerExpression(exprStmt.Expression, tc),
			Discard:    exprStmt.Discard,
		})
	} else {
		lowered = appendLoweredStatement(lowered, last, tc)
	}
	return &ast.BlockExpression{
		BaseNode: body.BaseNode,
		Token:    body.Token,
		Block: &ast.BlockStatement{
			BaseNode:   body.Block.BaseNode,
			Token:      body.Block.Token,
			Statements: lowered,
		},
	}
}

// lowerBlockStatement lowers block statements
func lowerBlockStatement(block *ast.BlockStatement, tc *typechecker.TypeChecker) *ast.BlockStatement {
	loweredStmts := make([]ast.Statement, 0, len(block.Statements))
	for _, stmt := range block.Statements {
		loweredStmts = appendLoweredStatement(loweredStmts, stmt, tc)
	}
	return &ast.BlockStatement{
		BaseNode:   block.BaseNode,
		Token:      block.Token,
		Statements: loweredStmts,
	}
}

// A declaration or assignment at any statement position may need a sequence
// of branches to compute its value, including the final statement of an arm.
func appendLoweredStatement(out []ast.Statement, stmt ast.Statement, tc *typechecker.TypeChecker) []ast.Statement {
	if hoisted, ok := hoistBoolMatchValue(stmt, tc); ok {
		return append(out, hoisted...)
	}
	return append(out, lowerStatement(stmt, tc))
}

// hoistBoolMatchValue expands `x: T = cond ? {…; a} | {…; b}` (and the
// assignment form) when either branch carries statements: the value form
// cannot inline into a C expression, so it becomes a declaration followed
// by if/else whose branches end in an assignment of the trailing value.
func hoistBoolMatchValue(stmt ast.Statement, tc *typechecker.TypeChecker) ([]ast.Statement, bool) {
	var name *ast.Identifier
	var match *ast.MatchExpression
	var lead ast.Statement

	switch s := stmt.(type) {
	case *ast.VariableDeclaration:
		candidate, isMatch := s.Value.(*ast.MatchExpression)
		if !isMatch {
			return nil, false
		}
		name = s.Name
		match = candidate
		lead = &ast.VariableDeclaration{
			BaseNode: s.BaseNode, Token: s.Token, Name: s.Name, Type: tc.LoweredDeclarationAnnotation(s), Section: s.Section, Measured: s.Measured, Threadgroup: s.Threadgroup,
		}
	case *ast.AssignmentStatement:
		candidate, isMatch := s.Value.(*ast.MatchExpression)
		if !isMatch {
			return nil, false
		}
		name = s.Name
		match = candidate
	default:
		return nil, false
	}

	trueBody, falseBody, isBool := boolMatchArms(match)
	if isBool {
		if !(branchCarriesStatements(trueBody) || branchCarriesStatements(falseBody)) {
			return nil, false
		}
		unshadowArm(trueBody, name.Value, name.Value+"__then")
		unshadowArm(falseBody, name.Value, name.Value+"__else")
		trueBlock, trueOK := branchAssignBlock(name, trueBody, tc)
		falseBlock, falseOK := branchAssignBlock(name, falseBody, tc)
		if !trueOK || !falseOK {
			return nil, false
		}

		branch := &ast.IfStatement{
			BaseNode:    match.BaseNode,
			Token:       match.Token,
			Condition:   lowerExpression(match.Scrutinee, tc),
			Consequence: trueBlock,
			Alternative: falseBlock,
		}
		if lead != nil {
			return []ast.Statement{lead, branch}, true
		}
		return []ast.Statement{branch}, true
	}

	// General value match (ADT/scalar arms): hoist to a declaration plus a
	// statement-position match whose arm bodies end in an assignment of
	// each arm's trailing value; the backend emits tag-guarded statement
	// blocks with payload bindings intact.
	// A payload with the destination name would capture the synthesized
	// assignment. Keep a value match so codegen uses a fresh result temporary.
	if !matchNeedsHoist(match) || match.BindsPayload(name.Value) {
		return nil, false
	}
	rewritten := &ast.MatchExpression{
		BaseNode:  match.BaseNode,
		Token:     match.Token,
		Scrutinee: lowerExpression(match.Scrutinee, tc),
	}
	for i, arm := range match.Arms {
		// The arm ends in `name = value`. A pattern binding the same name
		// (`n: u32 = f() ? | .Ok(n) => n + u32(1)`) would shadow the target
		// there, so the assignment wrote the binding and the declaration
		// kept its zero. The binding is renamed within its arm to a name
		// the compiler reserves (`__`), which no source name can take.
		pattern, body := arm.Pattern, arm.Body
		if patternBinds(pattern, name.Value) {
			fresh := name.Value + "__arm" + strconv.Itoa(i)
			renameBinding(reflect.ValueOf(pattern), name.Value, fresh)
			renameBinding(reflect.ValueOf(body), name.Value, fresh)
		} else {
			unshadowArm(body, name.Value, name.Value+"__arm"+strconv.Itoa(i))
		}
		armBlock, ok := branchAssignBlock(name, body, tc)
		if !ok {
			return nil, false
		}
		rewritten.Arms = append(rewritten.Arms, &ast.MatchArm{
			Token:   arm.Token,
			Pattern: pattern,
			Body:    &ast.BlockExpression{Token: arm.Token, Block: armBlock},
		})
	}
	hoisted := &ast.ExpressionStatement{Expression: rewritten}
	if lead != nil {
		return []ast.Statement{lead, hoisted}, true
	}
	return []ast.Statement{hoisted}, true
}

// unshadowArm renames a local the arm's own block declares with the
// target's name (`v: u32 = n ? | .Ok(x) => { v: u32 = x + u32(1); v } |
// ...`): the arm ends in `v = value`, which the inner local would take,
// leaving the target at zero. The declaration's name and every later
// statement are renamed; its initializer and the statements before it
// still read the target.
func unshadowArm(body ast.Expression, name, fresh string) {
	block, ok := body.(*ast.BlockExpression)
	if !ok || block.Block == nil {
		return
	}
	for k, stmt := range block.Block.Statements {
		decl, isDecl := stmt.(*ast.VariableDeclaration)
		if !isDecl || decl.Name == nil || decl.Name.Value != name {
			continue
		}
		decl.Name.Value = fresh
		decl.Name.Token.Literal = fresh
		for _, later := range block.Block.Statements[k+1:] {
			renameBinding(reflect.ValueOf(later), name, fresh)
		}
		return
	}
}

// patternBinds reports whether a match pattern binds name: a catch-all
// binding, or a variant's payload binding.
func patternBinds(pattern ast.Pattern, name string) bool {
	switch p := pattern.(type) {
	case *ast.BindingPattern:
		return p.Name != nil && p.Name.Value == name
	case *ast.VariantPattern:
		if p.Payload != nil {
			return patternBinds(p.Payload, name)
		}
	}
	return false
}

// renameBinding renames the references to a binding in a pattern or arm
// body: identifiers in value position and binding names, never a member
// label (`p.n`), a variant name (`.n`) or a record literal's field.
func renameBinding(v reflect.Value, from, to string) {
	switch v.Kind() {
	case reflect.Interface, reflect.Pointer:
		if v.IsNil() {
			return
		}
		switch n := v.Interface().(type) {
		case *ast.Identifier:
			if n.Value == from {
				n.Value = to
				n.Token.Literal = to
			}
			return
		case *ast.IndexExpression:
			renameBinding(reflect.ValueOf(n.Left), from, to)
			if !n.Dot {
				renameBinding(reflect.ValueOf(n.Index), from, to)
			}
			return
		case *ast.VariantExpression:
			renameBinding(reflect.ValueOf(n.Payload), from, to)
			return
		case *ast.VariantPattern:
			renameBinding(reflect.ValueOf(n.Payload), from, to)
			return
		}
		renameBinding(v.Elem(), from, to)
	case reflect.Struct:
		for i := 0; i < v.NumField(); i++ {
			if v.Type().Field(i).IsExported() {
				renameBinding(v.Field(i), from, to)
			}
		}
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			renameBinding(v.Index(i), from, to)
		}
	}
}

// matchNeedsHoist reports whether a value-position match cannot inline as a
// C expression: variant patterns need tag guards and payload bindings, a
// named catch-all (`| other => ...`) needs its binding declared, and
// statement-bearing block arms need statement position.
func matchNeedsHoist(match *ast.MatchExpression) bool {
	// A call scrutinee is evaluated once in statement position (a
	// temporary); the inline ternary chain would call it once per arm.
	if _, isCall := match.Scrutinee.(*ast.InvocationExpression); isCall {
		return true
	}
	for _, arm := range match.Arms {
		if _, isVariant := arm.Pattern.(*ast.VariantPattern); isVariant {
			return true
		}
		if binding, isBinding := arm.Pattern.(*ast.BindingPattern); isBinding && binding.Name != nil && binding.Name.Value != "_" {
			return true
		}
		if branchCarriesStatements(arm.Body) {
			return true
		}
	}
	return false
}

// boolMatchArms classifies a two-arm Bool condition match (true/false
// literal patterns, trailing wildcard admitted).
func boolMatchArms(match *ast.MatchExpression) (trueBody, falseBody ast.Expression, ok bool) {
	if match.Scrutinee == nil || len(match.Arms) != 2 {
		return nil, nil, false
	}
	for i, arm := range match.Arms {
		switch pattern := arm.Pattern.(type) {
		case *ast.LiteralPattern:
			boolLit, isBool := pattern.Value.(*ast.Boolean)
			if !isBool {
				return nil, nil, false
			}
			if boolLit.Value {
				trueBody = arm.Body
			} else {
				falseBody = arm.Body
			}
		case *ast.WildcardPattern:
			if i != 1 {
				return nil, nil, false
			}
			if trueBody == nil {
				trueBody = arm.Body
			} else {
				falseBody = arm.Body
			}
		default:
			return nil, nil, false
		}
	}
	return trueBody, falseBody, trueBody != nil && falseBody != nil
}

func branchCarriesStatements(body ast.Expression) bool {
	switch e := body.(type) {
	case *ast.MatchExpression:
		return matchNeedsHoist(e)
	case *ast.BlockExpression:
		if e.Block != nil && len(e.Block.Statements) == 1 {
			if tail, ok := e.Block.Statements[0].(*ast.ExpressionStatement); ok {
				return branchCarriesStatements(tail.Expression)
			}
		}
		return e.Block != nil && len(e.Block.Statements) > 1
	}
	return false
}

// branchAssignBlock lowers one value branch and assigns its trailing value.
// A nested match can itself require branches to fill the destination.
func branchAssignBlock(name *ast.Identifier, body ast.Expression, tc *typechecker.TypeChecker) (*ast.BlockStatement, bool) {
	block, isBlock := body.(*ast.BlockExpression)
	result := &ast.BlockStatement{}
	if isBlock {
		if block.Block == nil || len(block.Block.Statements) == 0 {
			return nil, false
		}
		statements := block.Block.Statements
		trailing, ok := statements[len(statements)-1].(*ast.ExpressionStatement)
		if !ok || trailing.Discard {
			return nil, false
		}
		result.BaseNode, result.Token = block.Block.BaseNode, block.Block.Token
		for _, inner := range statements[:len(statements)-1] {
			if decl, ok := inner.(*ast.VariableDeclaration); ok && decl.Name.Value == name.Value {
				// This arm shadows the target of the synthesized assignment.
				return nil, false
			}
			result.Statements = appendLoweredStatement(result.Statements, inner, tc)
		}
		body = trailing.Expression
	}
	result.Statements = appendLoweredStatement(result.Statements, &ast.AssignmentStatement{Name: name, Value: body}, tc)
	return result, true
}

// lowerExpression lowers an expression
func lowerExpression(expr ast.Expression, tc *typechecker.TypeChecker) ast.Expression {
	switch e := expr.(type) {
	case *ast.IndexExpression:
		return lowerIndexExpression(e, tc)
	case *ast.SliceExpression:
		return lowerSliceExpression(e, tc)
	case *ast.InfixExpression:
		return &ast.InfixExpression{
			BaseNode: e.BaseNode,
			Token:    e.Token,
			Left:     lowerExpression(e.Left, tc),
			Operator: e.Operator,
			Right:    lowerExpression(e.Right, tc),
		}
	case *ast.PrefixExpression:
		return &ast.PrefixExpression{
			BaseNode: e.BaseNode,
			Token:    e.Token,
			Operator: e.Operator,
			Right:    lowerExpression(e.Right, tc),
		}
	case *ast.InvocationExpression:
		return lowerInvocationExpression(e, tc)
	case *ast.ArrayLiteral:
		// Elements are ordinary value expressions. Keep the optional typed
		// literal prefix unchanged: it is type syntax, not an index expression.
		// A bare literal that left the checker without a shape takes the
		// one its checked type spells, so a backend reads a typed literal:
		// `[]T{ ... }` for a literal that no context typed, which the
		// checker makes a view of its own storage
		// (docs/spec/90-backend.md section 6a).
		lowered := *e
		lowered.Type = tc.LoweredListLiteralShape(e)
		lowered.Elements = make([]ast.Expression, 0, len(e.Elements))
		for _, element := range e.Elements {
			lowered.Elements = append(lowered.Elements, lowerExpression(element, tc))
		}
		return &lowered
	case *ast.RecordLiteral:
		// FieldOrder is authoritative evaluation/source order. Rebuild both
		// representations with the same lowered values, while retaining legacy
		// map-only fields without fabricating an order for them.
		lowered := *e
		lowered.Fields = make(map[string]ast.Expression, len(e.Fields))
		lowered.FieldOrder = make([]ast.RecordField, 0, len(e.FieldOrder))
		ordered := make(map[string]struct{}, len(e.FieldOrder))
		for _, field := range e.FieldOrder {
			// Rewrites can replace a lookup-map value or clone the two
			// representations separately. Lower the tree actually checked.
			checked, present := e.Fields[field.Name]
			if !present {
				checked = field.Value
			}
			value := lowerExpression(checked, tc)
			copied := field
			copied.Value = value
			lowered.FieldOrder = append(lowered.FieldOrder, copied)
			ordered[field.Name] = struct{}{}
			if present {
				lowered.Fields[field.Name] = value
			}
		}
		for name, value := range e.Fields {
			if _, present := ordered[name]; present {
				continue
			}
			lowered.Fields[name] = lowerExpression(value, tc)
		}
		return &lowered
	case *ast.VariantExpression:
		// Constructor payloads are ordinary expressions: lower their indexing
		// and calls too, while preserving the variant's resolution identity.
		lowered := *e
		lowered.Payload = lowerExpression(e.Payload, tc)
		return &lowered
	case *ast.MatchExpression:
		lowered := &ast.MatchExpression{
			BaseNode:  e.BaseNode,
			Token:     e.Token, // position keys resolution records
			Scrutinee: lowerExpression(e.Scrutinee, tc),
		}
		for _, arm := range e.Arms {
			lowered.Arms = append(lowered.Arms, &ast.MatchArm{
				Token:   arm.Token,
				Pattern: arm.Pattern,
				Body:    lowerExpression(arm.Body, tc),
			})
		}
		return lowered
	case *ast.QuantifierExpression:
		// The body lowers as a block value; the binders are untouched.
		if e.Body == nil || e.Body.Block == nil || len(e.Body.Block.Statements) == 0 {
			return e
		}
		return &ast.QuantifierExpression{
			BaseNode:  e.BaseNode,
			Token:     e.Token,
			Universal: e.Universal,
			Binders:   e.Binders,
			Body:      lowerFunctionBodyBlock(e.Body, tc),
		}
	case *ast.BlockExpression:
		// A block expression's final statement is its VALUE: it lowers as
		// an expression (a tail match stays a match for return-position
		// emission), never through the statement-form conversion.
		if e.Block == nil || len(e.Block.Statements) == 0 {
			return e
		}
		return lowerFunctionBodyBlock(e, tc)
	case *ast.FunctionLiteral:
		return lowerFunctionLiteral(e, tc)
	default:
		// Other expressions don't need lowering
		return expr
	}
}

// lowerFunctionLiteral lowers the body of a function literal as the body
// of a function is lowered: its statements one by one, and its last
// statement as the value it is (lowerFunctionBodyBlock).
//
// The literal used to pass through as it was written, so nothing the
// lowering does for a body was done for a literal's, and the backend,
// which lifts the literal to a function of the program, was handed
// statements no other body holds. An inferred local had no annotation
// (typechecker.LoweredDeclarationAnnotation), and a backend declares a
// local without one at its default: `r := q` over an `i64` was an `i32`,
// cut in every build, where the interpreter and both decision procedures
// of `oak prove` keep the value; over a sum type it stopped the C
// compiler. A bare list literal had no shape
// (typechecker.LoweredListLiteralShape). An index, a slice bound and the
// index of a store wider than 64 bits were not saturated
// (lowerSequenceBound), the backend cut them to 64 bits before the bounds
// check, and an index of 2^64 + 1 read or wrote element 1 where the same
// body in a function traps (docs/spec/90-backend.md section 6a).
//
// The copy is the lowering's: the checked tree keeps the literal as it was
// written, as it keeps every statement the lowering copies.
func lowerFunctionLiteral(literal *ast.FunctionLiteral, tc *typechecker.TypeChecker) ast.Expression {
	if literal.Body == nil || len(literal.Body.Statements) == 0 {
		return literal
	}
	lowered := *literal
	lowered.Body = lowerFunctionBodyBlock(&ast.BlockExpression{
		BaseNode: literal.Body.BaseNode,
		Token:    literal.Body.Token,
		Block:    literal.Body,
	}, tc).Block
	return &lowered
}

// lowerIndexExpression lowers arr[i] to core_index(arr, i)
func lowerIndexExpression(expr *ast.IndexExpression, tc *typechecker.TypeChecker) ast.Expression {
	return lowerIndex(expr, tc, false)
}

// lowerIndex lowers arr[i] to core_index(arr, i). libraryForm says the
// expression is the callee of a call that is a form of a compiler-known
// library, or may be one (libraryCallee): such a callee is written with
// brackets and is no index.
func lowerIndex(expr *ast.IndexExpression, tc *typechecker.TypeChecker, libraryForm bool) ast.Expression {
	// Member access spelled with '.' (record fields, library members, ADT
	// constructors) is not element indexing: only bracket indexing lowers
	// to bounds-checked core_index. The receiver still lowers.
	if expr.Dot {
		return &ast.IndexExpression{
			BaseNode: expr.BaseNode,
			Token:    expr.Token,
			Left:     lowerExpression(expr.Left, tc),
			Index:    expr.Index,
			Dot:      true,
		}
	}
	// The three forms below are forms of a compiler-known library, and
	// are read as such only where the call they are the callee of is the
	// library's (libraryCallee): an array named `arm64` indexed by a
	// binding named `rev32`, and an element of a field named `borrow` of
	// a binding named `c`, are indexed like any other.
	if libraryForm {
		// Library member access (c.Int, arm64.clz64, simd.load_u8x16,
		// ...) is not element indexing: preserve the shape for the
		// backend (docs/spec/92-ffi.md, docs/spec/93-simd.md). (Defense
		// in depth for accesses constructed without the Dot mark.)
		if base, ok := expr.Left.(*ast.Identifier); ok && typechecker.CompilerKnownLibrary(base.Value) {
			if member, ok := expr.Index.(*ast.Identifier); ok && typechecker.KnownLibraryMember(base.Value, member.Value) {
				return expr
			}
		}
		// The callee of an inbound buffer borrow, c.borrow[T]
		// (docs/spec/92-ffi.md section 2.7), names an element type, not
		// an element.
		if typechecker.ForeignBorrowCallee(expr) {
			return expr
		}
		// The callee of a message send, c.msg_send[(params) -> ret]
		// (docs/spec/92-ffi.md section 2.12), carries a signature, not
		// an element index.
		if _, isSend := typechecker.MessageSendCallee(expr); isSend {
			return expr
		}
	}
	// Create a call to core_index intrinsic
	coreIndex := &ast.Identifier{
		Token: expr.Token,
		Value: "core_index",
	}
	return &ast.InvocationExpression{
		BaseNode:       expr.BaseNode,
		Token:          expr.Token,
		Function:       coreIndex,
		CheckedBinding: ast.CallIntrinsic,
		Arguments: []ast.Expression{
			lowerExpression(expr.Left, tc),
			lowerSequenceBound(expr.Index, tc),
		},
	}
}

// lowerSliceExpression lowers arr[i:j] to core_slice(arr, i, j)
// Handles normalization: nil low -> 0, nil high -> len
func lowerSliceExpression(expr *ast.SliceExpression, tc *typechecker.TypeChecker) ast.Expression {
	// Create a call to core_slice intrinsic
	coreSlice := &ast.Identifier{
		Token: expr.Token,
		Value: "core_slice",
	}

	// Normalize bounds: nil low -> 0, nil high -> len(seq)
	low := expr.Low
	if low == nil {
		// Default low bound is 0
		low = &ast.IntegerLiteral{
			Token: expr.Token,
			Value: 0,
		}
	} else {
		low = lowerSequenceBound(low, tc)
	}

	// Omit the upper argument for a suffix. The backend takes the length
	// from the already evaluated receiver, even when the receiver is a call.
	args := []ast.Expression{lowerExpression(expr.Seq, tc), low}
	if expr.High != nil {
		args = append(args, lowerSequenceBound(expr.High, tc))
	}
	return &ast.InvocationExpression{
		BaseNode:       expr.BaseNode,
		Token:          expr.Token,
		Function:       coreSlice,
		Arguments:      args,
		CheckedBinding: ast.CallIntrinsic,
	}
}

// lowerSequenceBound preserves a wide operand's range before the sequence
// helper accepts it as a u64. UINT64_MAX exceeds every sequence length, so
// saturation preserves both admissibility and the value of every valid bound.
// It cannot trap early, including before a store RHS or a later slice bound.
func lowerSequenceBound(bound ast.Expression, tc *typechecker.TypeChecker) ast.Expression {
	lowered := lowerExpression(bound, tc)
	if !tc.WideSequenceBound(bound) {
		return lowered
	}
	return &ast.InvocationExpression{
		Function:       &ast.Identifier{Value: "u64_saturating_u128"},
		Arguments:      []ast.Expression{lowered},
		CheckedBinding: ast.CallIntrinsic,
	}
}

// lowerInvocationExpression lowers invocation expressions (recursively)
func lowerInvocationExpression(expr *ast.InvocationExpression, tc *typechecker.TypeChecker) *ast.InvocationExpression {
	loweredArgs := make([]ast.Expression, 0, len(expr.Arguments))
	id, named := expr.Function.(*ast.Identifier)
	subslice := named && id.Value == "subslice" && expr.CheckedBinding == ast.CallIntrinsic && len(expr.Arguments) == 3
	for i, arg := range expr.Arguments {
		if subslice && i > 0 {
			loweredArgs = append(loweredArgs, lowerSequenceBound(arg, tc))
		} else {
			loweredArgs = append(loweredArgs, lowerExpression(arg, tc))
		}
	}
	lowered := *expr
	if access, bracketed := expr.Function.(*ast.IndexExpression); bracketed {
		lowered.Function = lowerIndex(access, tc, libraryCallee(expr))
	} else {
		lowered.Function = lowerExpression(expr.Function, tc)
	}
	lowered.Arguments = loweredArgs
	return &lowered
}

// libraryCallee reports whether the callee of a call may be a form of a
// compiler-known library, `arm64.rev32`, `c.borrow[T]`, `c.msg_send[(c.Int)
// -> c.Ptr]`: the type checker marked the call as the library's
// (ast.CallLibrary; docs/spec/92-ffi.md section 2). A call that carries
// nothing of the checker's is read by its spelling, as every such callee
// was: one of a tree no checker typed, and one in the arm of a match that
// an instance of a generic function excludes, which no checker types
// (docs/spec/35-pattern-analysis.md section 7.1). A call the checker bound
// to something of the program's is no form of a library, whatever its
// callee is spelled like.
//
// This and the test of `subslice` above are the places the lowering reads
// the callee of a call; callee_sites_test.go holds its source to that.
func libraryCallee(call *ast.InvocationExpression) bool {
	return call.CheckedBinding == ast.CallLibrary || call.CheckedBinding == ast.CallUnresolved && call.ResolvedMethod == ""
}

// NormalizeSliceBounds normalizes slice bounds for negative indices
// This is a helper that can be used during type checking or lowering
// For now, we only handle literal negative indices at compile time
func NormalizeSliceBounds(seqType typechecker.Type, low, high ast.Expression) (ast.Expression, ast.Expression) {
	// If low is a negative integer literal, normalize it
	if lowLit, ok := low.(*ast.IntegerLiteral); ok && lowLit.Value < 0 {
		// For now, we'll leave negative indices to runtime handling
		// In a full implementation, we'd compute: len - abs(value)
		// This requires knowing the length at compile time
	}

	// If high is a negative integer literal, normalize it
	if highLit, ok := high.(*ast.IntegerLiteral); ok && highLit.Value < 0 {
		// Similar to low, normalize at runtime or compile-time if possible
	}

	return low, high
}
