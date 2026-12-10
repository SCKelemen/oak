package compiler

import (
	"fmt"
	"reflect"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// Law verification before consumption (docs/spec/10-syntax.md section
// 14a). A declared law is the author's claim, but a transformation such as
// `order bounded` may regroup only a law that has been established for the
// exact operator semantics. The compiler therefore decides each declared
// law it could consume, on a checked copy of the program, with the same
// bit-level decider `oak prove` uses (asm.DecideTheoremWith). A law the
// decider refutes is false (u32 subtraction is not associative); one it
// does not settle is unproved. Neither may drive a rewrite: the ordinary
// profile keeps the exact named order and records a warning, and the
// strict and verified profiles refuse the transformation.

// lawDecidableTypes are the operand types whose equality is the equality
// the law means (the same set prove/laws.go states theorems over).
var lawDecidableTypes = map[string]bool{
	"u8": true, "u16": true, "u32": true, "u64": true, "u128": true,
	"i8": true, "i16": true, "i32": true, "i64": true, "Bool": true,
}

// treeHasBoundedOrder reports whether the program asks for the one
// law-dependent transformation, `order bounded`. The block carries its
// order, so this reads the tree structurally; printing the whole program
// to search its spelling allocated the program once per compile.
func treeHasBoundedOrder(program *ast.Program) bool {
	if program == nil {
		return false
	}
	found := false
	optIRWalk(reflectValue(program), func(node any) bool {
		if found {
			return false
		}
		block, ok := node.(*ast.BlockStatement)
		if ok && block.Order == "bounded" {
			found = true
			return false
		}
		return true
	})
	return found
}

// verifyLawVerdicts checks a parsed and lowered program on a copy, so the
// law functions are seen with the exact bodies and names the compiler
// will use, and returns each law's status. A failure to prepare the copy
// leaves every law unproved: the caller's gate is conservative.
func (comp Compilation) verifyLawVerdicts(tree *SyntaxTree, newTypeChecker func() *typechecker.TypeChecker, checkTypes func(*typechecker.TypeChecker, *ast.Program)) map[typechecker.LawKey]typechecker.LawVerdict {
	verdicts := map[typechecker.LawKey]typechecker.LawVerdict{}
	if tree == nil || tree.Root == nil {
		return verdicts
	}
	clone, ok := cloneSyntax(reflectValue(tree.Root)).Interface().(*ast.Program)
	if !ok || clone == nil {
		return verdicts
	}
	tc := newTypeChecker()
	checkTypes(tc, clone)
	if typecheckerHasErrors(tc) {
		return verdicts
	}
	// Operator calls in a law body are the calls the checker bound, not
	// the builtin reading of the operator's spelling.
	rewriteOperatorCalls(clone, tc, nil)
	return lawVerdictsIn(newSynth("law-verification", nil), clone, tc)
}

// reflectValue is the reflect.ValueOf helper cloneSyntax takes; kept as a
// variable so this file's only use of reflection is one line.
func reflectValue(node any) reflect.Value { return reflect.ValueOf(node) }

func typecheckerHasErrors(tc *typechecker.TypeChecker) bool {
	for _, d := range tc.Diagnostics() {
		if d != nil && d.Severity == diagnostic.SeverityError {
			return true
		}
	}
	return false
}

// lawVerdictsIn decides every declared law of a checked program.
func lawVerdictsIn(s *synth, program *ast.Program, tc *typechecker.TypeChecker) map[typechecker.LawKey]typechecker.LawVerdict {
	verdicts := map[typechecker.LawKey]typechecker.LawVerdict{}
	functions := map[string]*ast.FunctionStatement{}
	for _, stmt := range program.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Name != nil {
			functions[fn.Name.Value] = fn
		}
	}
	decls := lawDeciderDeclarations(program, tc)
	for _, fn := range functions {
		if len(fn.Laws) == 0 || fn.Name == nil || fn.Body == nil || fn.Receiver != nil ||
			len(fn.TypeParams) != 0 || fn.ExternSymbol != "" || len(fn.Parameters) != 2 {
			continue
		}
		if !lawOperandDecidable(tc, fn.Parameters[0].Type) {
			continue
		}
		// A law's truth must not depend on which order an enclosing
		// `order` block gives a reduction inside the function or a
		// callee: the discovery copy and the gated build could differ
		// there. Such a law stays unproved.
		if reachableOrder(functions, fn.Name.Value) {
			continue
		}
		for _, law := range fn.Laws {
			key := typechecker.LawKey{Function: fn.Name.Value, Law: law.Name}
			verdicts[key] = decideLaw(s, fn, law, functions, decls, tc)
		}
	}
	return verdicts
}

// lawOperandDecidable reports whether typ is a fixed-width integer or
// Bool, or a declared record of those, with no refinement. These are the
// operands for which `==` is the equality the law means.
func lawOperandDecidable(tc *typechecker.TypeChecker, typ ast.Expression) bool {
	if typ == nil {
		return false
	}
	return lawDecidableType(tc.ParseTypeExpression(typ))
}

func lawDecidableType(typ typechecker.Type) bool {
	switch t := typ.(type) {
	case *typechecker.PrimitiveType:
		return t.Refinement == "" && lawDecidableTypes[t.Name]
	case *typechecker.BoolType:
		return true
	case *typechecker.RecordType:
		if len(t.Fields) == 0 {
			return false
		}
		for _, field := range t.Fields {
			if !lawDecidableType(field) {
				return false
			}
		}
		return true
	}
	return false
}

// lawDeciderDeclarations is prove's declarationsOf for the decider: the
// checked program's records, sum types, constants, and tables.
func lawDeciderDeclarations(program *ast.Program, tc *typechecker.TypeChecker) asm.Declarations {
	decls := asm.Declarations{
		Records:          map[string]*ast.RecordLiteral{},
		ADTs:             map[string]*ast.ADTType{},
		Constants:        map[string]asm.Constant{},
		Tables:           map[string]asm.ConstantTable{},
		LiteralConstants: map[string]bool{},
	}
	if program == nil {
		return decls
	}
	if tc != nil {
		decls.Constants = ProofConstantGlobals(program, tc)
		decls.CheckedTypes = tc.Env()
	}
	decls.Tables = ProofConstantTables(program)
	for _, stmt := range program.Statements {
		decl, isDecl := stmt.(*ast.VariableDeclaration)
		if !isDecl || decl.Name == nil {
			continue
		}
		if _, isConstant := decls.Constants[decl.Name.Value]; isConstant && literalInitializer(decl.Value) {
			decls.LiteralConstants[decl.Name.Value] = true
		}
	}
	declare := func(adt *ast.ADTType) {
		if len(adt.Variants) == 1 && adt.Variants[0].Literal != nil {
			if literal, isRecord := adt.Variants[0].Literal.(*ast.RecordLiteral); isRecord {
				decls.Records[adt.Name.Value] = literal
				return
			}
		}
		decls.ADTs[adt.Name.Value] = adt
	}
	for _, stmt := range program.Statements {
		adt, isADT := stmt.(*ast.ADTType)
		if !isADT || adt.Name == nil || len(adt.TypeParams) != 0 || adt.Refinement != nil {
			continue
		}
		declare(adt)
	}
	for _, specialized := range ProofSpecializations(program, tc) {
		name := specialized.Name.Value
		_, isRecord := decls.Records[name]
		_, isADT := decls.ADTs[name]
		if !isRecord && !isADT {
			declare(specialized)
		}
	}
	return decls
}

func literalInitializer(value ast.Expression) bool {
	switch v := value.(type) {
	case *ast.IntegerLiteral, *ast.Boolean:
		return true
	case *ast.PrefixExpression:
		_, isInteger := v.Right.(*ast.IntegerLiteral)
		return v.Operator == "-" && isInteger
	}
	return false
}

// lawTheorem builds the theorem one declared law states (prove/laws.go's
// lawSource) as syntax.
func lawTheorem(s *synth, fn *ast.FunctionStatement, law *ast.LawClause) []*ast.FunctionStatement {
	typ := fn.Parameters[0].Type
	id := func(name string) *ast.Identifier { return &ast.Identifier{Token: fn.Token, Value: name} }
	param := func(name string) *ast.FunctionParameter {
		return &ast.FunctionParameter{Token: fn.Token, Name: id(name), Type: typ}
	}
	call := func(args ...ast.Expression) *ast.InvocationExpression {
		return s.callOfHelper(fn.Name.Value, args...)
	}
	equals := func(left, right ast.Expression) ast.Expression {
		return &ast.InfixExpression{Token: fn.Token, Operator: "==", Left: left, Right: right}
	}
	boolType := &ast.Identifier{Token: fn.Token, Value: "Bool"}
	makeTheorem := func(suffix string, params []*ast.FunctionParameter, body ast.Expression) *ast.FunctionStatement {
		return &ast.FunctionStatement{
			Token:      fn.Token,
			Name:       id("law_" + fn.Name.Value + "_" + suffix),
			Parameters: params,
			ReturnType: boolType,
			Body:       body,
			Theorem:    true,
		}
	}
	switch law.Name {
	case "associative":
		return []*ast.FunctionStatement{makeTheorem("associative",
			[]*ast.FunctionParameter{param("a"), param("b"), param("c")},
			equals(call(call(id("a"), id("b")), id("c")), call(id("a"), call(id("b"), id("c")))))}
	case "commutative":
		return []*ast.FunctionStatement{makeTheorem("commutative",
			[]*ast.FunctionParameter{param("a"), param("b")},
			equals(call(id("a"), id("b")), call(id("b"), id("a"))))}
	case "idempotent":
		return []*ast.FunctionStatement{makeTheorem("idempotent",
			[]*ast.FunctionParameter{param("a")},
			equals(call(id("a"), id("a")), id("a")))}
	case "identity":
		if law.Argument == nil {
			return nil
		}
		return []*ast.FunctionStatement{
			makeTheorem("identity_left", []*ast.FunctionParameter{param("a")},
				equals(call(law.Argument, id("a")), id("a"))),
			makeTheorem("identity_right", []*ast.FunctionParameter{param("a")},
				equals(call(id("a"), law.Argument), id("a"))),
		}
	}
	return nil
}

// decideLaw runs the decider over one law's theorem(s). Both identity
// obligations must hold; either one refuted refutes the law.
func decideLaw(s *synth, fn *ast.FunctionStatement, law *ast.LawClause, functions map[string]*ast.FunctionStatement, decls asm.Declarations, tc *typechecker.TypeChecker) typechecker.LawVerdict {
	theorems := lawTheorem(s, fn, law)
	if len(theorems) == 0 {
		return typechecker.LawVerdict{Status: typechecker.LawUnproved, Detail: "the law has no decidable statement"}
	}
	verdict := typechecker.LawVerdict{Status: typechecker.LawProven}
	for _, theorem := range theorems {
		stated, callees, guards, reason := forLawDecider(tc, theorem, functions, decls)
		if reason != "" {
			return typechecker.LawVerdict{Status: typechecker.LawUnproved, Detail: reason}
		}
		decision := asm.DecideTheoremWith(stated, callees, guards, decls)
		switch decision.Kind {
		case asm.DecisionRefuted:
			return typechecker.LawVerdict{Status: typechecker.LawRefuted, Detail: decision.Message}
		case asm.DecisionProven:
			if decision.Message != "" {
				verdict.Detail = decision.Message
			}
		default:
			return typechecker.LawVerdict{Status: typechecker.LawUnproved, Detail: decision.Message}
		}
	}
	return verdict
}

// forLawDecider is prove.forDecider for the compiler's verification copy:
// refined parameter types are replaced by their bases, the refinement
// predicates become guards, and the theorem's body runs under the
// membership hypotheses. A refinement the bit-level decider cannot make
// total leaves the law unproved.
func forLawDecider(tc *typechecker.TypeChecker, theorem *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, decls asm.Declarations) (*ast.FunctionStatement, map[string]*ast.FunctionStatement, map[string]asm.Guard, string) {
	refinements := tc.Refinements()
	if len(refinements) == 0 {
		return theorem, functions, nil, ""
	}
	baseOf := func(typ ast.Expression) (ast.Expression, string, bool) {
		ident, isIdent := typ.(*ast.Identifier)
		if !isIdent {
			return typ, "", false
		}
		base, _, isRefinement := tc.Refinement(ident.Value)
		if !isRefinement {
			return typ, "", false
		}
		return &ast.Identifier{Token: ident.Token, Value: base}, ident.Value, true
	}
	retype := func(fn *ast.FunctionStatement) (*ast.FunctionStatement, []string) {
		var refined []string
		changed := false
		params := make([]*ast.FunctionParameter, len(fn.Parameters))
		for i, p := range fn.Parameters {
			params[i] = p
			if p == nil || p.Type == nil {
				refined = append(refined, "")
				continue
			}
			base, name, isRefined := baseOf(p.Type)
			refined = append(refined, name)
			if isRefined {
				clone := *p
				clone.Type = base
				params[i] = &clone
				changed = true
			}
		}
		out := fn
		ret := fn.ReturnType
		if fn.ReturnType != nil {
			if base, _, isRefined := baseOf(fn.ReturnType); isRefined {
				ret = base
				changed = true
			}
		}
		if changed {
			clone := *fn
			clone.Parameters = params
			clone.ReturnType = ret
			out = &clone
		}
		return out, refined
	}
	callees := make(map[string]*ast.FunctionStatement, len(functions))
	for name, fn := range functions {
		callees[name], _ = retype(fn)
	}
	guards := map[string]asm.Guard{}
	for _, name := range refinements {
		base, predicate, _ := tc.Refinement(name)
		guards[name] = asm.Guard{Base: &ast.Identifier{Value: base}, Predicate: predicate}
	}
	stated, refined := retype(theorem)
	body := stated.Body
	for i := len(refined) - 1; i >= 0; i-- {
		if refined[i] == "" {
			continue
		}
		param := theorem.Parameters[i]
		hypothesis, ok := tc.RefinementPredicateOver(refined[i], param.Name.Value)
		if !ok {
			return nil, nil, nil, fmt.Sprintf("the predicate of %s cannot be stated over %s", refined[i], param.Name.Value)
		}
		membership := *stated
		membership.Parameters = []*ast.FunctionParameter{stated.Parameters[i]}
		membership.Body = hypothesis
		if !asm.TotalPredicate(&membership, callees, guards, decls) {
			return nil, nil, nil, fmt.Sprintf("the bit-level decider cannot establish total membership for %s", refined[i])
		}
		body = underLawHypothesis(theorem.Token, hypothesis, body)
	}
	if body != stated.Body {
		if stated == theorem {
			clone := *theorem
			stated = &clone
		}
		stated.Body = body
	}
	return stated, callees, guards, ""
}

func underLawHypothesis(tok token.Token, hypothesis, body ast.Expression) ast.Expression {
	return &ast.InfixExpression{Token: tok, Operator: "||",
		Left:  &ast.PrefixExpression{Token: tok, Operator: "!", Right: hypothesis},
		Right: body}
}

// reachableOrder reports whether fn or a function it calls contains an
// `order` block, whose bounded lowering depends on the law gate.
func reachableOrder(functions map[string]*ast.FunctionStatement, root string) bool {
	seen := map[string]bool{}
	var visit func(string) bool
	visit = func(name string) bool {
		if seen[name] {
			return false
		}
		seen[name] = true
		fn := functions[name]
		if fn == nil || fn.Body == nil {
			return false
		}
		found := false
		optIRWalk(reflectValue(fn.Body), func(node any) bool {
			if found {
				return false
			}
			switch n := node.(type) {
			case *ast.BlockStatement:
				if n.Order != "" {
					found = true
					return false
				}
			case *ast.InvocationExpression:
				if callee, ok := n.Function.(*ast.Identifier); ok && visit(callee.Value) {
					found = true
					return false
				}
			}
			return true
		})
		return found
	}
	return visit(root)
}
