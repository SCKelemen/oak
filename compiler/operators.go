package compiler

import (
	"fmt"
	"reflect"
	"slices"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// rewriteOperatorCalls replaces each infix expression the type checker
// resolved through an operator binding (docs/spec/10-syntax.md section 14)
// with the invocation it denotes: `a + b` bound to add becomes add(a, b),
// carrying the operator's token so diagnostics and line directives keep
// the source position. The rewrite is the whole lowering of operator
// definitions: no later phase knows they exist.
//
// The identifier the rewrite writes is looked up where it lands, like any
// other, so it must find the function the operator is bound to: a
// function of the package. unhideOperatorFunctions has taken every binder
// of that spelling out of the way before the program was checked, and the
// rewrite records what it wrote for the check that follows it
// (moved_names.go).
func rewriteOperatorCalls(program *ast.Program, tc *typechecker.TypeChecker, moved *movedNames) {
	visitor := &syntaxVisitor{expr: func(slot reflect.Value) {
		infix, isInfix := slot.Interface().(*ast.InfixExpression)
		if !isInfix {
			return
		}
		callee, bound := tc.OperatorCallee(infix.Token)
		if !bound {
			return
		}
		written := &ast.Identifier{Token: infix.Token, Value: callee}
		moved.record(passOperators, written, nil)
		// The call carries what the checker resolved the operator to, as
		// a call the program writes carries what the checker bound it to:
		// no reader behind the rewrite has to tell this call from a
		// builtin's by its spelling, which a function bound to an operator
		// may share with one (`operator(+) fma`).
		call := &ast.InvocationExpression{
			Token:          infix.Token,
			Function:       written,
			Arguments:      []ast.Expression{infix.Left, infix.Right},
			CheckedBinding: tc.OperatorCallBinding(infix.Token),
		}
		slot.Set(reflect.ValueOf(ast.Expression(call)))
	}}
	// The checker resolves an operator by its token, which a
	// specialization shares with its template: the declaration of a
	// template inside a body was rewritten with its instances, and what
	// the rewrite wrote there was held to the record of moved names. No
	// stage reads the declaration, so it stays as the program wrote it.
	visitor.lowered = true
	visitor.walk(reflect.ValueOf(program), false)
}

// unhideOperatorFunctions renames, before the program is checked, each
// binder of a body that is spelled like a function an operator is bound
// to and has a use of that operator in its scope: a function declared in
// the body, the binder of an arm or of a quantifier, a parameter of a
// literal. An operator means the function of the package it is bound to
// (docs/spec/10-syntax.md section 14), and both the checker and the
// rewrite find that function by its name where the operator stands: with
// `operator(+) plus` and a function `plus` declared in the body, `p + q`
// was typed against the body's function and called it, and under an arm's
// binder `plus` it was refused, "plus is not a two-parameter function".
// The binder and the names that mean it take a spelling no program
// writes, so the operator finds the package's function and the body is
// otherwise what it was. A local or a parameter of that spelling is left
// for the checker, which refuses the declaration (OAK-T1003), and a
// program with no such binder is not touched.
func unhideOperatorFunctions(program *ast.Program, moved *movedNames) {
	if program == nil || !moved.repairs(passOperators) {
		return
	}
	bound := map[string][]string{}
	for _, stmt := range program.Statements {
		if fn, isFunction := stmt.(*ast.FunctionStatement); isFunction && fn.Operator != "" && fn.Name != nil && fn.Receiver == nil {
			bound[fn.Operator] = append(bound[fn.Operator], fn.Name.Value)
		}
	}
	if len(bound) == 0 {
		return
	}
	renamed := 0
	for _, stmt := range program.Statements {
		fn, isFunction := stmt.(*ast.FunctionStatement)
		if !isFunction || fn.Body == nil {
			continue
		}
		// Renaming one binder can bring another of the same spelling,
		// further out, into the operator's sight: resolve again until
		// none stands there.
		for round := 0; round < 64; round++ {
			var hiding []any
			walk := nameWalk{
				use: func(*ast.Identifier, *nameScope, bool) {},
				at: func(expr ast.Expression, scope *nameScope) {
					infix, isInfix := expr.(*ast.InfixExpression)
					if !isInfix || scope == nil {
						return
					}
					for _, name := range bound[infix.Operator] {
						if there := scope.entry(name); there != nil && there.hides && !slices.Contains(hiding, there.binder) {
							hiding = append(hiding, there.binder)
						}
					}
				},
			}
			walk.function(fn, nil)
			if len(hiding) == 0 {
				break
			}
			for _, binder := range hiding {
				renamed++
				renameBinder(fn, binder, fmt.Sprintf("__opfn%d_", renamed))
			}
		}
	}
}
