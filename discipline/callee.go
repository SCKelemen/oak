package discipline

import "github.com/SCKelemen/oak/ast"

// The tail lowering turns a function's own call into the next turn of a
// loop, and a call of a member of its trampoline group into a state switch
// (docs/spec/85-discipline.md §2). Which call that is, is what the checker
// resolved the callee to, not the name alone: a pattern's binder and the
// parameter of a function literal may carry the name of the function around
// them, and a call through either reaches no declaration.

// declaredCallee names the package function a call reaches, or "" when it
// reaches none, by what the checker resolved (ast.CallBinding):
//
//   - a dotted call the checker bound to a method is that method's, which is
//     no package function;
//   - an identifier the checker bound as an intrinsic, or as the checked
//     construction of a refinement, names no declaration;
//   - an identifier the checker bound as a value in scope is a parameter, a
//     local or a binder that holds a function, whatever it is called;
//   - an identifier the checker bound to a package-level declaration, or to
//     the signature it binds for recursion in that function's own body
//     (ast.CallSelf), is the package function of that name. A tree the
//     checker has not seen carries no binding and is read this way.
func declaredCallee(inv *ast.InvocationExpression) string {
	if inv == nil || inv.ResolvedMethod != "" {
		return ""
	}
	ident, named := inv.Function.(*ast.Identifier)
	if !named {
		return ""
	}
	switch inv.CheckedBinding {
	case ast.CallIntrinsic, ast.CallRefinement, ast.CallValue:
		return ""
	}
	return ident.Value
}

// Callee is the package function a call reaches, "" when it reaches none: a
// call through a value, an intrinsic, or a method call. The backend asks it
// which trampoline member a tail call switches to.
func Callee(inv *ast.InvocationExpression) string {
	return declaredCallee(inv)
}

// SelfCall reports whether a call is a call of the package function fn. The
// backend asks it which calls of a loop-lowered function are the loop's next
// turn. A method never calls itself this way.
func SelfCall(fn *ast.FunctionStatement, inv *ast.InvocationExpression) bool {
	return fn != nil && fn.Receiver == nil && fn.Name != nil && declaredCallee(inv) == fn.Name.Value
}
