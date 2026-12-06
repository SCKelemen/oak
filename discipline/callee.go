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

// The analyses also know some builtins by their names: the conversions
// that write a constant bound or step (integerConstant), the borrow
// builtins that say whether a tail call's argument borrows the frame
// (tailCallBorrowsFrame), the builtins that run no code of the program
// (builtinCallees), the libraries whose members are no calls of a value.
// A call is one of those where the type checker bound it so. A function
// or a value of the program under a builtin's name has the internal
// spelling (docs/spec/83-modules.md section 3.4), and a type keeps the
// name: under `u32: type = u16 where value > 5`, `u32(7)` is the checked
// construction of the refinement (docs/spec/20-types.md section 12), and
// the loop analysis read it as the builtin's conversion of a literal.
//
// The spelling is read for a call that carries nothing of the checker's:
// one of a program no checker typed (AnalyzeProgram, and InlineHelperShape
// where the source inliner asks it before any checker runs), and one in the
// arm of a match that an instance of a generic function excludes, which
// no checker types (docs/spec/35-pattern-analysis.md section 7.1).
//
// The functions of this file are the one place the analyses read the
// callee of a call as a name. callee_sites_test.go holds the package's
// sources to that.

// untyped reports a call that carries nothing the checker wrote.
func untyped(inv *ast.InvocationExpression) bool {
	return inv.CheckedBinding == ast.CallUnresolved && inv.ResolvedMethod == ""
}

// builtinCallee returns the name of the compiler builtin a call is a call
// of, as the type checker bound it (ast.CallIntrinsic), and for a call
// that carries no binding the name it is spelled with.
func builtinCallee(inv *ast.InvocationExpression) (string, bool) {
	if inv == nil {
		return "", false
	}
	ident, named := inv.Function.(*ast.Identifier)
	if !named {
		return "", false
	}
	if inv.CheckedBinding == ast.CallIntrinsic || untyped(inv) {
		return ident.Value, true
	}
	return "", false
}

// builtinCall reports whether inv is a call of one of the builtins named.
func builtinCall(inv *ast.InvocationExpression, names ...string) bool {
	callee, builtin := builtinCallee(inv)
	if !builtin {
		return false
	}
	for _, name := range names {
		if callee == name {
			return true
		}
	}
	return false
}

// untypedBuiltin reports a call that carries no binding and is spelled
// like a builtin that runs no code of the program (builtinCallees): in a
// tree no checker typed, such a name is the builtin's even where the tree
// holds a function under it.
func untypedBuiltin(inv *ast.InvocationExpression) bool {
	ident, named := inv.Function.(*ast.Identifier)
	return named && untyped(inv) && builtinCallees[ident.Value]
}

// valueCallee reports a call by name that goes through a value: a
// parameter, a local or a binder that holds a function, as the checker
// resolved it (ast.CallValue). A binding that holds no function is never
// called, so a builtin's call beside a scalar local of its name is the
// builtin's (docs/spec/83-modules.md section 3.4), and a helper that
// makes one is still a leaf.
//
// local says whether the body binds a name, and is asked only of a call
// that carries no binding. There a call by a name the body binds is taken
// for a call of the value, whatever the binding holds: the source inliner
// asks before any checker has run (InlineHelperShape), and it copies a
// helper's body with the helper's own names respelled, the name of such a
// callee among them. A function that calls a name it binds is no helper
// of its, and the built program has the call it had.
func valueCallee(inv *ast.InvocationExpression, local func(string) bool) bool {
	ident, named := inv.Function.(*ast.Identifier)
	if !named {
		return false
	}
	if inv.CheckedBinding == ast.CallValue {
		return true
	}
	return untyped(inv) && local != nil && local(ident.Value)
}

// libraryCallee returns the compiler-known library a dotted call is a call
// of, `c`, `simd` or `arm64`, where the checker marked the call as the
// library's (ast.CallLibrary; docs/spec/92-ffi.md section 2). A call that
// carries no binding is read by its spelling, and is the library's unless
// bound says the body binds the library's name.
func libraryCallee(inv *ast.InvocationExpression, bound func(string) bool) (string, bool) {
	if inv == nil {
		return "", false
	}
	access, dotted := inv.Function.(*ast.IndexExpression)
	if !dotted || !access.Dot {
		return "", false
	}
	base, named := access.Left.(*ast.Identifier)
	if !named || (base.Value != "c" && base.Value != "simd" && base.Value != "arm64") {
		return "", false
	}
	if inv.CheckedBinding == ast.CallLibrary {
		return base.Value, true
	}
	if !untyped(inv) || (bound != nil && bound(base.Value)) {
		return "", false
	}
	return base.Value, true
}

// libraryMember returns the member of the library a dotted call names,
// where the call is the library's (libraryCallee).
func libraryMember(inv *ast.InvocationExpression, library string) (string, bool) {
	if called, isLibrary := libraryCallee(inv, nil); !isLibrary || called != library {
		return "", false
	}
	member, named := inv.Function.(*ast.IndexExpression).Index.(*ast.Identifier)
	if !named {
		return "", false
	}
	return member.Value, true
}
