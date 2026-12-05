package compiler

import "github.com/SCKelemen/oak/ast"

// What a call is a call of, for the stages of this package that run behind
// the type checker (docs/spec/83-modules.md section 3.4): the claims
// (static_assert.go), the lengths a compiled lane cannot hold
// (array_lengths.go), the effect analysis (effects.go), the kernel
// analysis (kernels.go) and the rewrites of the optimizer
// (canonical_integer.go).
//
// A call written `name(...)` means a declaration of the program before it
// means a compiler builtin. The type checker has the scope, decides which
// a call is, and writes it on the call (ast.CallBinding). A function or a
// value under a builtin's name has the internal spelling by the time any
// of these stages reads the tree, and a type keeps the name: under `len:
// type = u16 where value > 5`, `len(x)` is the checked construction of a
// refinement (docs/spec/20-types.md section 12).
//
// The passes that run before the checker read the syntax, which is all
// there is then: the elaborator, the lowerings of the derived forms, the
// source inliner. They are not held to this file; what each expansion of
// the inliner takes for a call of a function is held to the binding of
// the source check (inline_validation.go).

// checkedBuiltin returns the name of the compiler builtin a call is a call
// of, as the type checker bound it: the callee is a name and the checker
// typed the call by a builtin's own rule (ast.CallIntrinsic). A call that
// carries nothing of the checker's is answered with its name, which is
// all there is of it: one of a tree no checker has typed yet, and one in
// the arm of a match that an instance of a generic function excludes
// (docs/spec/35-pattern-analysis.md section 7.1).
func checkedBuiltin(call *ast.InvocationExpression) (*ast.Identifier, bool) {
	if call == nil {
		return nil, false
	}
	callee, named := call.Function.(*ast.Identifier)
	if !named {
		return nil, false
	}
	switch call.CheckedBinding {
	case ast.CallIntrinsic:
		return callee, true
	case ast.CallUnresolved:
		return callee, call.ResolvedMethod == ""
	}
	return nil, false
}

// checkedBuiltinCall reports whether call is a call of one of the builtins
// named.
func checkedBuiltinCall(call *ast.InvocationExpression, names ...string) bool {
	callee, builtin := checkedBuiltin(call)
	if !builtin {
		return false
	}
	for _, name := range names {
		if callee.Value == name {
			return true
		}
	}
	return false
}
