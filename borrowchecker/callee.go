package borrowchecker

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// What a call is a call of (docs/spec/83-modules.md section 3.4,
// docs/spec/50-borrowing.md).
//
// The borrow builtins are named in call position: `view(&a)`, `span(&a)`,
// `subslice(v, i, n)`, `view_as[u8](v)`, `str_bytes(s)`, `len(v)`. A
// declaration of the program takes such a name before the builtin does. A
// function or a value under it has the internal spelling by the time any
// stage reads the tree, and a type keeps the name: `view: type = u16 where
// value > 5` is accepted, and `view(x)` is then the checked construction
// of the refinement (docs/spec/20-types.md section 12). The type checker
// decides which a call is, and writes it on the call (ast.CallBinding).
//
// The borrow checker read the callee's spelling. It took the construction
// of such a refinement for the builtin and refused it by the builtin's
// rule, "view() argument x must be &owner of an owned array", in a program
// that every lane builds under any other name. For the forms of the `c`
// library that stand in argument position it asked its own environment
// whether `c` is bound, which holds the parameters and the bindings of the
// package and no local.
//
// This file is the one place the borrow checker reads the callee of a
// call as a name. callee_sites_test.go holds its sources to that.

// builtinCallee returns the name of the compiler builtin a call is a call
// of, as the type checker bound it: the callee is a name and the checker
// typed the call by a builtin's own rule (ast.CallIntrinsic).
//
// A call that carries nothing of the checker's is answered with its name,
// which is all there is of it: one in the arm of a match that an instance
// of a generic function excludes, which no checker types
// (docs/spec/35-pattern-analysis.md section 7.1), and one of a tree that
// was built without a checker. A call the rewrite of an operator wrote
// carries the binding of the function the operator is bound to
// (compiler/operators.go), and is no builtin's whatever that function is
// named: `operator(+) fma` keeps the name of a float intrinsic.
func builtinCallee(call *ast.InvocationExpression) (string, bool) {
	if call == nil {
		return "", false
	}
	callee, named := call.Function.(*ast.Identifier)
	if !named {
		return "", false
	}
	switch call.CheckedBinding {
	case ast.CallIntrinsic:
		return callee.Value, true
	case ast.CallUnresolved:
		return callee.Value, call.ResolvedMethod == ""
	}
	return "", false
}

// builtinCall reports whether call is a call of one of the builtins named.
func builtinCall(call *ast.InvocationExpression, names ...string) bool {
	callee, builtin := builtinCallee(call)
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

// cLibraryMember returns the member of the `c` library a call names where
// the checker marked the call as the library's (ast.CallLibrary;
// docs/spec/92-ffi.md section 2): under a binding named `c`, a local among
// them, `c.span_of(v)` is a method of the binding's type or a function
// `span_of` with the binding as its first argument. A call that carries
// nothing of the checker's is read by its spelling, and is the library's
// unless the environment binds `c`, as every such call was.
func cLibraryMember(call *ast.InvocationExpression, env *typechecker.TypeEnvironment) (string, bool) {
	if member, marked := call.LibraryMember("c"); marked {
		return member, true
	}
	if call == nil || call.CheckedBinding != ast.CallUnresolved || call.ResolvedMethod != "" {
		return "", false
	}
	access, dotted := call.Function.(*ast.IndexExpression)
	if !dotted {
		return "", false
	}
	library, isLibrary := access.Left.(*ast.Identifier)
	member, isMember := access.Index.(*ast.Identifier)
	if !isLibrary || !isMember || library.Value != "c" {
		return "", false
	}
	if env != nil {
		if _, bound := env.Get("c"); bound {
			return "", false
		}
	}
	return member.Value, true
}

// namedCallee reports whether the callee of call is a name, of a builtin
// or of a declaration: nothing of such a callee is evaluated.
func namedCallee(call *ast.InvocationExpression) bool {
	if call == nil {
		return false
	}
	_, named := call.Function.(*ast.Identifier)
	return named
}
