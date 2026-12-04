package codegen

import (
	"strings"

	"github.com/SCKelemen/oak/ast"
)

// What a call is a call of (docs/spec/83-modules.md section 3.4,
// docs/spec/90-backend.md section 5b).
//
// A call written `name(...)` means a declaration of the program before it
// means a compiler builtin, and only a scope tells the two apart: under a
// local `len` that holds a function, `len(a)` calls the local, and under a
// local `uint` that holds one, `uint(5)` is still the conversion, because
// the name of a primitive type is a type in every scope. The type checker
// has the scope. It decides, and writes what it decided on the call
// (ast.CallBinding): a builtin, a function of the package, a value in
// scope, the function's own call, the construction of a refinement, a
// member of a compiler-known library.
//
// The emitter reads that and nothing else. It used to compare the spelling
// of the callee with the builtins' names, one family after another, and
// where no family took the name it wrote the name itself, which C looks up
// in the scope the emitter happened to have written. So the call the
// checker had typed as the conversion `uint(5)` was emitted as a call of
// whatever the C scope held under `uint`: the local that holds a function,
// in a program every lane but the built one read as the conversion, and
// nothing at all without the local, where the C compiler stopped. The
// passes around the emission asked their own tables the same way. Under a
// parameter named `len` that holds a scalar, the builtin's `len(v)` beside
// another call was held in a temporary, as the call of a function is. And
// a refinement named like a checked operation, `u32_checked_add: type =
// u32 where value > 5`, made the emitter ask for that operation's helper:
// in a program that declares no `Result` and no `Overflow` it wrote the
// name it writes for what it cannot emit, and the C compiler stopped on a
// program `oak vet` accepts.
//
// This file is the one place the emitter reads the callee of a call as a
// name. Every other place asks one of the two questions here, and
// callee_sites_test.go holds the emitter's sources to that.

// builtinCallee returns the name of the compiler builtin that call is a
// call of, as the type checker bound it: the callee is a name and the
// checker typed the call by a builtin's own rule (ast.CallIntrinsic), or a
// pass behind the checker wrote the call as a builtin's and marked it
// (lowering.go: core_index, core_slice). A call that is spelled like a
// builtin and bound to something else is no builtin's, and a call no
// checker typed is none either. The name comes as the callee's node, for
// the places that read its position.
func builtinCallee(call *ast.InvocationExpression) (*ast.Identifier, bool) {
	if call == nil || call.CheckedBinding != ast.CallIntrinsic {
		return nil, false
	}
	callee, named := call.Function.(*ast.Identifier)
	return callee, named
}

// builtinCall reports whether call is a call of one of the builtins named.
func builtinCall(call *ast.InvocationExpression, names ...string) bool {
	callee, builtin := builtinCallee(call)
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

// declaredCallee returns the name by which call calls a declaration of the
// program: a function of the package or of a body, an extern binding, a
// binding that holds a function. It is false for a builtin's call, for the
// construction of a refinement, and for a callee that is no name. Which
// declaration the name stands for is the scope's to say, as it is for any
// name the emitter writes; that it is a declaration and no builtin is the
// checker's, and is read here.
func declaredCallee(call *ast.InvocationExpression) (*ast.Identifier, bool) {
	if call == nil {
		return nil, false
	}
	switch call.CheckedBinding {
	case ast.CallIntrinsic, ast.CallRefinement, ast.CallLibrary:
		return nil, false
	}
	callee, named := call.Function.(*ast.Identifier)
	return callee, named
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

// coercionBuiltin reports the two identities a sealed import writes
// (docs/spec/83-modules.md section 6.3): a name of the compiler's own.
func coercionBuiltin(name string) bool {
	return strings.HasPrefix(name, "__abstract_") || strings.HasPrefix(name, "__concrete_")
}
