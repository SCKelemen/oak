package hostform

import "github.com/SCKelemen/oak/ast"

// What a call is a call of (docs/spec/83-modules.md section 3.4,
// docs/spec/56-kernels.md section 2a).
//
// The host form knows three builtins of a kernel body by their names:
// `lane(G)`, `barrier()` and `simd_shuffle_xor(x, off)`. A call is one of
// them where the type checker bound it so (ast.CallIntrinsic). A function
// or a value of the program under such a name has the internal spelling
// by the time a kernel is rewritten, and the kernel analysis refuses the
// construction of a refinement in a kernel under any name
// (compiler/kernels.go, OAK-K0101), so the spelling and the binding agree
// on every kernel that reaches the rewrite. The rewrite asks the binding
// all the same: it is the one answer every stage gives, and it does not
// rest on what two other stages do before this one.
//
// kernelCall is the one place the host form reads the callee of a call as
// a name. callee_sites_test.go holds the package's source to that.

// kernelCall reports whether call is a call of one of the kernel builtins
// named, as the type checker bound it. A call that carries nothing of the
// checker's, one of a kernel no checker typed, is read by its spelling.
func kernelCall(call *ast.InvocationExpression, names ...string) bool {
	if call == nil {
		return false
	}
	callee, named := call.Function.(*ast.Identifier)
	if !named {
		return false
	}
	if call.CheckedBinding != ast.CallIntrinsic && !(call.CheckedBinding == ast.CallUnresolved && call.ResolvedMethod == "") {
		return false
	}
	for _, name := range names {
		if callee.Value == name {
			return true
		}
	}
	return false
}
