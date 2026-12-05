package evaluator

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

// What a call is a call of (docs/spec/83-modules.md section 3.4,
// docs/spec/92-ffi.md section 2).
//
// A call written `arm64.rev32(y)` is the library's where no binding named
// `arm64` is in scope, and a method or a function of the program where one
// is. Only a scope tells the two apart, and the scope that counts is the
// one the call is written in: a declaration of a body is in scope from its
// statement to the end of its block and not before
// (docs/spec/10-syntax.md section 3). The type checker has that scope. It
// decides, and writes what it decided on the call (ast.CallBinding,
// InvocationExpression.ResolvedMethod).
//
// The interpreter asked the scope the call runs in. That scope holds what
// the body around a function declared after it, too: under
//
//	f: (x: u32): u32 {
//	  g: (y: u32): u32 = arm64.rev32(y)
//	  arm64: Kind = .Near
//	  g(x)
//	}
//
// the call in `g` is the library's, every build runs the instruction, and
// the interpreter found the local in the frame `g` closes over and called
// the method `rev32` of its type. `oak prove` decided a theorem about `f`
// that the built program contradicts, and a session printed the method's
// value. The other way round, a call the checker bound to a method of a
// binding of the package ran as the library's while the binding's
// initializer had not run yet.
//
// This file is the one place the interpreter decides what a call is from
// the callee's name. Every reading asks the binding first. The spelling,
// with the scope the call runs in, is read only for a call that carries
// no binding: one of a program no checker typed, which is what a test of
// the interpreter alone evaluates, and one in the arm of a match that an
// instance of a generic function excludes, which no checker types and
// nothing runs (docs/spec/35-pattern-analysis.md section 7.1).
// callee_sites_test.go holds the interpreter's sources to that.

// untyped reports a call that carries nothing the checker wrote: no
// binding and no resolved method.
func untyped(call *ast.InvocationExpression) bool {
	return call.CheckedBinding == ast.CallUnresolved && call.ResolvedMethod == ""
}

// builtinCallee returns the name of the compiler builtin that call is a
// call of: the callee is a name and the checker typed the call by a
// builtin's own rule (ast.CallIntrinsic). A call that carries no binding
// is answered with its name, which is all there is of it; each builtin's
// evaluation then asks of the name what it always asked.
//
// A call the checker bound to a declaration of the program is no
// builtin's, whatever it is spelled like: a function or a value under a
// builtin's name has the internal spelling
// (docs/spec/83-modules.md section 3.4), and the construction of a
// refinement is evaluated before this is asked (ast.CallRefinement).
func builtinCallee(call *ast.InvocationExpression) (*ast.Identifier, bool) {
	callee, named := call.Function.(*ast.Identifier)
	if !named {
		return nil, false
	}
	if call.CheckedBinding == ast.CallIntrinsic || untyped(call) {
		return callee, true
	}
	return nil, false
}

// libraryCallee returns the library and the member a call names where the
// call is a call of a member of a compiler-known library, `arm64.rev32(y)`,
// `simd.add_u32x4(a, b)`, `c.Int(n)`: the checker marked it as the
// library's (ast.CallLibrary). A call that carries no binding is read by
// its spelling, and is the library's unless the scope it runs in binds the
// library's name: a local binding takes the name in an expression
// (docs/spec/92-ffi.md section 2).
func libraryCallee(call *ast.InvocationExpression, env *object.Environment) (library, member string, ok bool) {
	access, isAccess := call.Function.(*ast.IndexExpression)
	if !isAccess {
		return "", "", false
	}
	base, isBase := access.Left.(*ast.Identifier)
	name, isName := access.Index.(*ast.Identifier)
	if !isBase || !isName || !typechecker.CompilerKnownLibrary(base.Value) {
		return "", "", false
	}
	return base.Value, name.Value, libraryForm(call, base.Value, env)
}

// foreignBorrowCallee returns the member of `c` a call borrows runtime-owned
// memory through, `c.borrow[T](p, n)`, `c.borrow_mut[T](p, n)`,
// `c.own[T](p, n)` or `c.borrow_string(p)` (docs/spec/92-ffi.md section
// 2.7), where the call is the library's. Under a binding named `c` the
// same text is a call through an element of the binding's field.
func foreignBorrowCallee(call *ast.InvocationExpression, env *object.Environment) (member string, ok bool) {
	member, _, isForeign := typechecker.ForeignBorrowCall(call)
	return member, isForeign && libraryForm(call, "c", env)
}

// messageSendCallee reports a message send, `c.msg_send[(c.Int) -> c.Ptr](o,
// s, i)` (docs/spec/92-ffi.md section 2.12), where the call is the
// library's.
func messageSendCallee(call *ast.InvocationExpression, env *object.Environment) bool {
	_, isSend := typechecker.MessageSendCallee(call.Function)
	return isSend && libraryForm(call, "c", env)
}

// libraryForm reports whether a call that is written as a form of the
// library is the library's: by the checker's mark, and for a call that
// carries no binding by the scope the call runs in.
func libraryForm(call *ast.InvocationExpression, library string, env *object.Environment) bool {
	if call.CheckedBinding == ast.CallLibrary {
		return true
	}
	if !untyped(call) {
		return false
	}
	_, bound := env.Get(library)
	return !bound
}

// unevaluatedBuiltin reports a name the checker types a call of by a
// builtin's own rule, asked of a call the checker bound to the builtin
// (ast.CallIntrinsic) once no evaluation above took it and the table of
// builtins has none. The interpreter has no evaluation of such a call:
// `string(s)`, the constructor the checker types for an argument that is
// a string already and no lane runs
// (docs/spec/90-backend.md section 5b), a kernel's builtin outside its
// host form, a test's launch.
//
// The callee was then evaluated as a name of the scope the call runs in.
// Where nothing has the name that stopped the evaluation, as it does now.
// Under a value that is named `string` and holds a function it called the
// value, a call the checker did not make: `oak prove` decided a theorem
// by a function that no lane calls there
// (docs/spec/83-modules.md section 3.4).
func unevaluatedBuiltin(name string) bool {
	return typechecker.CallBuiltinName(name) || typechecker.ConstructorTypeName(name)
}
