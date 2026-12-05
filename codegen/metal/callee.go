package metal

import (
	"github.com/SCKelemen/oak/ast"
)

// What a call in a kernel is a call of (docs/spec/56-kernels.md section 2).
//
// A call written `name(...)` means a declaration of the program before it
// means a builtin of the language, and only a scope tells the two apart
// (docs/spec/83-modules.md section 3.4). The type checker has the scope.
// It decides, and writes what it decided on the call (ast.CallBinding): a
// builtin, a function of the package, a value in scope that holds a
// function, the construction of a refinement, a member of a compiler-known
// library. The C backend reads that in codegen/callee.go, and the Metal
// emitter reads it here.
//
// This file is the one place in the package where the callee of a call is
// read as a name. Every other place asks one of the questions below, and
// callee_sites_test.go holds the package's sources to that: no other file
// reads the field as a name, and the tables of the builtins the emitter
// writes by name (the float intrinsics, the conversions) are looked up in
// one function, (*emitter).builtin, which is handed a name by
// builtinCallee and by nothing else.
//
// Until 2026-12-04 the emitter compared the callee's spelling with the
// builtins' names, family after family, and looked the name up among the
// program's functions where no family took it
// (docs/notes/library-language-requests-2026-11.md, D68). The float
// intrinsics are no reserved words: each steps aside for a binding of the
// program under its name, and the checker types the call as a call of
// that binding (typechecker/floats.go, checkFloatIntrinsic). So with
// `min: (a: f32, b: f32): f32 = a + b + 100.0` in the program, a kernel's
// `min(x[gid], 3.0)` was `oak_fmin(...)` on the device, 2.25 for an
// element of 2.25, where the host, which calls the function, has 105.25.
// The same for each of the seventeen intrinsics the emitter writes, and
// for a helper's function parameter under such a name, which was the
// intrinsic and not the function bound to it. A kernel under such a name
// could not be fused into another: its call was read as the intrinsic
// over buffers and refused. An operator bound to a function under such a
// name was the intrinsic over two records, which the device rejects. And
// a function named `total_order` was refused as the intrinsic is.

// builtinCallee returns the name of the builtin of the language that call
// is a call of, as the type checker bound it (ast.CallIntrinsic). A call
// that is spelled like a builtin and bound to something else is no
// builtin's.
func builtinCallee(call *ast.InvocationExpression) (string, bool) {
	if call == nil || call.CheckedBinding != ast.CallIntrinsic {
		return "", false
	}
	callee, named := call.Function.(*ast.Identifier)
	if !named {
		return "", false
	}
	return callee.Value, true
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

// declaredCallee returns the name by which call calls a declaration of the
// program: a function of the package, the function the call stands in, a
// value in scope that holds a function, or the function a pass behind the
// checker wrote the call for. It is false for a builtin's call, for the
// construction of a refinement, for a member of a compiler-known library,
// and for a callee that is no name. Which function of the program the
// name stands for where the call is emitted is (*emitter).calledFunction's
// to say; the walks that only ask what a body reaches read the name here.
// A call without a binding has its name read here too, which errs on the
// side of reaching more, and is refused where it would be emitted.
func declaredCallee(call *ast.InvocationExpression) (string, bool) {
	if call == nil {
		return "", false
	}
	switch call.CheckedBinding {
	case ast.CallIntrinsic, ast.CallRefinement, ast.CallLibrary:
		return "", false
	}
	callee, named := call.Function.(*ast.Identifier)
	if !named {
		return "", false
	}
	return callee.Value, true
}

// namedCallee reports whether the callee of call is a name, of a builtin
// or of a declaration.
func namedCallee(call *ast.InvocationExpression) bool {
	if call == nil {
		return false
	}
	_, named := call.Function.(*ast.Identifier)
	return named
}

// calledFunction returns the name of the function of the program that a
// call calls where it is emitted, for a call that is no builtin's
// (builtinCallee). It reads the checker's binding:
//
//   - a declaration of the package (ast.CallPackageBinding), or the
//     function's own (ast.CallSelf): the name;
//   - a value in scope that holds a function (ast.CallValue): the subset
//     has one, a function parameter of a helper, and the helper is emitted
//     once for each named function bound to it, so the call is a call of
//     the function bound at this instance. Any other value is refused;
//   - no binding (ast.CallUnresolved): refused by name. Every call a
//     kernel can reach is bound by the checker, the call that the rewrite
//     of a bound operator writes among them (compiler/operators.go;
//     `a + b` over a record in a helper is the call of the function the
//     checker resolved the operator to). A call without a binding is one
//     that a pass wrote behind the checker without saying what it calls.
//     Until the operator's call was bound it was read as the call of the
//     function of the program under its name, which nothing says it is;
//   - the construction of a refinement and a member of a compiler-known
//     library are outside the kernel subset.
func (em *emitter) calledFunction(call *ast.InvocationExpression) (string, error) {
	callee, named := call.Function.(*ast.Identifier)
	if !named {
		return "", em.fail("call through %s is outside the kernel subset", call.Function.String())
	}
	name := callee.Value
	switch call.CheckedBinding {
	case ast.CallPackageBinding, ast.CallSelf:
		return name, nil
	case ast.CallValue:
		if bound, isParameter := em.fnSubst[name]; isParameter {
			return bound, nil
		}
		return "", em.fail("call through the function value %s is outside the kernel subset (a function parameter of a helper is bound to a function the call of the helper names)", name)
	case ast.CallUnresolved:
		return "", em.fail("call to %s is outside the kernel subset (the checker bound the call to nothing)", name)
	case ast.CallRefinement:
		// A program may declare a refinement under the name of a builtin
		// type, `u8: type = u16 where value > 5`, and `u8(x)` is then the
		// checked construction of that refinement and no conversion
		// (docs/spec/20-types.md section 12). Read by its name, it was
		// emitted as the conversion to eight bits, without the predicate,
		// and the device stored 44 where the host realization of the same
		// kernel stored 300.
		return "", em.fail("the construction %s(...) of a refinement is outside the kernel subset", name)
	case ast.CallLibrary:
		return "", em.fail("call to %s is outside the kernel subset (a member of a compiler-known library)", name)
	}
	return "", em.fail("call to %s is outside the kernel subset (not a function of the program)", name)
}
