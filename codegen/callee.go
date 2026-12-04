package codegen

import (
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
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
// builtin and bound to something else is no builtin's. The name comes as
// the callee's node, for the places that read its position.
//
// One call has no binding to read: a call the checker did not type. The
// checker types no arm of a match that its narrowing rules out or that
// earlier arms cover (OAK-T0203, OAK-T0202); the arm is still part of
// the program the emitter is handed, and is written, as code that never
// runs. A call in it is read by its spelling (untypedBuiltin), which is
// all there is of it, and is written as it was before the emitter read
// bindings: as the builtin's where a case of the emitter takes it, and
// as a call of the name where none does (writtenCallee). Read as a
// declaration's, `u32(0)` in such an arm was written as a call of the
// name, and the C compiler stopped on a program that built before.
//
// That second answer is for the arms the checker does not check, and for
// nothing else. It goes when the checker types every arm (library request
// D60): a call the checker typed always has a binding then, and no
// spelling is left for the emitter to read.
func builtinCallee(call *ast.InvocationExpression) (*ast.Identifier, bool) {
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
		// For an arm the checker does not check, and to go with D60.
		if untypedBuiltin(callee.Value) {
			return callee, true
		}
	}
	return nil, false
}

// untypedBuiltin reports a name the checker gives a meaning in a call
// without a declaration of the program: the spelling of a builtin. It is
// asked of a call that carries no binding, and of no other. A function of
// the program under such a spelling has the internal name
// (docs/spec/83-modules.md section 3.4), so a call a pass wrote behind
// the checker for one, the operator rewrite's, is spelled otherwise.
func untypedBuiltin(name string) bool {
	return typechecker.CallBuiltinName(name) || typechecker.ConstructorTypeName(name) ||
		typechecker.LayoutQueryName(name) || typechecker.FloatIntrinsicName(name) || coercionBuiltin(name)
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
	if _, builtin := builtinCallee(call); builtin {
		return nil, false
	}
	callee, named := call.Function.(*ast.Identifier)
	return callee, named
}

// untypedCall reports a call that carries no binding: one in an arm the
// checker does not check (builtinCallee).
func untypedCall(call *ast.InvocationExpression) bool {
	return call != nil && call.CheckedBinding == ast.CallUnresolved
}

// writtenCallee returns the name the emitter writes as the callee of a
// call that no case of a builtin took: the name of a declaration
// (declaredCallee), and the name of a call the checker did not type,
// whatever it is spelled like.
//
// Nothing checked the second. An arm the checker does not check holds
// what the parser accepts: a builtin's name with any number of arguments,
// a float intrinsic whose operand has no recorded type, the name of a
// primitive type under which a local holds a function. No case of the
// emitter takes such a call, and the emitter has always written it as a
// call of the name, which C looks up; beside a declaration of the name
// the program built. Written as the name for what the emitter cannot
// emit, `uint(5)` in such an arm beside a local `uint` that holds a
// function stopped the C compiler on a program that built before. It
// goes with the second answer of builtinCallee (library request D60).
func writtenCallee(call *ast.InvocationExpression) (*ast.Identifier, bool) {
	if callee, declared := declaredCallee(call); declared {
		return callee, true
	}
	if !untypedCall(call) {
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
