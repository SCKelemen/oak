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
// checker checks the body of every arm of a match but one. In an
// instance of a generic function, the arm for a variant that the
// instance's indices exclude is the arm of another instance: it is
// checked in the instance that has the variant, and in this one nothing
// in it has a type or a binding
// (docs/spec/35-pattern-analysis.md section 7.1). The arm is still part
// of the program the emitter is handed, and is written, as code that
// never runs. A call in it is read by its spelling (untypedBuiltin),
// which is all there is of it, and is written as it was before the
// emitter read bindings: as the builtin's where a case of the emitter
// takes it, and as a call of the name where none does (declaredCallee).
// Read as a declaration's alone, `u32(0)` in such an arm was written as
// a call of the name, and the C compiler stopped on a program that built
// before.
//
// That second answer is for the arm the checker does not check, and for
// nothing else. What a lane writes for that arm is not settled (section
// 7.1). The answer goes when no lane is handed the arm, or when it is
// checked: a call the checker was handed always has a binding then, and
// no spelling is left for the emitter to read. It was there for more
// arms: the checker left the body of every arm that a match rules out
// unread, the arms earlier arms cover and the arms the narrowing rules
// out, until it checked them (library request D60).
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
		// For the arm the checker does not check, and to go with it.
		if untypedBuiltin(callee.Value) {
			return callee, true
		}
	}
	return nil, false
}

// untypedBuiltin reports a name the checker gives a meaning in a call
// without a declaration of the program: the spelling of a builtin. It is
// asked of a call that carries no binding, and of no other: a call in
// the one arm the checker does not check. A function of the program may
// have such a spelling too, as its own name where the checker lets a
// declaration take it (`operator(+) fma: (a: Vec, b: Vec): Vec`,
// docs/spec/10-syntax.md section 14), and a call of it is told from the
// builtin's by its binding, never here.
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
//
// A call a pass wrote behind the checker is bound like any other: the
// rewrite of an operator the program binds to a function writes a call
// of that function with what the checker resolved the operator to
// (compiler/operators.go), a function of the package or the function's
// own call.
//
// A call without a binding is answered with its name as well, and there
// is one: a call the checker did not type (builtinCallee). It has nothing to
// read but its name, and is answered with it here whatever it is spelled
// like: each place then asks of the name what it asked before the
// emitter read bindings. Nothing checked such a call. The arm the
// checker does not check holds what the parser accepts: a builtin's name
// with any number of arguments, a float intrinsic whose operand has no
// recorded type, the name of a primitive type under which a parameter
// holds a function, the name of a float intrinsic that a function of the
// package takes. Where no case of the emitter takes the call it has
// always been written as a call of the name, which C looks up, and an
// inferred local it initializes has had the type of the function of
// that name; beside a declaration of the name the program built.
// Answered as a builtin's alone, `uint(5)` in such an arm beside a
// parameter `uint` that holds a function was written as the name for
// what the emitter cannot emit, and the C compiler stopped on a program
// that built before. This answer goes with the second answer of
// builtinCallee.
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

// untypedCall reports a call that carries no binding: one in the arm the
// checker does not check (builtinCallee).
func untypedCall(call *ast.InvocationExpression) bool {
	return call != nil && call.CheckedBinding == ast.CallUnresolved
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
