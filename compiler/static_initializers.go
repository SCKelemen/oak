package compiler

// A top-level binding whose initializer is no compile-time constant
// (docs/spec/60-effects-allocation.md section 10a,
// docs/spec/90-backend.md section 5b).
//
// A top-level binding is static storage, and the compiled lanes run no
// initializer before `main`: the generated C never runs a hidden global
// constructor. So an initializer that is no constant, a call, a read of a
// binding declared further down, a variant of a sum type, has nothing a
// compiled lane can emit. The type checker judges the initializer and
// records the binding as an assumption, a warning: a session and `oak
// prove` interpret it, running the initializer when they load the program.
// The code generator refused it when it came to the declaration. `oak vet`
// printed the warning and accepted the program, and `oak build`, `oak
// build --native` and `oak run` refused it, the build naming a member of a
// package by its internal name at a line of no file.
//
// staticInitializerRefusals reports the bindings for a compilation that
// lowers for the code generator (Compilation.Lower) and for one that asks
// to be held to it (WithCodegenChecks, which `oak vet` does), once the
// other gates have passed, which is when the code generator refused them:
// a program with a type error, a borrow error or a failed effect clause
// is told that first, as it was. The judgment is the checker's, the one
// the code generator shares (typechecker.IsConstantInitializerIn), and
// the refusal is the checker's diagnostic: at the binding, in its file,
// with the binding named as the program wrote it. An operator the program
// binds to a function is a call (docs/spec/10-syntax.md section 14), and
// the checker reads it as one once it has checked the declaration: the
// initializer `p + q` read as arithmetic over constants, so `oak vet`
// accepted it with no warning, and the code generator, which is handed
// the call, refused it.
//
// One more binding is refused here for the same reason, that the code
// generator refused it after `oak vet` had accepted the program: a
// top-level binding without a written type whose checked type the
// lowering has no annotation for, `k := 42`, an `int`
// (docs/spec/90-backend.md section 6a). Static storage is declared with a
// type, and the C backend said `global k needs a type annotation for
// static storage`. The judgment is the lowering's
// (typechecker.StaticBindingsWithoutAType).

import (
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/typechecker"
)

// staticInitializerRefusals returns one error for each top-level binding
// of the checked program whose initializer is no compile-time constant,
// and for each that has a constant initializer and no type its storage
// can be declared with.
func staticInitializerRefusals(tc *typechecker.TypeChecker) []*diagnostic.Diagnostic {
	if tc == nil {
		return nil
	}
	return append(tc.NonConstantInitializers(), tc.StaticBindingsWithoutAType()...)
}
