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
//
// And a third: a constant initializer the code generator has no value
// for. The checker judges the form of an initializer and evaluates none,
// so `zero: u32 = 0`, `q: u32 = u32(7) / zero` is a constant to it, and
// the code generator, which writes the value of every initializer into
// the C (docs/spec/90-backend.md section 8a), found that the division has
// none: `oak vet` accepted the program and every build refused it. The
// judgment is the code generator's own evaluation, asked here of the
// declarations as the generator is handed them (codegen.FoldGlobals), and
// not a second evaluator beside it: what it has no value for is refused
// with the generator's words, and what it has a value for is what the
// emitter writes.

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lowering"
	"github.com/SCKelemen/oak/typechecker"
)

// staticInitializerRefusals returns one error for each top-level binding
// of the checked program whose initializer is no compile-time constant,
// for each that has a constant initializer and no type its storage can be
// declared with, and for each whose constant initializer has no value.
func staticInitializerRefusals(root *ast.Program, tc *typechecker.TypeChecker) []*diagnostic.Diagnostic {
	if tc == nil {
		return nil
	}
	refusals := append(tc.NonConstantInitializers(), tc.StaticBindingsWithoutAType()...)
	return append(refusals, initializersWithoutAValue(root, tc)...)
}

// initializersWithoutAValue returns the refusal of each top-level binding
// whose constant initializer the code generator cannot evaluate
// (docs/spec/60-effects-allocation.md section 10a, docs/spec/90-backend.md
// section 5b).
//
// The generator reads the declarations lowered (lowering.LowerProgram),
// and the lowering of a declaration reads nothing but the declaration and
// the checker, so the top-level bindings are lowered here by themselves,
// with the refinements a constructor among them names
// (evaluator.NewConstantEnvironment). Nothing else of the program is
// lowered for the question.
func initializersWithoutAValue(root *ast.Program, tc *typechecker.TypeChecker) []*diagnostic.Diagnostic {
	if root == nil {
		return nil
	}
	var read []ast.Statement
	bindings := 0
	for _, stmt := range root.Statements {
		switch s := stmt.(type) {
		case *ast.VariableDeclaration:
			if s.Value != nil {
				bindings++
			}
			read = append(read, s)
		case *ast.ADTType:
			if s.Refinement != nil {
				read = append(read, s)
			}
		}
	}
	if bindings == 0 {
		return nil
	}
	lowered := lowering.LowerProgram(&ast.Program{Statements: read}, tc)
	var refusals []*diagnostic.Diagnostic
	for _, refusal := range codegen.FoldGlobals(lowered, tc).Refusals() {
		d := diagnostic.NewDiagnosticFromNodeWithCode(refusal.Declaration, "typechecker", typechecker.CodeGlobalInitializerNotConstant, refusal.Message)
		switch refusal.Kind {
		case codegen.FoldTraps:
			d.AddNote("the initializer is one of the constant forms, and the operation has no result for these operands: it traps where a program evaluates it (docs/spec/20-types.md sections 11.1, 11.3.4 and 12). Static storage holds the value of its initializer, which the compiler evaluates (docs/spec/60-effects-allocation.md section 10a); a command that generates no code evaluates the initializer when it loads the program, and stops there")
			d.AddHelp("give the binding a value the operation has, or compute it in a function, where the trap names the line")
		case codegen.FoldNotStorable:
			d.AddNote("the initializer reads a constant binding whose value is no scalar, and the compiled lanes write static storage from the values of scalars: a string, a record, an array, a view and a function are written where their literal stands (docs/spec/60-effects-allocation.md section 10a); a command that generates no code runs the program with the binding")
			d.AddHelp("write the literal again, or read the earlier binding where the value is used")
		case codegen.FoldNoWidth:
			d.AddNote(fmt.Sprintf("the width of %s is the target's, and the compiled lanes have no constant of that type: a binding of it holds a literal, or an operator over values of it, which is recorded at the target's width (docs/spec/90-backend.md section 5b); a command that generates no code runs the program with the binding", refusal.Type))
			d.AddHelp("write the value as a literal, or give both bindings a fixed-width type")
		}
		refusals = append(refusals, d)
	}
	return refusals
}
