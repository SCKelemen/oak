package compiler

import (
	"fmt"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// A guard that calls a name the program declares as a refinement
// constructs the refinement; it is not a width conversion the
// compile-time table may evaluate (docs/spec/20-types.md section 11.0c).
// The table must decline, leaving the branch tree whose code performs the
// construction's runtime check.
func TestProtocolLoweringDeclinesARefinementNamedConversion(t *testing.T) {
	machine := func(decl string) *protocolMachine {
		src := decl + `
Gate: protocol = {
  initial Idle
  go(x: u8): Idle -> Idle when u8(x) < 200
}
`
		p := parser.New(layout.New(scanner.New(src)))
		program := p.ParseProgram()
		if errs := p.Errors(); len(errs) > 0 {
			t.Fatalf("parse: %v", errs)
		}
		var declNode *ast.ProtocolDeclaration
		for _, stmt := range program.Statements {
			if d, ok := stmt.(*ast.ProtocolDeclaration); ok {
				declNode = d
			}
		}
		if declNode == nil {
			t.Fatal("no protocol declaration")
		}
		m, ok := analyzeProtocolDecls(declNode, ProtocolDeclarationsOf(program), func(code string, node ast.Node, format string, args ...interface{}) {
			t.Fatalf("%s: %s", code, fmt.Sprintf(format, args...))
		})
		if !ok {
			t.Fatal("protocol analysis failed")
		}
		return m
	}

	if l := machine("u8: type = u32 where value < 100\n").lowering(); l != nil {
		t.Fatalf("a guard calling the refinement u8 lowered to a table: %+v", l)
	}
	// The same shape with no refinement of the name is the builtin
	// conversion, and the table is the meaning.
	if l := machine("").lowering(); l == nil {
		t.Fatal("the control machine did not lower to a table")
	}
}

// The compiled table and the interpreter must agree on a guard's
// refinement construction: a value the predicate admits, and one it
// refuses (the program traps). Before the fix the table read `u16(x)` as
// the conversion and answered 42 for an inadmissible payload.
func TestE2EProtocolGuardRefinementCallMatchesInterpreter(t *testing.T) {
	machine := `u16: type = u32 where value < 100
Gate: protocol = {
  initial Idle
  go(x: u8): Idle -> Idle when u16(x) < 200
}
`
	program := func(payload int) string {
		return machine + fmt.Sprintf(`
legal: (): u32 = gate_legal(gate_initial(), .Go(%d)) ? 42 | 7
main: (): u32 = legal()
`, payload)
	}

	hold := program(50)
	if got := interpretChecked(t, hold); got != 42 {
		t.Fatalf("interpreter: valid refinement gave %d, want 42", got)
	}
	if code, abnormal := buildAndRun(t, "protocol_refinement_hold", hold); abnormal || code != 42 {
		t.Fatalf("compiled: valid refinement exit %d abnormal %v, want 42", code, abnormal)
	}

	fail := program(150)
	model, err := New().WithSource("protocol_refinement_fail.oak", fail).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if result := evaluator.Eval(model.Tree.Root, env); isEvalError(result) {
		t.Fatalf("defining the program failed: %s", result.Inspect())
	}
	call := parser.New(layout.New(scanner.New("main()"))).ParseProgram()
	if result := evaluator.Eval(call, env); !isEvalError(result) {
		t.Fatalf("interpreter returned %v, want the refinement's trap", result)
	}
	if code, abnormal := buildAndRun(t, "protocol_refinement_fail", fail); !abnormal {
		t.Fatalf("compiled: invalid refinement exit %d, want the refinement's trap", code)
	}
}
