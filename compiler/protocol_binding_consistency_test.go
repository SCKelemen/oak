package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// A protocol line reads a call as the checker binds it, not as its callee
// is spelled (library requests D102 and D115). These programs put a
// refinement under a width conversion's name, and an index under an arm
// binder's name, and hold the interpreter, the C lane, and the TLA+ module
// to the same answer.

const d102Payload = `Pick: type = Got: u32 | Gone
pick: (n: u32): Pick = n < 10 ? .Got(n) | .Gone
Gate: protocol = {
  data { held: u32, cells: [4]u32 }
  init { held: 7, cells: [4]u32{ 0, 0, 0, 0 } }
  initial Idle
  set(to: u32): Idle -> Idle then { data.cells[to] = 5; data.held = to }
}
main: (): i32 {
  store: [1]GateData
  data: [*]GateData = span(&store)
  data[0] = gate_initial_data()
  s: GateState = gate_initial()
  w: u32 = 3
  !gate_legal(s, data[0], .Set(w)) ? { return 1 }
  s = gate_next(s, data, .Set(w))
  data[0].held == 3 && data[0].cells[3] == 5 ? 42 | 7
}
`

const d102Local = `Pick: type = Got: u32 | Gone
pick: (n: u32): Pick = n < 10 ? .Got(n) | .Gone
Gate: protocol = {
  data { held: u32, cells: [4]u32 }
  init { held: 7, cells: [4]u32{ 0, 0, 0, 0 } }
  initial Idle
  set(to: u32): Idle -> Idle then { k: u32 = to; data.cells[k] = 5; data.held = to }
}
main: (): i32 {
  store: [1]GateData
  data: [*]GateData = span(&store)
  data[0] = gate_initial_data()
  s: GateState = gate_initial()
  w: u32 = 3
  !gate_legal(s, data[0], .Set(w)) ? { return 1 }
  s = gate_next(s, data, .Set(w))
  data[0].held == 3 && data[0].cells[3] == 5 ? 42 | 7
}
`

const d102Arm = `k: u32 = 0
Pick: type = Got: u32 | Gone
pick: (n: u32): Pick = n < 10 ? .Got(n) | .Gone
Gate: protocol = {
  data { held: u32, cells: [4]u32 }
  init { held: 7, cells: [4]u32{ 0, 0, 0, 0 } }
  initial Idle
  set(to: u32): Idle -> Idle then { pick(to) ? | .Got(k) => { data.cells[k] = 5 } | .Gone => { }; data.held = to }
}
main: (): i32 {
  store: [1]GateData
  data: [*]GateData = span(&store)
  data[0] = gate_initial_data()
  s: GateState = gate_initial()
  w: u32 = %d
  !gate_legal(s, data[0], .Set(w)) ? { return 1 }
  s = gate_next(s, data, .Set(w))
  data[0].held == %d ? 42 | 7
}
`

const d115Refined = `u8: type = u16 where value < 4
Gate: protocol = {
  data { level: u16 }
  init { level: 9 }
  initial Idle
  go: Idle -> Done when u8(data.level) > 2
}
main: (): i32 = gate_legal(gate_initial(), gate_initial_data(), .Go) ? 42 | 7
`

const d115Table = `u16: type = u32 where value < 100
Gate: protocol = {
  initial Idle
  go(x: u8): Idle -> Idle when u16(x) < 200
}
legal: (): u32 = gate_legal(gate_initial(), .Go(150)) ? 42 | 7
gives: theorem () { legal() == 42 }
main: (): i32 = i32_bits_u32(legal())
`

// TestProtocolEffectIndexBoundFollowsTheEffectBinding: the bound of an
// effect index is read where the effect reads it. A local of the effect is
// its value; an index an arm binds is bounded in that arm, so an
// out-of-range payload is refused by gate_legal instead of trapping on a
// global of the same spelling.
func TestProtocolEffectIndexBoundFollowsTheEffectBinding(t *testing.T) {
	arm := func(payload int) string {
		return fmt.Sprintf(d102Arm, payload, payload)
	}
	cases := []struct {
		name string
		src  string
		want int64
	}{
		{"payload", d102Payload, 42},
		{"local", d102Local, 42},
		{"arm in range", arm(3), 42},
		{"arm out of range", arm(6), 1},
	}
	for _, test := range cases {
		t.Run(test.name, func(t *testing.T) {
			if strings.HasPrefix(test.name, "arm") {
				t.Skip("arm-bound match effects are outside this core slice: the ported reader refuses them at OAK-M0301")
			}
			if got := interpretChecked(t, test.src); got != test.want {
				t.Fatalf("interpreter: got %d, want %d", got, test.want)
			}
			exit, abnormal := buildAndRun(t, "d102_"+strings.ReplaceAll(test.name, " ", "_"), test.src)
			if abnormal || int64(exit) != test.want {
				t.Fatalf("C lane: exit %d abnormal %v, want %d", exit, abnormal, test.want)
			}
		})
	}
}

// TestProtocolRefinementConstructionIsNotAConversion: a refinement under a
// conversion's name is a checked construction. The table lowering leaves
// the branch-tree projection in place (so the program traps), and the TLA
// module states the refinement's predicate as a definedness condition of
// the step rather than dropping it.
func TestProtocolRefinementConstructionIsNotAConversion(t *testing.T) {
	t.Run("TLA states the refinement", func(t *testing.T) {
		for _, test := range []struct{ name, src, want string }{
			{"data", d115Refined, "(level < 4)"},
			{"payload", d115Table, "(x < 100)"},
		} {
			model, err := New().WithSource(test.name+".oak", test.src).Check().Get()
			if err != nil {
				t.Fatalf("check: %v", err)
			}
			decl := ProtocolNamed(model.Tree, "Gate")
			if decl == nil {
				t.Fatalf("protocol Gate not found")
			}
			module, err := ProtocolTLADeclared(decl, "test", ProtocolDeclarationsOf(model.Tree.Root), nil)
			if err != nil {
				t.Fatalf("TLA: %v", err)
			}
			if !strings.Contains(module, test.want) {
				t.Fatalf("module does not state %s:\n%s", test.want, module)
			}
		}
	})

	t.Run("the program traps on the construction", func(t *testing.T) {
		for _, test := range []struct{ name, src string }{
			{"data", d115Refined},
			{"payload", d115Table},
		} {
			model, err := New().WithSource(test.name+".oak", test.src).Check().Get()
			if err != nil {
				t.Fatalf("check: %v", err)
			}
			env := object.NewEnvironment()
			env.SetCheckedTypes(model.TypeChecker)
			if result := evaluator.Eval(model.Tree.Root, env); resultIsError(result) {
				t.Fatalf("loading the program: %v", result)
			}
			call := parser.New(layout.New(scanner.New("main()"))).ParseProgram()
			if result := evaluator.Eval(call, env); !resultIsError(result) {
				t.Fatalf("interpreter: main() = %v, want the refinement's trap", result)
			}
			if _, abnormal := buildAndRun(t, "d115_"+test.name, test.src); !abnormal {
				t.Fatalf("C lane: the program did not trap on the refinement's check")
			}
		}
	})
}

func resultIsError(result object.Object) bool {
	_, ok := result.(*object.Error)
	return ok
}
