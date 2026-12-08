package prove

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

// A protocol guard's refinement construction is the checker's binding, not
// a width conversion (library request D115). The decider that executes the
// program sees the construction's trap; a table that read `u16(x)` as a
// conversion took the step instead.
func TestProtocolRefinementConstructionIsTheProgramsCall(t *testing.T) {
	src := `u16: type = u32 where value < 100
Gate: protocol = {
  initial Idle
  go(x: u8): Idle -> Idle when u16(x) < 200
}
legal: (): u32 = gate_legal(gate_initial(), .Go(150)) ? 42 | 7
gives: theorem () { legal() == 42 }
main: (): i32 = i32_bits_u32(legal())
`
	model, err := compiler.New().WithSource("table.oak", src).Check().Get()
	if err != nil {
		t.Fatalf("check: %v", err)
	}
	results, err := Theorems(model, 0)
	if err != nil {
		t.Fatalf("theorems: %v", err)
	}
	for _, result := range results {
		if result.Name != "gives" {
			continue
		}
		if result.Status != Refuted || !strings.Contains(result.Detail, "the body traps") {
			t.Fatalf("gives: %s %q, want refuted because the body traps", result.Status, result.Detail)
		}
		return
	}
	t.Fatalf("the theorem was not decided: %v", results)
}
