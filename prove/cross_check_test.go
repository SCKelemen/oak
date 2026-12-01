package prove

import (
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

// One CrossCheck over a program gives every theorem the result a check with
// its own setup gives (GoDecision, GoWitness, GoEnumeration): the shared
// function map, declarations, environment, and domains change no verdict,
// whichever order the theorems are checked in.
func TestCrossCheckAgreesWithAFreshSetupPerTheorem(t *testing.T) {
	const source = `G: u32 = 7
twice: (x: u32): u32 = x + x
enumerated: theorem (x: u8) { x + x == x * u8(2) }
enumerated_false: theorem (x: u8) { x + u8(1) > x }
bit_level: theorem (x: u32) { twice(x) == x << u32(1) }
bit_level_false: theorem (x: u32, y: u32) { x * y == x + y }
global: theorem (x: u32) { x + G == G + x }
closed: theorem () { twice(u32(3)) == u32(6) }

main: (): i32 = 0
`
	model, err := compiler.New().WithSyntaxRewrite(Obligations).WithSource("cross.oak", source).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	names := []string{"enumerated", "enumerated_false", "bit_level", "bit_level_false", "global", "closed"}
	checks := NewCrossCheck(model)
	for pass := 0; pass < 2; pass++ {
		for i := range names {
			// The second pass checks in reverse order over the same setup.
			name := names[i]
			if pass == 1 {
				name = names[len(names)-1-i]
			}
			if got, want := pair(checks.Decision(name, "")), pair(GoDecision(model, name, "")); got != want {
				t.Fatalf("%s: Decision %v, fresh %v", name, got, want)
			}
			if got, want := pair(checks.Witness(name)), pair(GoWitness(model, name)); got != want {
				t.Fatalf("%s: Witness %v, fresh %v", name, got, want)
			}
			if got, want := pair(checks.Enumeration(name, 0)), pair(GoEnumeration(model, name, 0)); got != want {
				t.Fatalf("%s: Enumeration %v, fresh %v", name, got, want)
			}
		}
	}
	if r, ok := checks.Enumeration("enumerated_false", 0); !ok || r.Status != Refuted {
		t.Fatalf("enumerated_false: %v %v", r, ok)
	}
}

type checkResult struct {
	status Status
	detail string
	ok     bool
}

func pair(r Result, ok bool) checkResult { return checkResult{r.Status, r.Detail, ok} }
