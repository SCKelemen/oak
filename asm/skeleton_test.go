package asm

import "testing"

// The control skeleton (controlSkeleton) over-approximates a theorem: a
// proof over it must be a proof of the theorem. Each law below is decided
// concretely, and wherever the skeleton proves a law the concrete diagram
// proves it too; the skeleton proves the laws whose truth is the control's
// alone, and a comparison read twice is one outcome.
func TestControlSkeletonProvesOnlyWhatHolds(t *testing.T) {
	cases := []struct {
		name, source string
		skeleton     bool // the skeleton proves it
	}{
		// The result is chosen among constants: the comparison is free.
		{"chosen", `law: theorem (x: u32, y: u32) { (x < y ? u32(1) | u32(2)) <= u32(2) }`, true},
		// One comparison written twice: one outcome, so exactly one of the
		// two constants is one.
		{"repeated", `law: theorem (x: u32, y: u32) { (x < y ? u32(1) | u32(0)) + (x < y ? u32(0) | u32(1)) == u32(1) }`, true},
		// False: the constant chosen depends on the outcome.
		{"chosen_false", `law: theorem (x: u32, y: u32) { (x < y ? u32(1) | u32(2)) == u32(1) }`, false},
		// True, but only through the value compared: incomplete there.
		{"through_value", `law: theorem (x: u32) { (x < u32(5) ? x | u32(5)) <= u32(5) }`, false},
		// True, but the two comparisons are different terms.
		{"two_comparisons", `law: theorem (x: u32, y: u32) { x == y || x != y }`, false},
		// False everywhere the comparison holds.
		{"guarded_false", `law: theorem (x: u32, y: u32) { x >= y || (x < y ? u32(3) | u32(1)) == u32(1) }`, false},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			sig, functions := parseTheoremRootProgram(t, c.source, "law")
			lowered, undecided := lowerTheorem(sig, functions, nil, Declarations{})
			if undecided != nil {
				t.Fatalf("lower: %s", undecided.Message)
			}
			simplified := simplifyLowered(lowered)
			concrete, decided := raceOrders(simplified)
			if !decided {
				t.Fatalf("the concrete diagram exceeded its budget")
			}
			skeleton := controlSkeleton(simplified)
			proved := false
			if skeleton != nil {
				decision, done := raceOrders(skeleton)
				proved = done && decision.Kind == DecisionProven
			}
			if proved && concrete.Kind != DecisionProven {
				t.Fatalf("the skeleton proves a law the concrete diagram decides as %v (%s)", concrete.Kind, concrete.Message)
			}
			if proved != c.skeleton {
				t.Errorf("the skeleton proves it: %v, want %v", proved, c.skeleton)
			}
		})
	}
}
