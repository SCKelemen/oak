package prove

import (
	"testing"

	"github.com/SCKelemen/oak/asm"
)

// A program may declare a refinement under a builtin type's name, and the
// name written as a type is the builtin all the same
// (docs/spec/20-types.md section 11.0c): beside
// `u128: type = u8 where value > 5`, `take`'s parameter `k: u128` holds
// 300, and `take(300)` is true.
//
// forDecider restates every callee for the bit-level decider, not only
// the theorem. It read the annotation by its spelling (tc.Refinement), so
// `take` became `(k: u8)`. In the default mode, the deferred bit-level
// rung hands a u128 problem to the Go u128 decider (decideU128Theorem),
// which bound 300 at 8 bits (44), compared it with 300, and refuted the
// closed `take(300)`. The row is the table's at
// reviews/v1-2026-11/fixes/probes/batch10/alias-under-a-builtin-types-name/prover-refutes-u128.
func TestDeciderKeepsACalleesBuiltinNamedParameter(t *testing.T) {
	model := check(t, `
u128: type = u8 where value > 5
pub take: (k: u128): Bool = k == 300
pub narrow: (k: u128): Bool = k == 44
kept: theorem () { take(300) }
wrapped: theorem () { narrow(300) }
main: (): i32 = take(300) ? 42 | 7
`)
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		t.Fatal(err)
	}
	decls := declarationsOf(model.Tree.Root, model.TypeChecker)
	for _, test := range []struct {
		theorem, callee string
		holds           bool
	}{
		{"kept", "take", true},
		{"wrapped", "narrow", false},
	} {
		stated, callees, guards, reason := forDecider(model.TypeChecker, functions[test.theorem], functions, decls)
		if reason != "" {
			t.Fatalf("%s: %s", test.theorem, reason)
		}
		if got := callees[test.callee].Parameters[0].Type.String(); got != "u128" {
			t.Errorf("%s: %s restated as (k: %s), want the builtin as written", test.theorem, test.callee, got)
		}
		decision, handled := decideU128Theorem(stated, callees, guards, decls)
		switch {
		case !handled:
		case test.holds && decision.Kind == asm.DecisionRefuted:
			t.Errorf("%s, true by the builtin, is refuted: %s", test.theorem, decision.Message)
		case !test.holds && decision.Kind == asm.DecisionProven:
			t.Errorf("%s, false by the builtin, is decided: %s", test.theorem, decision.Message)
		}
	}
}
