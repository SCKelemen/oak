package asm

import "testing"

// TestWitnessPassBudgetsQuantifiers checks the cost estimate that bounds
// the witness pass (review: prover-performance finding 3): nested binders
// multiply, so two u8 binders are 65,536 body evaluations per input and
// the 2^20 budget keeps 16 of the fixed inputs, where all 274 cost
// 18 million evaluations and 13 s before the first diagram.
func TestWitnessPassBudgetsQuantifiers(t *testing.T) {
	a, b := paramTerm("a@q1", 8), paramTerm("b@q2", 8)
	body := cmpTerm("eq", binaryTerm("add", a, b), constTerm(7, 8))
	inner := quantTerm("exists", "b@q2", 8, body, b)
	outer := quantTerm("forall", "a@q1", 8, inner, a)
	cost := quantifierEvaluations([]*term{outer}, map[*term]uint64{})
	if cost < 1<<16 || cost > 1<<18 {
		t.Fatalf("two nested u8 binders cost %d evaluations, want about 2^16", cost)
	}
	if allowed := witnessEvaluationBudget / cost; allowed == 0 || allowed > 64 {
		t.Fatalf("the budget keeps %d inputs, want a handful", allowed)
	}
	if plain := quantifierEvaluations([]*term{body}, map[*term]uint64{}); plain > 16 {
		t.Fatalf("a quantifier-free claim costs %d, want a few evaluations", plain)
	}
}
