package main

import (
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/prove"
)

// agreeSettled opens a ladder row that the obligation folded by the
// clause engine contradicts. Its message named the row's status after the
// row was opened, so every such row read "the ladder said open", and it
// ran the fold's message on after "folds the obligation to". Under
// `--solver sat`, a theorem the ladder decided in all of its 1 cases
// read: "the ladder said open (all 1 cases), the clause engine folds the
// obligation to the obligation folds to true in Oak's clause engine".
func TestAgreeSettledNamesTheLadderVerdict(t *testing.T) {
	for _, test := range []struct {
		ladder          prove.Status
		detail, message string
		fold            asm.DecisionKind
		want            string
	}{
		{prove.Decided, "all 1 cases", "the obligation folds to true in Oak's clause engine", asm.DecisionRefuted,
			"the certificate rung disagrees with the ladder: the ladder decided it (all 1 cases), the clause engine refutes it (the obligation folds to true in Oak's clause engine)"},
		{prove.Refuted, "counterexample (no parameters)", "at the bit level (the obligation folds to a constant, lowered in Oak)", asm.DecisionProven,
			"the certificate rung disagrees with the ladder: the ladder refuted it (counterexample (no parameters)), the clause engine proves it (at the bit level (the obligation folds to a constant, lowered in Oak))"},
	} {
		got := agreeSettled(prove.Result{Name: "kept", Status: test.ladder, Detail: test.detail}, &asm.Decision{Kind: test.fold, Message: test.message})
		if got.Status != prove.Open || got.Detail != test.want {
			t.Errorf("ladder %s, fold %d: got %s %q\nwant open %q", test.ladder, test.fold, got.Status, got.Detail, test.want)
		}
	}
	// Agreement keeps the ladder's verdict, and a row the ladder left open
	// takes the fold's.
	if got := agreeSettled(prove.Result{Status: prove.Decided, Detail: "all 1 cases"}, &asm.Decision{Kind: asm.DecisionProven}); got.Status != prove.Decided {
		t.Errorf("an agreeing fold opened the row: %s %q", got.Status, got.Detail)
	}
	if got := agreeSettled(prove.Result{Status: prove.Open}, &asm.Decision{Kind: asm.DecisionRefuted, Message: "the claim is false on every input"}); got.Status != prove.Refuted || got.Detail != "the claim is false on every input" {
		t.Errorf("an open row did not take the fold: %s %q", got.Status, got.Detail)
	}
}
