package asm

import (
	"testing"
)

// One theorem has one decision text (raceOrders; docs/spec/94-assembler.md,
// "One body, one verdict text"). The prover's bit level runs its variable
// orders together, and the first to decide stopped the others, so the text
// of a decision (the diagram's size and the order it names, the
// counterexample of a refutation) followed the scheduler. raceOrders owes
// the decision of the smallest diagram that decides, the earlier order on a
// tie: the one found by deciding each order alone.
func TestProverDecisionTextIsOneText(t *testing.T) {
	for _, test := range []struct {
		name, source string
		deciders     int
	}{
		// Decided under both orders in diagrams of one size, the
		// per-parameter blocks the faster: the tie goes to the interleaved
		// order, the earlier, whose text names no order.
		{"tie", "law: (a, b: u32) -> Bool = (a | b) - (a & b) == a ^ b\n", 2},
		// A carry-save sum against the sum: decided under the interleaved
		// order alone, the blocks past the budget.
		{"one order", "law: (a, b: u32) -> Bool = (a ^ b) + ((a & b) << u32(1)) == a + b\n", 1},
		// False wherever a's high half is 0x1234: the refutation names the
		// counterexample of the order that decides.
		{"refuted", "law: (a, b: u32) -> Bool = (a ^ b) + ((a & b) << u32(1)) != a + b || (a >> u32(16)) != u32(4660)\n", 1},
	} {
		t.Run(test.name, func(t *testing.T) {
			sig, functions := parseTheoremRootProgram(t, test.source, "law")
			lowered, undecided := lowerTheorem(sig, functions, nil, Declarations{})
			if undecided != nil {
				t.Fatalf("not lowered: %s", undecided.Message)
			}
			want, smallest, deciders := "", 0, 0
			evaluator := newTermEvaluator(append([]*term{lowered.claim}, lowered.traps...)...)
			for _, bl := range lowered.blasters() {
				decision, exceeded := decideBlasted(bl, lowered, lowered.traps, lowered.claim, lowered.names, evaluator.fork())
				if exceeded {
					continue
				}
				if nodes := len(bl.bdd.nodes); deciders == 0 || nodes < smallest {
					want, smallest = decision.Message, nodes
				}
				deciders++
			}
			if deciders != test.deciders {
				t.Fatalf("%d orders decide alone, want %d, so this test holds something else", deciders, test.deciders)
			}
			for range 60 {
				if got, decided := raceOrders(lowered); !decided || got.Message != want {
					t.Fatalf("raceOrders gave %q (decided %v), want the smallest diagram's %q", got.Message, decided, want)
				}
			}
			texts := map[string]int{}
			for range 60 {
				sig, functions := parseTheoremRootProgram(t, test.source, "law")
				texts[DecideTheorem(sig, functions).Message]++
			}
			if len(texts) != 1 {
				t.Errorf("one theorem was given %d decision texts: %v", len(texts), texts)
			}
		})
	}
}
