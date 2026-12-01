package main

import (
	"testing"

	"github.com/SCKelemen/oak/prove"
)

// The race's verdict is the lowest slot that decides, whatever order the
// slots answer in: a slot that decides first waits for every slot below
// it, so the verdict and its node count do not depend on which process
// finishes first (review item PE-15).
func TestRaceWinnerIsTheLowestSlotThatDecides(t *testing.T) {
	decided := func(nodes int) prove.SolverVerdict { return prove.SolverVerdict{Status: 0, Nodes: nodes} }
	exceeded := prove.SolverVerdict{Status: 2}
	unsupported := prove.SolverVerdict{Status: 3}
	type answer struct {
		slot    int
		v       prove.SolverVerdict
		decided bool
	}
	answers := []answer{{0, exceeded, false}, {1, decided(60578), true}, {2, decided(1851), true}}
	for _, order := range [][]int{{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}} {
		r := newRaceWinner(3)
		var got prove.SolverVerdict
		settledAt := -1
		for k, i := range order {
			if v, done := r.answer(answers[i].slot, answers[i].v, answers[i].decided); done && settledAt < 0 {
				got, settledAt = v, k
			}
		}
		if settledAt < 0 || got.Nodes != 60578 {
			t.Fatalf("answers in the order %v: settled at %d with %+v, want slot 1's verdict (60578 nodes)", order, settledAt, got)
		}
	}
	// A decided slot does not settle while a slot below it is out.
	r := newRaceWinner(3)
	if _, done := r.answer(2, decided(5), true); done {
		t.Fatal("slot 2 settled before slots 0 and 1 answered")
	}
	if _, done := r.answer(1, exceeded, false); done {
		t.Fatal("slot 2 settled before slot 0 answered")
	}
	if v, done := r.answer(0, unsupported, false); !done || v.Nodes != 5 {
		t.Fatalf("after slots 0 and 1 declined: %+v, %v; want slot 2's verdict", v, done)
	}
	// With none decided, unsupported outranks exceeded in either order.
	for _, pair := range [][2]prove.SolverVerdict{{exceeded, unsupported}, {unsupported, exceeded}} {
		r := newRaceWinner(2)
		r.answer(0, pair[0], false)
		if v, done := r.answer(1, pair[1], false); !done || v.Status != 3 || v.Winner != -1 {
			t.Fatalf("no slot decided (%d, then %d): %+v, %v; want unsupported", pair[0].Status, pair[1].Status, v, done)
		}
	}
	// A repeated answer is ignored, and a race whose lower slot never
	// answers takes its lowest decided slot when the processes end.
	r = newRaceWinner(2)
	r.answer(1, decided(7), true)
	r.answer(1, decided(9), true)
	if v, ok := r.ended(); !ok || v.Nodes != 7 {
		t.Fatalf("ended: %+v, %v; want slot 1's first verdict", v, ok)
	}
}
