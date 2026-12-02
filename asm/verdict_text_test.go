package asm

import (
	"strings"
	"testing"
)

// One body has one verdict text (docs/spec/94-assembler.md, "One body, one
// verdict text"). The bit level runs its variable orders together and the
// first to decide stops the others; the proven text named that order and
// the size of its diagram, so the text of one body's verdict followed the
// scheduler. The body here is decided at the bit level under more than one
// order; every verification of it must say the same thing, and must not
// name an order or a node count.
func TestBitLevelVerdictTextIsOneText(t *testing.T) {
	texts := map[string]int{}
	for range 60 {
		// A carry-save sum: two parameters, so the interleaved order and the
		// per-parameter blocks both run, and no word-level rule closes it.
		verdict := verifyCase(t, "sum: (a, b: u32) -> u32", "(a ^ b) + ((a & b) << 1)",
			"  bind w0 = a\n  bind w1 = b\n  add w0, w0, w1\n  ret")
		if verdict.Kind != VerdictProven {
			t.Fatalf("want proven, got %s: %s", verdict.Kind, verdict.Message)
		}
		texts[verdict.Message]++
	}
	if len(texts) != 1 {
		t.Errorf("one body was given %d verdict texts: %v", len(texts), texts)
	}
	for text := range texts {
		if !strings.Contains(text, "at the bit level") {
			t.Fatalf("the body is not decided at the bit level, so this test holds nothing: %s", text)
		}
		for _, word := range []string{"BDD nodes", "in a block", "first", "apart"} {
			if strings.Contains(text, word) {
				t.Errorf("the text names the winning order or its size (%q): %s", word, text)
			}
		}
	}
}

// An implication costs a proof the same whichever order decides it first
// (impliesEqualDepth; docs/spec/94-assembler.md, "One body, one verdict
// text"). The charge was the largest diagram among the orders when the
// first one finished, which is as far as the scheduler had let the others
// run, so what was left of a loop proof's budget for the next implication,
// and with it whether the body was proven, changed from run to run.
func TestImplicationChargeDoesNotFollowTheScheduler(t *testing.T) {
	x, y := paramTerm("x", 32), paramTerm("y", 32)
	// A carry-save sum against the sum: decided at the bit level only, under
	// two orders (interleaved and per-parameter blocks) of unequal size.
	a := binaryTerm("add", binaryTerm("xor", x, y), binaryTerm("shl", binaryTerm("and", x, y), constTerm(1, 32)))
	b := binaryTerm("add", x, y)
	widthOf := func(string) int { return 32 }
	left := map[int]int{}
	for range 200 {
		budget := &nodeBudget{remaining: 1 << 20, loop: true}
		if holds, decided := impliesEqualWithin(constTerm(1, 1), a, b, widthOf, budget); !decided || !holds {
			t.Fatalf("the sum must be proven: holds=%v decided=%v", holds, decided)
		}
		left[budget.remaining]++
	}
	if len(left) != 1 {
		t.Errorf("one implication left a proof %d different budgets: %v", len(left), left)
	}
	for remaining := range left {
		if remaining == 1<<20 {
			t.Fatalf("the implication cost nothing, so this test holds nothing")
		}
	}
}
