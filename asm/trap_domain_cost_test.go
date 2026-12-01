package asm

import (
	"fmt"
	"strings"
	"testing"
)

// The cost shape of the prover's le_init: a summarized loop, then a run of
// calls taken at their Oak bodies, each with traps behind a path that
// reads the results of the calls before it. The root scope then holds a
// few trapping ends per call on each side, and every end's path shares the
// terms of the ends before it.
const trapCostStep = "step: (v: []u32, x, k: u32) -> u32 = v[x] > k ? {\n assert(v[x] != k + u32(7))\n v[x] - k\n} | x + u32(1)"

func trapCostCase(calls int, drop int) (decl, oak, machine string) {
	decl = "run: (v: []u32, x, n: u32) -> u32"
	var source, code strings.Builder
	source.WriteString("{\n i: u32 = u32(0)\n while i < n {\n  i = i + u32(1)\n }\n a: u32 = x\n")
	code.WriteString("  bind x0, w1 = v\n  bind w2 = x\n  bind w3 = n\n  clobber x0, x1, x2, x3, x9, x19, x20, x30\n  frame 32\n  sub sp, sp, #32\n  str x30, [sp]\n  str x19, [sp, #8]\n  str x20, [sp, #16]\n  mov x19, x0\n  mov w20, w1\n  mov w9, #0\nloop:\n  cmp w9, w3\n  b.hs done\n  add w9, w9, #1\n  b loop\ndone:\n")
	for k := 1; k <= calls; k++ {
		fmt.Fprintf(&source, " a = step(v, a, u32(%d))\n", k)
		if k == drop {
			// The call's bounds check without its assert.
			fmt.Fprintf(&code, "  cmp w2, w20\n  b.hs trap\n  ldr w9, [x19, w2, uxtw #2]\n  add w0, w2, #1\n  sub w1, w9, #%d\n  cmp w9, #%d\n  csel w2, w1, w0, hi\n", k, k)
			continue
		}
		fmt.Fprintf(&code, "  mov x0, x19\n  mov w1, w20\n  mov w3, #%d\n  bl step\n  mov w2, w0\n", k)
	}
	source.WriteString(" a\n}")
	code.WriteString("  mov w0, w2\n  ldr x30, [sp]\n  ldr x19, [sp, #8]\n  ldr x20, [sp, #16]\n  add sp, sp, #32\n  ret")
	if drop != 0 {
		code.WriteString(trapEpilogue)
	}
	return decl, source.String(), code.String()
}

// A thousand trapping ends on each side are decided in one spelling of
// the scope (trapsCoveredBySpelling): no decision past the spelling is
// reached, so the work allowance is not touched. Before, each side's whole
// trap condition was spelled again for the other's ends, and this body
// took one to two minutes where it now takes a fraction of a second; the
// count is what the test holds, not the clock.
func TestTrapDomainCostShapeIsDecidedBySpelling(t *testing.T) {
	for _, calls := range []int{6, 250} {
		decl, oak, machine := trapCostCase(calls, 0)
		before := trapWorkSpent.Load()
		v := verifyWithCallee(t, decl, oak, machine, trapCostStep)
		if v.Kind != VerdictProven {
			t.Fatalf("%d calls after a loop: want proven, got %s: %s", calls, v.Kind, v.Message)
		}
		if spent := trapWorkSpent.Load() - before; spent != 0 {
			t.Fatalf("%d calls after a loop: %d term nodes went to decisions past the spelling, want none", calls, spent)
		}
	}
}

// The work allowance fails closed: a body that the decisions past the
// spelling do prove is evidence once they are cut short, with the reason,
// and a body that drops a check is never proof and never a mismatch on the
// allowance's account.
func TestTrapDomainWorkAllowanceFailsClosed(t *testing.T) {
	limit := trapWorkLimit
	defer func() { trapWorkLimit = limit }()
	const exhausted = "the trap-domain work allowance of 1 term nodes was exhausted"

	// A guard hoisted before the loop: proven, past the spelling.
	hoistDecl := "count: (n, b: u32) -> u32"
	hoistSource := strings.Replace(loopTrapCountSource, "  i =", "  assert(b != u32(1234))\n  i =", 1)
	hoistMachine := strings.Replace(loopTrapCountMachine, "  bind w0 = n\n", "  bind w0 = n\n  bind w1 = b\n", 1)
	hoistMachine = strings.Replace(hoistMachine, "  cmp w9, #1234\n  b.eq trap\n", "", 1)
	hoistMachine = strings.Replace(hoistMachine, "loop:\n", "  cbz w0, done\n  cmp w1, #1234\n  b.eq trap\nloop:\n", 1)
	before := trapWorkSpent.Load()
	if v := verifyCase(t, hoistDecl, hoistSource, hoistMachine); v.Kind != VerdictProven {
		t.Fatalf("the hoisted guard under the full allowance: got %s: %s", v.Kind, v.Message)
	}
	if trapWorkSpent.Load() == before {
		t.Fatal("the hoisted guard was decided by spelling alone: it no longer exercises the allowance")
	}
	trapWorkLimit = 1
	if v := verifyCase(t, hoistDecl, hoistSource, hoistMachine); v.Kind != VerdictWitnessed || !strings.Contains(v.Message, exhausted) {
		t.Errorf("the hoisted guard with the allowance spent: want evidence naming the allowance, got %s: %s", v.Kind, v.Message)
	}

	// One call's assert dropped: the machine returns where Oak traps. The
	// only mismatch that may be reported is a concrete witness's, found
	// before any allowance is spent (the short body's is); otherwise the
	// refusal names the allowance.
	for _, shape := range [][2]int{{3, 2}, {6, 3}} {
		decl, oak, dropped := trapCostCase(shape[0], shape[1])
		v := verifyWithCallee(t, decl, oak, dropped, trapCostStep)
		switch {
		case v.Kind == VerdictProven:
			t.Errorf("%d calls, the assert of call %d dropped, the allowance spent: proven: %s", shape[0], shape[1], v.Message)
		case v.Kind == VerdictMismatch:
			if !strings.Contains(v.Message, "Oak traps where the machine yields a value") {
				t.Errorf("%d calls, the assert of call %d dropped: a mismatch without a witness: %s", shape[0], shape[1], v.Message)
			}
		case !strings.Contains(v.Message, exhausted):
			t.Errorf("%d calls, the assert of call %d dropped: the refusal must name the allowance: %s: %s", shape[0], shape[1], v.Kind, v.Message)
		}
	}
}
