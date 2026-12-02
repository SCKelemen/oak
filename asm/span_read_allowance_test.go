package asm

import (
	"strings"
	"testing"
)

// The span readers of one verification build a bounded number of
// conditionals (spanReadWorkLimit), and past the bound the verdict is
// trusted with the reason: a body the verifier proves is not proven, and a
// body that is wrong is not called a disagreement, since what was compared
// after the readers stopped is not the body's memory.
func TestSpanReadAllowanceFailsClosed(t *testing.T) {
	const decl = "poke: (v: [*]u32, i: u32, j: u32, x: u32) -> u32"
	const oak = "{\n  v[i] = x\n  v[j]\n}"
	const right = "  bind x0, w1 = v\n  bind w2 = i\n  bind w3 = j\n  bind w4 = x\n  cmp w2, w1\n  b.hs trap\n  str w4, [x0, w2, uxtw #2]\n  cmp w3, w1\n  b.hs trap\n  ldr w0, [x0, w3, uxtw #2]\n  ret\ntrap:\n  brk #1"
	// The store is at j, not i.
	const wrong = "  bind x0, w1 = v\n  bind w2 = i\n  bind w3 = j\n  bind w4 = x\n  cmp w2, w1\n  b.hs trap\n  cmp w3, w1\n  b.hs trap\n  str w4, [x0, w3, uxtw #2]\n  ldr w0, [x0, w3, uxtw #2]\n  ret\ntrap:\n  brk #1"

	if v := verifyCase(t, decl, oak, right); v.Kind != VerdictProven {
		t.Fatalf("within the allowance: want proven, got %s: %s", v.Kind, v.Message)
	}
	if v := verifyCase(t, decl, oak, wrong); v.Kind != VerdictMismatch {
		t.Fatalf("within the allowance: a store at another element must be a mismatch, got %s: %s", v.Kind, v.Message)
	}

	saved := spanReadWorkLimit
	spanReadWorkLimit = 0
	defer func() { spanReadWorkLimit = saved }()
	for name, machine := range map[string]string{"the right body": right, "the wrong body": wrong} {
		v := verifyCase(t, decl, oak, machine)
		if v.Kind != VerdictTrusted {
			t.Errorf("%s past the allowance: want trusted, got %s: %s", name, v.Kind, v.Message)
		}
		if !strings.Contains(v.Message, "the reads of span memory exceeded the verifier's allowance") {
			t.Errorf("%s past the allowance: the verdict does not say why: %s", name, v.Message)
		}
	}
}
