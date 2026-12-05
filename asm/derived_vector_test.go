package asm

import "testing"

// A vector access through a derived span is an access of the root span at
// start + i (docs/spec/94-assembler.md §9, "A vector store through a
// derived span" and "A vector access through a view of an array"). The
// Oak side logged the store at the root's i: a body written by hand that
// stored there agreed with it, and the body that stores where the program
// does disagreed. Each body here is one of the two, for the store and for
// the load.
func TestVerifyVectorAccessThroughADerivedSpan(t *testing.T) {
	storeDecl := "put: (s: [*]u32) -> ()"
	storeOak := "{\n  part: [*]u32 = subslice(s, u32(1), u32(5))\n  simd.store_u32x4(part, u32(0), simd.splat_u32x4(u32(9)))\n}"
	store := func(at string) string {
		return "  bind x0, w1 = s\n  clobber x9, v0\n  cmp w1, #6\n  b.lo trap\n  movz w9, #9\n  dup v0.4s, w9\n  str q0, " + at + "\n  ret\ntrap:\n  brk #1"
	}
	if v := verifyCase(t, storeDecl, storeOak, store("[x0, #4]")); v.Kind != VerdictProven {
		t.Errorf("a store at the root's start + i must be proven, got %s: %s", v.Kind, v.Message)
	}
	if v := verifyCase(t, storeDecl, storeOak, store("[x0]")); v.Kind != VerdictMismatch {
		t.Errorf("a store at the root's i must be a mismatch, got %s: %s", v.Kind, v.Message)
	}
	if v := verifyCase(t, storeDecl, storeOak, store("[x0, #8]")); v.Kind != VerdictMismatch {
		t.Errorf("a store one element late must be a mismatch, got %s: %s", v.Kind, v.Message)
	}

	loadDecl := "peek: (v: []u32) -> u32"
	loadOak := "{\n  part: []u32 = subslice(v, u32(1), u32(5))\n  simd.any_u32x4(simd.load_u32x4(part, u32(0))) ? u32(1) | u32(0)\n}"
	load := func(at string) string {
		return "  bind x0, w1 = v\n  clobber x9, v0\n  cmp w1, #6\n  b.lo trap\n  ldr q0, " + at + "\n  umaxv b0, v0.16b\n  umov w9, v0.b[0]\n  cmp w9, #0\n  cset w0, ne\n  ret\ntrap:\n  brk #1"
	}
	if v := verifyCase(t, loadDecl, loadOak, load("[x0, #4]")); v.Kind != VerdictProven {
		t.Errorf("a load at the root's start + i must be proven, got %s: %s", v.Kind, v.Message)
	}
	if v := verifyCase(t, loadDecl, loadOak, load("[x0]")); v.Kind != VerdictMismatch {
		t.Errorf("a load at the root's i must be a mismatch, got %s: %s", v.Kind, v.Message)
	}
}
