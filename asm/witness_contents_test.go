package asm

import (
	"strings"
	"testing"
)

const sameSpansDecl = "same: (a: []u8, b: []u8) -> u32"

const sameSpansBody = "{\n  n: u32 = len(a)\n  i: u32 = 0\n  r: u32 = 1\n  while i < n {\n    r = a[i] != b[i] ? u32(0) | r\n    i = i + 1\n  }\n  r\n}"

func sameSpansMachine(step string) string {
	return "  bind x0, w1 = a\n  bind x2, w3 = b\n  clobber x9, x10, x11, x12\n  mov w9, #0\n  mov w10, #1\nloop:\n  cmp w9, w1\n  b.hs done\n  ldrb w11, [x0, w9, uxtw]\n  cmp w9, w3\n  b.hs trap\n  ldrb w12, [x2, w9, uxtw]\n  cmp w11, w12\n" + step + "  add w9, w9, #1\n  b loop\ndone:\n  mov w0, w10\n  ret\ntrap:\n  brk #1"
}

// On the fixed memory every span has contents of its own, so two spans
// are equal nowhere but by chance: a machine text that answers "not the
// same" for every pair of non-empty spans agreed with a body that
// compares them on every witness input
// (docs/spec/94-assembler.md §9, "The contents of a witness's spans").
// The witness now also runs inputs whose spans hold the same contents.
func TestWitnessRunsSpansWithTheSameContents(t *testing.T) {
	right := verifyCase(t, sameSpansDecl, sameSpansBody, sameSpansMachine("  csel w10, wzr, w10, ne\n"))
	if right.Kind == VerdictMismatch || right.Kind == VerdictTrusted {
		t.Fatalf("the comparing loop: %s: %s", right.Kind, right.Message)
	}
	wrong := verifyCase(t, sameSpansDecl, sameSpansBody, sameSpansMachine("  mov w10, #0\n"))
	if wrong.Kind != VerdictMismatch || !strings.Contains(wrong.Message, memoryNames[memoryShared]) {
		t.Fatalf("a loop that never finds two spans the same must be a mismatch on equal spans, got %s: %s", wrong.Kind, wrong.Message)
	}
}

// The inputs that name another memory stand in inputs of the grid: the
// names and values are the grid's but for the memory, and, on the
// shared memories of a unit with two spans, the lengths set to the
// longest's. A unit without a span has none; an input that names no
// memory reads the fixed one.
func TestWitnessContentInputs(t *testing.T) {
	spec, err := parseSignatureWithBody(sameSpansDecl + " = " + sameSpansBody)
	if err != nil {
		t.Fatal(err)
	}
	grid := loopWitnessInputs(&Function{}, spec)
	inputs := witnessContentInputs(grid)
	if len(inputs) == 0 {
		t.Fatal("no inputs for a unit with two spans")
	}
	memories, leveled := map[uint64]bool{}, 0
	for _, env := range inputs {
		memory, named := env[witnessMemoryKey]
		if !named || memory == memoryFixed || memory >= memoryKinds {
			t.Fatalf("an input names the memory %d (%v)", memory, named)
		}
		memories[memory] = true
		if len(env) != len(grid[0])+1 {
			t.Errorf("an input binds %d names, the grid %d", len(env), len(grid[0]))
		}
		if env["len(a)"] == env["len(b)"] && env["len(a)"] >= 2 {
			leveled++
		}
	}
	if len(memories) != memoryKinds-1 {
		t.Errorf("the inputs name %d memories of %d", len(memories), memoryKinds-1)
	}
	if leveled == 0 {
		t.Error("no input holds both spans at one length of two or more")
	}
	scalar, err := parseSignatureWithBody("f: (a: u32) -> u32 = a")
	if err != nil {
		t.Fatal(err)
	}
	if got := witnessContentInputs(loopWitnessInputs(&Function{}, scalar)); len(got) != 0 {
		t.Errorf("%d inputs for a unit without a span", len(got))
	}
	// One memory per input on both sides, and the fixed one by default.
	for _, env := range []map[string]uint64{nil, {}, {witnessMemoryKey: memoryFixed}} {
		if witnessElement(env, "a", 4, 8) != elementValue("a", 4, 8) {
			t.Errorf("an input that names no memory does not read the fixed one: %v", env)
		}
	}
	shared := map[string]uint64{witnessMemoryKey: memoryShared}
	if witnessElement(shared, "a", 4, 8) != witnessElement(shared, "b", 4, 8) {
		t.Error("the shared memory differs between two spans")
	}
	prefix := map[string]uint64{witnessMemoryKey: memoryPrefix}
	if witnessElement(prefix, "a", 2, 8) != witnessElement(prefix, "b", 2, 8) || witnessElement(prefix, "a", 3, 8) != elementValue("a", 3, 8) {
		t.Error("the prefix memory is not shared below three and the span's own from there")
	}
}

// A callee that compares the elements of two float spans, reached by a
// call: the summary of the call gave the callee's span parameters a
// contract without the element's floatness, so `left[i] == right[i]` was
// equality of the bits on the machine's side and the IEEE comparison on
// the Oak side. The two part where an element is a NaN, which the memory
// of all ones is: a caller that does nothing but call was a mismatch.
func TestWitnessContentsThroughACallOverFloatSpans(t *testing.T) {
	const frame = "  bind x0, w1 = left\n  bind x2, w3 = right\n  clobber x29, x30\n  frame 16\n  sub sp, sp, #16\n  stp x29, x30, [sp]\n"
	const leave = "  ldp x29, x30, [sp]\n  add sp, sp, #16\n  ret"
	for _, elem := range []string{"f32", "f64", "u32"} {
		helper := "sync: (left: []" + elem + ", right: []" + elem + ") -> u32 {\n  i: u32 = 0\n  while i < len(left) && i < len(right) && left[i] == right[i] {\n    i = i + u32(1)\n  }\n  i\n}"
		v := verifyWithHelper(t, "caller: (left: []"+elem+", right: []"+elem+") -> u32", "sync(left, right)", frame+"  bl sync\n"+leave, helper)
		if v.Kind == VerdictMismatch || v.Kind == VerdictTrusted {
			t.Errorf("%s: a caller that only calls: %s: %s", elem, v.Kind, v.Message)
		}
	}
}
