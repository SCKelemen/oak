package asm

import (
	"strings"
	"testing"
)

// The trap-domain obligation is two-way (docs/spec/94-assembler.md §8,
// "Two-way trap-domain admission"): a body is proven only if, on every
// well-typed input, the machine reaches a trap end exactly where the Oak
// body traps. Each case here is a machine body that returns where Oak
// traps; under the one-way rule every one of them was "proven".

type twoWayCase struct {
	name, decl, oak, machine string
}

func requireRefused(t *testing.T, tc twoWayCase, wantMismatch bool) {
	t.Helper()
	v := verifyCase(t, tc.decl, tc.oak, tc.machine)
	if v.Kind == VerdictProven {
		t.Errorf("%s: proven, but the machine returns where Oak traps: %s", tc.name, v.Message)
		return
	}
	if wantMismatch && (v.Kind != VerdictMismatch || !strings.Contains(v.Message, "Oak traps where the machine yields a value")) {
		t.Errorf("%s: want a mismatch naming the input on which Oak traps, got %s: %s", tc.name, v.Kind, v.Message)
	}
}

func requireProven(t *testing.T, tc twoWayCase) {
	t.Helper()
	if v := verifyCase(t, tc.decl, tc.oak, tc.machine); v.Kind != VerdictProven {
		t.Errorf("%s: want proven, got %s: %s", tc.name, v.Kind, v.Message)
	}
}

// A dropped assert is a dropped check: the machine returns `a` on the
// inputs the Oak body refuses.
func TestTwoWayTrapDomainDroppedAssert(t *testing.T) {
	decl := "f: (a: u64) -> u64"
	oak := "{ assert(a > u64(3)); a }"
	requireRefused(t, twoWayCase{"dropped assert", decl, oak, "  bind x0 = a\n  ret"}, true)
	// Weakened: the machine checks a > 2 where Oak asserts a > 3.
	requireRefused(t, twoWayCase{"weakened assert", decl, oak, "  bind x0 = a\n  cmp x0, #2\n  b.ls trap\n  ret\ntrap:\n  brk #1"}, true)
	// Strengthened: the machine traps at a == 4 where Oak returns (the
	// first direction, as before).
	if v := verifyCase(t, decl, oak, "  bind x0 = a\n  cmp x0, #4\n  b.ls trap\n  ret\ntrap:\n  brk #1"); v.Kind == VerdictProven {
		t.Errorf("strengthened assert: proven: %s", v.Message)
	}
	requireProven(t, twoWayCase{"kept assert", decl, oak, "  bind x0 = a\n  cmp x0, #3\n  b.ls trap\n  ret\ntrap:\n  brk #1"})
}

// A division without its zero check: `udiv` yields zero where Oak traps.
func TestTwoWayTrapDomainDroppedDivisorCheck(t *testing.T) {
	decl := "f: (a, b: u64) -> u64"
	requireRefused(t, twoWayCase{"dropped zero check", decl, "a / b", "  bind x0 = a\n  bind x1 = b\n  udiv x0, x0, x1\n  ret"}, true)
	requireProven(t, twoWayCase{"kept zero check", decl, "a / b", "  bind x0 = a\n  bind x1 = b\n  cbz x1, trap\n  udiv x0, x0, x1\n  ret\ntrap:\n  brk #1"})
	requireRefused(t, twoWayCase{"dropped zero check of a remainder", decl, "a % b", "  bind x0 = a\n  bind x1 = b\n  clobber x9\n  udiv x9, x0, x1\n  msub x0, x9, x1, x0\n  ret"}, true)
}

// A caller that fabricates a longer ABI length for a table argument: the
// callee, taken at its Oak body, checks the index against the length it
// was given, so the machine reads past the table where Oak traps.
func TestTwoWayTrapDomainFabricatedTableLength(t *testing.T) {
	tables := map[string]Table{"data_T": {Size: 16, Elem: 4}}
	for _, length := range []int{5, 100} {
		v := verifyViewArgumentCall(t, "read: (v: []u32, i: u32) -> u32 = v[i]", length, tables)
		if v.Kind == VerdictProven {
			t.Errorf("ABI length %d over a 4-element table: proven: %s", length, v.Message)
		}
	}
	if v := verifyViewArgumentCall(t, "read: (v: []u32, i: u32) -> u32 = v[i]", 4, tables); v.Kind != VerdictProven {
		t.Errorf("the table's own length: got %s: %s", v.Kind, v.Message)
	}
}
