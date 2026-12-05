package asm

import (
	"strings"
	"testing"
)

// A unit whose two sides trap on different inputs was witness-checked,
// and built, where the difference lay off the grid of small non-negative
// values: the trap witnesses ran the grid alone, and the input the
// refuted trap obligation named was only printed
// (docs/spec/94-assembler.md §9, "The inputs of a trap witness"). Each
// of these differs on one input or on the negative ones, and is a
// mismatch.
func TestTrapWitnessRunsTheNamedInputAndTheEdges(t *testing.T) {
	cases := []struct{ name, sig, body, asm, want string }{
		{"the machine traps at the minimum", "pick: (a: i32) -> i32", "a",
			"  bind w0 = a\n  clobber x9\n  mov w9, #0x80000000\n  cmp w0, w9\n  b.eq trap\n  ret\ntrap:\n  brk #1",
			"the machine traps where Oak yields"},
		{"the machine traps at a constant of its own", "pick: (a: i32) -> i32", "a",
			"  bind w0 = a\n  cmn w0, #4\n  b.eq trap\n  ret\ntrap:\n  brk #1",
			"the machine traps where Oak yields"},
		{"the machine traps at a constant off the grid", "pick: (a: u32) -> u32", "a",
			"  bind w0 = a\n  cmp w0, #1000\n  b.eq trap\n  ret\ntrap:\n  brk #1",
			"the machine traps where Oak yields"},
		{"the machine traps on a negative", "pick: (a: i32) -> i32", "a",
			"  bind w0 = a\n  tbnz w0, #31, trap\n  ret\ntrap:\n  brk #1",
			"the machine traps where Oak yields"},
		{"Oak traps at a negative constant", "pick: (a: i32) -> i32", "{\n  assert(a != i32(0) - i32(4))\n  a\n}",
			"  bind w0 = a\n  ret",
			"Oak traps where the machine yields"},
		{"Oak traps at a constant off the grid", "pick: (a: u32) -> u32", "{\n  assert(a != u32(1000))\n  a\n}",
			"  bind w0 = a\n  ret",
			"Oak traps where the machine yields"},
	}
	for _, c := range cases {
		v := verifyCase(t, c.sig, c.body, c.asm)
		if v.Kind != VerdictMismatch || !strings.Contains(v.Message, c.want) {
			t.Errorf("%s: want a mismatch (%s), got %s: %s", c.name, c.want, v.Kind, v.Message)
		}
	}
	// The same guards on both sides stay proven: the wider inputs refute
	// only a difference.
	for _, c := range []struct{ name, sig, body, asm string }{
		{"both trap at the constant", "pick: (a: u32) -> u32", "{\n  assert(a != u32(1000))\n  a\n}",
			"  bind w0 = a\n  cmp w0, #1000\n  b.eq trap\n  ret\ntrap:\n  brk #1"},
		{"both trap on a negative", "pick: (a: i32) -> i32", "{\n  assert(a >= i32(0))\n  a\n}",
			"  bind w0 = a\n  tbnz w0, #31, trap\n  ret\ntrap:\n  brk #1"},
	} {
		if v := verifyCase(t, c.sig, c.body, c.asm); v.Kind != VerdictProven {
			t.Errorf("%s: want proven, got %s: %s", c.name, v.Kind, v.Message)
		}
	}
}

// The named input is laid over an input of the grid and comes first; the
// grid follows whole; the edges come one value across the parameters at
// a time, so a count of runs reaches every parameter's type edges before
// any constant.
func TestTrapWitnessInputsOrder(t *testing.T) {
	spec, err := parseSignatureWithBody(`f: (a: i8, n: u32, bytes: []u8) -> u32 = {
  a == (3 - 7) ? n | (n > 1000 ? u32(1) | u32(0))
}`)
	if err != nil {
		t.Fatal(err)
	}
	fn := &Function{}
	grid := loopWitnessInputs(fn, spec)
	named := map[string]uint64{"a": 0xfc, "bytes[3]": 9, "elsewhere": 1}
	inputs, gridFrom, edgesFrom, contentsFrom := trapWitnessInputs(fn, spec, named)
	if gridFrom != 1 || edgesFrom != 1+len(grid) {
		t.Fatalf("parts at %d and %d, with a grid of %d", gridFrom, edgesFrom, len(grid))
	}
	first := inputs[0]
	if first["a"] != 0xfc || first["n"] != grid[0]["n"] || len(first) != len(grid[0]) {
		t.Errorf("the named input is %v over %v", first, grid[0])
	}
	if _, carried := first["elsewhere"]; carried {
		t.Error("the named input carries a name the grid does not bind")
	}
	edges := inputs[edgesFrom:contentsFrom]
	if len(edges) != len(loopWitnessEdgeInputs(fn, spec, grid)) {
		t.Fatalf("%d edges, the loop witness has %d", len(edges), len(loopWitnessEdgeInputs(fn, spec, grid)))
	}
	// The first eight: both parameters' four type edges.
	wantA := map[uint64]bool{0xff: true, 0xfe: true, 0x7f: true, 0x80: true}
	wantN := map[uint64]bool{0xffffffff: true, 0xfffffffe: true, 0x7fffffff: true, 0x80000000: true}
	for _, env := range edges[:8] {
		delete(wantA, env["a"])
		delete(wantN, env["n"])
	}
	if len(wantA) != 0 || len(wantN) != 0 {
		t.Errorf("the first eight edges leave out %v of the i8 and %v of the u32", wantA, wantN)
	}
	// No named input: the grid is first.
	if _, gridFrom, _, _ := trapWitnessInputs(fn, spec, nil); gridFrom != 0 {
		t.Errorf("without a named input the grid starts at %d", gridFrom)
	}
	if _, gridFrom, _, _ := trapWitnessInputs(fn, spec, map[string]uint64{"elsewhere": 1}); gridFrom != 0 {
		t.Errorf("a named input that binds nothing of the grid's is run")
	}
}
