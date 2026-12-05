package asm

import (
	"strings"
	"testing"
)

// A record parameter's integer leaves were the grid's: small and never
// negative, whatever their types. The edge inputs now hold, for each such
// leaf at its own width, the edges of its type and the first constants of
// the body; a Bool leaf and a tag stay as the grid has them
// (docs/spec/94-assembler.md §9, "The leaves of a record on a witness").
func TestWitnessEdgesHoldARecordsLeaves(t *testing.T) {
	spec, err := parseSignatureWithBody(`f: (p: Pair, n: u32) -> u32 = {
  k: u32 = 0
  i: u32 = 0
  while i < n {
    k = k + (p.x == (3 - 7) ? u32(1) | u32(0))
    i = i + 1
  }
  k
}`)
	if err != nil {
		t.Fatal(err)
	}
	fn := &Function{Composites: map[string]Composite{"Pair": {Size: 12, Fields: []CompositeField{
		{Name: "x", Offset: 0, Size: 1, Scalar: "i8"},
		{Name: "on", Offset: 4, Size: 4, Scalar: "Bool"},
		{Name: "w", Offset: 8, Size: 4, Scalar: "u32"},
	}}}}
	grid := loopWitnessInputs(fn, spec)
	if _, inGrid := grid[0]["p.x"]; !inGrid {
		t.Fatalf("the grid does not bind the leaf p.x: %v", grid[0])
	}
	held := map[string]map[uint64]bool{"p.x": {}, "p.w": {}}
	for _, env := range loopWitnessEdgeInputs(fn, spec, grid) {
		for name := range held {
			held[name][env[name]] = true
		}
		// The grid's value: a small number, of which the leaf is the low
		// bit (the leaf is one bit wide).
		if env["p.on"] > 81 {
			t.Errorf("an edge input sets the Bool leaf to %d", env["p.on"])
		}
		if env["p.x"] > 0xff {
			t.Errorf("an edge input holds %d for the i8 leaf", env["p.x"])
		}
	}
	for _, want := range []uint64{0xff, 0xfe, 0x80, 0x7f, 0xfc} {
		if !held["p.x"][want] {
			t.Errorf("no edge input holds %#x for the i8 leaf", want)
		}
	}
	for _, want := range []uint64{0xffffffff, 0x80000000, 0x7fffffff} {
		if !held["p.w"][want] {
			t.Errorf("no edge input holds %d for the u32 leaf", want)
		}
	}
}

// A trap witness of a body without a loop read the fixed memory alone,
// where two spans are equal nowhere but by chance: a machine text that
// also traps where the first bytes of two spans are equal was
// witness-checked, the input the refuted obligation names carrying no
// element. It is a mismatch on the memory in which every span holds the
// same contents.
func TestTrapWitnessRunsOtherMemories(t *testing.T) {
	decl := "mix: (a: []u8, b: []u8) -> u8"
	body := "a[0] ^ b[0]"
	machine := func(extra string) string {
		return "  bind x0, w1 = a\n  bind x2, w3 = b\n  clobber x9, x10\n  cbz w1, trap\n  ldrb w9, [x0]\n  cbz w3, trap\n  ldrb w10, [x2]\n" + extra + "  eor w0, w9, w10\n  ret\ntrap:\n  brk #1"
	}
	if v := verifyCase(t, decl, body, machine("")); v.Kind != VerdictProven {
		t.Fatalf("the two reads and the xor: %s: %s", v.Kind, v.Message)
	}
	v := verifyCase(t, decl, body, machine("  cmp w9, w10\n  b.eq trap\n"))
	if v.Kind != VerdictMismatch || !strings.Contains(v.Message, "the machine traps where Oak yields") {
		t.Fatalf("a trap on equal first bytes must be a mismatch, got %s: %s", v.Kind, v.Message)
	}
}
