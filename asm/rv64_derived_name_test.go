package asm

import (
	"strings"
	"testing"
)

// A derived span is named by its count register (deriveSpan). Two
// subslices that take their counts through one register must not share
// the name: a guard below the second count says nothing about the first
// span (docs/spec/94-assembler.md §9, "A derived span's name").
func TestRV64CheckDerivedSpanNameIsNotReused(t *testing.T) {
	// first: (v: []u16, start: u32, n: u32, m: u32) -> u16 {
	//   a: []u16 = subslice(v, start, n); b: []u16 = subslice(v, start, m); ... }
	// with the element read through a under the guard 1 < m.
	head := "  bind a0, a1 = v\n  bind a2 = start\n  bind a3 = n\n  bind a4 = m\n  clobber t0, t1, t2, t3, t4\n  frame 96\n  addi sp, sp, -96\n  sd s1, 0(sp)\n  sd s2, 8(sp)\n  sd s3, 16(sp)\n" +
		"  slli t4, a1, 32\n  srli t4, t4, 32\n  mv t0, a2\n  slli t0, t0, 32\n  srli t0, t0, 32\n" +
		"  mv t1, a3\n  slli t1, t1, 32\n  srli t1, t1, 32\n  mv s2, t1\n" +
		"  bltu t4, t0, trap\n  sub t2, t4, t0\n  bltu t2, s2, trap\n  slli t3, t0, 1\n  add s1, a0, t3\n" +
		"  mv t1, a4\n  slli t1, t1, 32\n  srli t1, t1, 32\n  mv s2, t1\n" +
		"  sub t2, t4, t0\n  bltu t2, s2, trap\n  slli t3, t0, 1\n  add s3, a0, t3\n" +
		"  li t0, 1\n  bgeu t0, s2, trap\n  slli t0, t0, 1\n"
	tail := "  lhu a0, 0(t0)\n  ld s1, 0(sp)\n  ld s2, 8(sp)\n  ld s3, 16(sp)\n  addi sp, sp, 96\n  ret\ntrap:\n  ebreak"
	decl := "first: (v: []u16, start: u32, n: u32, m: u32) -> u16"
	sig, err := parseSignature(decl)
	if err != nil {
		t.Fatal(err)
	}
	check := func(through string) []string {
		fn, errs := rv64Unit(t, decl, head+"  add t0, "+through+", t0\n"+tail)
		if len(errs) != 0 {
			t.Fatalf("parse: %v", errs)
		}
		return Check(fn, sig, nil)
	}
	// Through the second span the guard is the span's own: admitted.
	if findings := check("s3"); len(findings) != 0 {
		t.Fatalf("the read through the second span must be admitted: %v", findings)
	}
	// Through the first span the guard is over another count: refused.
	findings := check("s1")
	if len(findings) == 0 {
		t.Fatalf("a read through the first span under the second span's count was admitted")
	}
	if !strings.Contains(findings[0], "memory through") {
		t.Fatalf("unexpected finding: %v", findings)
	}
}
