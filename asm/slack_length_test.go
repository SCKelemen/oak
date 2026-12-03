package asm

import (
	"strings"
	"testing"
)

// The slack idiom over a derived span (docs/spec/94-assembler.md §9, "A
// slack fact names a live length"). The lane compares a subslice's count
// in a scratch register, the derived span's primary length register,
// copies it to the span's home, and writes `sub wT, wL, #4` to the freed
// scratch register. The fact is stated against a length register that
// survives the write, so the sixteen bytes are admitted; every body here
// that breaks the chain between the length and the access is refused.
func TestSlackFactOverADerivedSpan(t *testing.T) {
	const decl = "f: (v: []u32, i: u32) -> u32"
	// The derived span at x13: start w10 = 1, count w11 = 6, both guarded
	// against len(v); the count copied to w14 and w15.
	const derive = "  bind x0, w1 = v\n  bind w2 = i\n  clobber x9, x10, x11, x12, x13, x14, x15, v0\n" +
		"  movz w10, #1\n  movz w11, #6\n  cmp w10, w1\n  b.hi trap\n  sub w12, w1, w10\n  cmp w11, w12\n  b.hi trap\n" +
		"  add x13, x0, w10, uxtw #2\n  mov w14, w11\n  mov w15, w11\n"
	const access = "  add x9, x13, w2, uxtw #2\n  ldr q0, [x9]\n"
	const tail = "  mov w0, v0.s[1]\n  ret\ntrap:\n  brk #1"
	cases := []struct {
		name, body string
		admitted   bool
	}{
		{"the lane's form: the difference written to the primary",
			derive + "  cmp w14, #4\n  b.lo trap\n  sub w11, w14, #4\n  cmp w2, w11\n  b.hi trap\n" + access + tail, true},
		{"the difference written to a register that holds no length",
			derive + "  cmp w14, #4\n  b.lo trap\n  sub w12, w14, #4\n  cmp w2, w12\n  b.hi trap\n" + access + tail, true},
		{"the difference overwritten before the compare",
			derive + "  cmp w14, #4\n  b.lo trap\n  sub w11, w14, #4\n  movz w11, #100\n  cmp w2, w11\n  b.hi trap\n" + access + tail, false},
		{"the difference overwritten after the compare is still a guard on the index",
			derive + "  cmp w14, #4\n  b.lo trap\n  sub w11, w14, #4\n  cmp w2, w11\n  b.hi trap\n  movz w11, #100\n" + access + tail, true},
		{"the index overwritten after the compare",
			derive + "  cmp w14, #4\n  b.lo trap\n  sub w11, w14, #4\n  cmp w2, w11\n  b.hi trap\n  movz w2, #100\n" + access + tail, false},
		{"the source of the difference written before it: it holds no length",
			derive + "  cmp w14, #4\n  b.lo trap\n  movz w14, #3\n  sub w11, w14, #4\n  cmp w2, w11\n  b.hi trap\n" + access + tail, false},
		{"every length register written before the difference",
			derive + "  cmp w14, #4\n  b.lo trap\n  movz w14, #3\n  movz w15, #3\n  sub w11, w11, #4\n  cmp w2, w11\n  b.hi trap\n" + access + tail, false},
		{"no compare of the length with four: the constant count is the proof",
			derive + "  sub w11, w14, #4\n  cmp w2, w11\n  b.hi trap\n" + access + tail, true},
		{"a count of three: fewer elements than the lanes",
			strings.Replace(derive, "movz w11, #6", "movz w11, #3", 1) + "  sub w11, w14, #4\n  cmp w2, w11\n  b.hi trap\n" + access + tail, false},
		{"the difference of the root's length, the access through the derived span",
			derive + "  cmp w1, #4\n  b.lo trap\n  sub w11, w1, #4\n  cmp w2, w11\n  b.hi trap\n" + access + tail, false},
		{"the difference of the derived span's length, the access through the root",
			derive + "  cmp w14, #4\n  b.lo trap\n  sub w11, w14, #4\n  cmp w2, w11\n  b.hi trap\n  add x9, x0, w2, uxtw #2\n  ldr q0, [x9]\n" + tail, false},
		{"the difference overwritten on one path of a join",
			derive + "  cmp w14, #4\n  b.lo trap\n  sub w11, w14, #4\n  cbz w2, join\n  movz w11, #100\njoin:\n  cmp w2, w11\n  b.hi trap\n" + access + tail, false},
		{"the index overwritten on one path of a join",
			derive + "  cmp w14, #4\n  b.lo trap\n  sub w11, w14, #4\n  cmp w2, w11\n  b.hi trap\n  cbz w2, join\n  movz w2, #100\njoin:\n" + access + tail, false},
		{"the length registers differ on the paths of a join, the difference after it",
			derive + "  cbz w2, other\n  movz w11, #0\n  b join\nother:\n  movz w11, #0\n  movz w14, #0\njoin:\n  cmp w15, #4\n  b.lo trap\n  sub w11, w15, #4\n  cmp w2, w11\n  b.hi trap\n" + access + tail, true},
		{"a length register written on one path, the difference taken from it after the join",
			derive + "  cbz w2, join\n  movz w14, #9\njoin:\n  cmp w14, #4\n  b.lo trap\n  sub w11, w14, #4\n  cmp w2, w11\n  b.hi trap\n" + access + tail, false},
		// Two counts guarded for one subslice: the span's length is one of
		// them, and a proof against the larger does not cover a difference
		// of the smaller, which wraps.
		{"two counts: four elements proven of the larger, the difference of the smaller",
			strings.Replace(strings.Replace(derive, "x15, v0", "x15, x16, v0", 1), "  add x13,", "  movz w16, #2\n  cmp w16, w12\n  b.hi trap\n  add x13,", 1) +
				"  cmp w11, #4\n  b.lo trap\n  sub w9, w16, #4\n  cmp w2, w9\n  b.hi trap\n" + access + tail, false},
		{"two counts: four elements proven of the larger, the difference of the smaller, which is the primary",
			strings.Replace(strings.Replace(strings.Replace(derive, "x15, v0", "x15, x16, v0", 1), "movz w11, #6", "movz w11, #2", 1), "  add x13,", "  movz w16, #6\n  cmp w16, w12\n  b.hi trap\n  add x13,", 1) +
				"  cmp w16, #4\n  b.lo trap\n  sub w9, w11, #4\n  cmp w2, w9\n  b.hi trap\n" + access + tail, false},
	}
	signature, err := parseSignature(decl)
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range cases {
		unit, errs := ParseUnit("f.arm64.oakasm", decl+" = {\n"+tc.body+"\n}\n")
		if len(errs) != 0 {
			t.Fatalf("%s: parse: %v", tc.name, errs)
		}
		findings := Check(unit.Functions[0], signature, nil)
		if tc.admitted && len(findings) != 0 {
			t.Errorf("%s: refused: %s", tc.name, strings.Join(findings, "; "))
		}
		if !tc.admitted && len(findings) == 0 {
			t.Errorf("%s: admitted", tc.name)
		}
	}
}
