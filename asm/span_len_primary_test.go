package asm

import "testing"

// A span's primary length register names a register that holds the length
// (spanFact.dropLen; docs/spec/94-assembler.md §9, "The primary length
// register"). A base and its copy describe one span and share the set of
// its length registers, and a write to the primary left the copy's primary
// naming the written register, on whichever of the two the walk over the
// facts met second. A slack guard read through that fact (`sub wT, wL, #K`)
// was then recorded against the written register, which here holds the
// other span's length: the lanes of b were admitted under a guard over the
// length of a. Every check of the body must refuse the load.
func TestCheckerSlackGuardNamesALengthRegister(t *testing.T) {
	decl := "mix: (a: []f32, b: []f32, i: u32) -> u32"
	body := "  bind x0, w1 = a\n  bind x2, w3 = b\n  bind w4 = i\n  clobber x1, x9, x11, x12, x13, v1\n" +
		"  mov x12, x0\n  mov w13, w1\n  cmp w3, #4\n  b.lo trap\n  mov w1, w3\n" +
		"  sub w9, w13, #4\n  cmp w4, w9\n  b.hi trap\n  add x11, x2, w4, uxtw #2\n  ldr q1, [x11]\n  mov w0, v1.s[1]\n  ret\ntrap:\n  brk #1"
	unit, errs := ParseUnit("mix.oakasm", decl+" = {\n"+body+"\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	sig, _ := parseSignature(decl)
	admitted := 0
	const checks = 400
	for range checks {
		if len(Check(unit.Functions[0], sig, nil)) == 0 {
			admitted++
		}
	}
	if admitted != 0 {
		t.Fatalf("%d of %d checks admitted a load through b guarded against the length of a", admitted, checks)
	}
}
