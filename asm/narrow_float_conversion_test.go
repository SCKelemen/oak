package asm

import (
	"strings"
	"testing"
)

// A float converted to an 8- or 16-bit integer is the 32-bit conversion
// and then a clamp to the target's range (the saturating rows), or a trap
// outside the range and then the low bits (the trunc rows): floatToInteger
// and truncRangeTrap on the Oak side, `fcvtz*`, `cmp`, `csel` and an
// extension on the machine side (docs/spec/94-assembler.md §9, "A float
// converted to a narrow integer"). The Oak side declined these, so every
// such body was trusted. The first body of each case is what the lane
// emits and is proven. The others each differ from it in one place and
// must not be.
func TestVerifyNarrowFloatConversion(t *testing.T) {
	lines := func(l ...string) string { return strings.Join(l, "\n") }
	type wrong struct{ name, machine string }
	cases := []struct {
		name, decl, oak, machine string
		wrong                    []wrong
	}{
		{"u8 saturating", "f: (x: f64) -> u8", "u8_saturating_f64(x)",
			lines("  bind d0 = x", "  clobber x9, x10", "  fcvtzu w9, d0", "  movz w10, #255", "  cmp w9, w10", "  csel w9, w10, w9, hi", "  and w0, w9, #255", "  ret"),
			[]wrong{
				{"no clamp", lines("  bind d0 = x", "  clobber x9", "  fcvtzu w9, d0", "  and w0, w9, #255", "  ret")},
				{"clamp at 254", lines("  bind d0 = x", "  clobber x9, x10", "  fcvtzu w9, d0", "  movz w10, #254", "  cmp w9, w10", "  csel w9, w10, w9, hi", "  and w0, w9, #255", "  ret")},
				{"signed conversion", lines("  bind d0 = x", "  clobber x9, x10", "  fcvtzs w9, d0", "  movz w10, #255", "  cmp w9, w10", "  csel w9, w10, w9, hi", "  and w0, w9, #255", "  ret")},
				{"clamp below", lines("  bind d0 = x", "  clobber x9, x10", "  fcvtzu w9, d0", "  movz w10, #255", "  cmp w9, w10", "  csel w9, w10, w9, lo", "  and w0, w9, #255", "  ret")},
			}},
		{"i8 saturating", "f: (x: f64) -> i8", "i8_saturating_f64(x)",
			lines("  bind d0 = x", "  clobber x9, x10", "  fcvtzs w9, d0", "  movz w10, #127", "  cmp w9, w10", "  csel w9, w10, w9, gt", "  movz w10, #65408", "  movk w10, #65535, lsl #16", "  cmp w9, w10", "  csel w9, w10, w9, lt", "  sxtb w0, w9", "  ret"),
			[]wrong{
				{"no lower clamp", lines("  bind d0 = x", "  clobber x9, x10", "  fcvtzs w9, d0", "  movz w10, #127", "  cmp w9, w10", "  csel w9, w10, w9, gt", "  sxtb w0, w9", "  ret")},
				{"lower clamp at -127", lines("  bind d0 = x", "  clobber x9, x10", "  fcvtzs w9, d0", "  movz w10, #127", "  cmp w9, w10", "  csel w9, w10, w9, gt", "  movz w10, #65409", "  movk w10, #65535, lsl #16", "  cmp w9, w10", "  csel w9, w10, w9, lt", "  sxtb w0, w9", "  ret")},
				{"unsigned compares", lines("  bind d0 = x", "  clobber x9, x10", "  fcvtzs w9, d0", "  movz w10, #127", "  cmp w9, w10", "  csel w9, w10, w9, hi", "  movz w10, #65408", "  movk w10, #65535, lsl #16", "  cmp w9, w10", "  csel w9, w10, w9, lo", "  sxtb w0, w9", "  ret")},
				{"unsigned conversion", lines("  bind d0 = x", "  clobber x9, x10", "  fcvtzu w9, d0", "  movz w10, #127", "  cmp w9, w10", "  csel w9, w10, w9, gt", "  movz w10, #65408", "  movk w10, #65535, lsl #16", "  cmp w9, w10", "  csel w9, w10, w9, lt", "  sxtb w0, w9", "  ret")},
			}},
		{"u16 saturating from f32", "f: (x: f32) -> u16", "u16_saturating_f32(x)",
			lines("  bind s0 = x", "  clobber x9, x10", "  fcvtzu w9, s0", "  movz w10, #65535", "  cmp w9, w10", "  csel w9, w10, w9, hi", "  and w0, w9, #65535", "  ret"),
			[]wrong{
				{"no clamp", lines("  bind s0 = x", "  clobber x9", "  fcvtzu w9, s0", "  and w0, w9, #65535", "  ret")},
				{"byte mask", lines("  bind s0 = x", "  clobber x9, x10", "  fcvtzu w9, s0", "  movz w10, #65535", "  cmp w9, w10", "  csel w9, w10, w9, hi", "  and w0, w9, #255", "  ret")},
			}},
		{"u16 trunc from f32", "f: (x: f32) -> u16", "u16_trunc_f32(x)",
			// -1.0 < x < 65536.0, then the low bits.
			lines("  bind s0 = x", "  clobber x9, x10, s17", "  movz w10, #49024, lsl #16", "  fmov s17, w10", "  fcmp s0, s17", "  b.le trap", "  movz w10, #18304, lsl #16", "  fmov s17, w10", "  fcmp s0, s17", "  b.ge trap", "  fcvtzu w9, s0", "  and w0, w9, #65535", "  ret") + trapEpilogue,
			[]wrong{
				{"no range check", lines("  bind s0 = x", "  clobber x9", "  fcvtzu w9, s0", "  and w0, w9, #65535", "  ret")},
				{"no upper check", lines("  bind s0 = x", "  clobber x9, x10, s17", "  movz w10, #49024, lsl #16", "  fmov s17, w10", "  fcmp s0, s17", "  b.le trap", "  fcvtzu w9, s0", "  and w0, w9, #65535", "  ret") + trapEpilogue},
				{"clamps where Oak traps", lines("  bind s0 = x", "  clobber x9, x10", "  fcvtzu w9, s0", "  movz w10, #65535", "  cmp w9, w10", "  csel w9, w10, w9, hi", "  and w0, w9, #65535", "  ret")},
			}},
	}
	for _, tc := range cases {
		if v := verifyCase(t, tc.decl, tc.oak, tc.machine); v.Kind != VerdictProven {
			t.Errorf("%s: the lane's body: want proven, got %s: %s", tc.name, v.Kind, v.Message)
		}
		for _, w := range tc.wrong {
			// A wrong value is a mismatch with its input. A dropped range
			// check yields the same value wherever Oak yields one, so it
			// is not a mismatch of values: it is never proven, and the
			// verdict says the trap domain is not (as for the 32-bit
			// conversion, TestTwoWayTrapDomainConversionGuard).
			v := verifyCase(t, tc.decl, tc.oak, w.machine)
			dropsACheck := strings.HasPrefix(w.name, "no ") && strings.Contains(w.name, "check")
			switch {
			case v.Kind == VerdictProven:
				t.Errorf("%s, %s: proven: %s", tc.name, w.name, v.Message)
			case dropsACheck && v.Kind == VerdictMismatch && strings.Contains(v.Message, "Oak traps where the machine yields"):
				// The refuted obligation named an input and the run there
				// parted the sides (trapWitnessInputs).
			case dropsACheck && !strings.Contains(v.Message, "the Oak trap-domain obligation is not proven"):
				t.Errorf("%s, %s: want a verdict that says the trap domain is not proven, got %s: %s", tc.name, w.name, v.Kind, v.Message)
			case !dropsACheck && v.Kind != VerdictMismatch:
				t.Errorf("%s, %s: want a mismatch, got %s: %s", tc.name, w.name, v.Kind, v.Message)
			}
		}
	}
}
