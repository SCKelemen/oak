package asm

import (
	"fmt"
	"testing"
)

// The only nonzero source result is outside the initial witness sample.
// A register count of all ones selects a shift of 63 on AArch64.
func TestVerifyRegisterShiftProjection(t *testing.T) {
	const decl = "shift_pair: (x: u64) -> u64"
	const body = `  bind x0 = x
  clobber x9
  cmp x0, #1240
  csel x0, x0, xzr, eq
  mov x9, #-1
  lsl x0, x0, x9
  %s x0, x0, x9
  ret`
	for _, mnemonic := range []string{"lsr", "asr"} {
		verdict := verifyCase(t, decl, "x == u64(1240) ? x | u64(0)", fmt.Sprintf(body, mnemonic))
		if verdict.Kind != VerdictMismatch {
			t.Errorf("%s: got %v (%s), want a counterexample", mnemonic, verdict.Kind, verdict.Message)
		}
	}
}

// For either right shift the low bit of x is all that survives the pair.
func TestWordLevelLargeShiftHypothesis(t *testing.T) {
	x := paramTerm("x", 64)
	count := constTerm(^uint64(0), 64)
	for _, op := range []string{"shr", "sar"} {
		folded := binaryTerm(op, binaryTerm("shl", x, count), count)
		foldedNonzero := truncate(cmpTerm("ne", folded, constTerm(0, 64)), 1)
		xZero := truncate(cmpTerm("eq", x, constTerm(0, 64)), 1)
		claim := binaryTerm("or", foldedNonzero, xZero)
		env := map[string]uint64{"x": 2}
		if claim.eval(env) != 0 {
			t.Fatalf("expected a false input at x=2 for %s", op)
		}
		simplified := propagateHypotheses(claim)
		if simplified.eval(env) != 0 || holdsWordLevel(simplified) {
			t.Errorf("%s: lost x=2 counterexample: %s simplified to %s", op, claim, simplified)
		}
	}
}

func TestWordLevelCheckedLargeShiftStillTraps(t *testing.T) {
	const source = `
law: theorem (x: u64) { (((x << (x - x + u64(18446744073709551615))) >> (x - x + u64(18446744073709551615))) != u64(0)) || x == u64(0) }
main: (): i32 = 0
`
	requireRefutedNotWordLevel(t, source, true, "law")
}

func TestLowProjectionOfShiftPair(t *testing.T) {
	x := paramTerm("x", 64)
	for _, op := range []string{"shr", "sar"} {
		for _, shift := range []uint64{0, 1, 31, 32, 63} {
			k := constTerm(shift, 64)
			pair := binaryTerm(op, binaryTerm("shl", x, k), k)
			kept := 64 - int(shift)
			if !termsEquivalent(pair, x, kept) {
				t.Errorf("%s by %d: expected the low %d bits to agree", op, shift, kept)
			}
			if kept < 64 && termsEquivalent(pair, x, kept+1) {
				t.Errorf("%s by %d: incorrectly keeps discarded bit %d", op, shift, kept)
			}
		}
	}
}
