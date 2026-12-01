package asm

import "testing"

// The prover evaluates an integer-to-float conversion over constant operands
// with one rounding (docs/spec/20-types.md section 11, `fN_round_iM`), as
// the compiled program and the interpreter do. Through float64 first, a
// 64-bit integer rounded twice on the way to f32, so a term folded to
// 0x5f000000 where the program computes 0x5f000001, and a claim over the
// conversion could be decided false of the program.
func TestFloatEvalRoundsAnIntegerOnce(t *testing.T) {
	negative := ^uint64(1<<62|1<<38|1) + 1 // -(2^62 + 2^38 + 1)
	for _, c := range []struct {
		op          string
		value       uint64
		width, from int
		want        uint64
	}{
		{"ucvtf", 0x8000008000000001, 32, 64, 0x5f000001},
		{"ucvtf", 0x8000008000000000, 32, 64, 0x5f000000},
		{"scvtf", negative, 32, 64, 0xde800001},
		{"ucvtf", 0x8000008000000001, 64, 64, 0x43e0000010000000},
		{"ucvtf", 1<<24 + 1, 32, 32, 0x4b800000},
	} {
		if got := floatEval(c.op, c.width, []uint64{c.value}, []int{c.from}); got != c.want {
			t.Errorf("%s f%d of %#x: %#x, want %#x", c.op, c.width, c.value, got, c.want)
		}
	}
}
