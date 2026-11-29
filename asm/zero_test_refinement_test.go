package asm

import "testing"

func TestZeroBranchPreservesUpperWord(t *testing.T) {
	w := Register{Class: ClassW, Num: 0}
	x := Register{Class: ClassX, Num: 0}
	for _, op := range []string{"cbz", "cbnz"} {
		for _, low := range []uint64{0, 1} {
			input := uint64(0xfeedbeef00000000) | low
			state := &symbolicState{arch: ArchArm64, regs: map[int]*term{0: constTerm(input, 64)}}
			bindZeroTest(Instruction{Mnemonic: op, Operands: []Operand{w}}, state, (op == "cbz") == (low == 0))
			if got, _ := state.read(x); got.eval(nil) != input {
				t.Fatalf("%s on %#x left X0 = %#x", op, input, got.eval(nil))
			}
		}
	}
}
