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

// A zero test binds a one-bit value on both edges and leaves a wider value
// as it is (bindZeroTest; docs/spec/94-assembler.md, "A zero test binds
// one-bit values only"): bound to zero on one edge, the wider value would
// be two terms over the paths that follow, where the Oak body reads one
// name.
func TestZeroBranchBindsOneBitValuesOnly(t *testing.T) {
	w := Register{Class: ClassW, Num: 0}
	x := Register{Class: ClassX, Num: 0}
	wide := paramTerm("n", 32)
	bit := cmpTerm("eq", paramTerm("a", 32), paramTerm("b", 32))
	for _, c := range []struct {
		name   string
		value  *term
		reg    Register
		op     string
		taken  bool
		want   *term
		wantOf Register
	}{
		{"wide, zero edge of cbz", wide, w, "cbz", true, wide, w},
		{"wide, nonzero edge of cbz", wide, w, "cbz", false, wide, w},
		{"wide, zero edge of cbnz", wide, w, "cbnz", false, wide, w},
		{"wide in x, zero edge", paramTerm("p", 64), x, "cbz", true, paramTerm("p", 64), x},
		{"one bit, zero edge", bit, w, "cbz", true, constTerm(0, 32), w},
		{"one bit, nonzero edge", bit, w, "cbz", false, constTerm(1, 32), w},
		{"one bit, nonzero edge of cbnz", bit, w, "cbnz", true, constTerm(1, 32), w},
	} {
		state := &symbolicState{arch: ArchArm64, regs: map[int]*term{}}
		state.write(c.reg, c.value)
		before, _ := state.read(c.wantOf)
		bindZeroTest(Instruction{Mnemonic: c.op, Operands: []Operand{c.reg}}, state, c.taken)
		got, ok := state.read(c.wantOf)
		if !ok {
			t.Fatalf("%s: the register is unbound", c.name)
		}
		if c.want == c.value {
			// A wider value: the register holds the term it held.
			if !equalTerms(got, before) {
				t.Errorf("%s: the register holds %s, want %s", c.name, got, before)
			}
			continue
		}
		// A one-bit value: the register is the constant on every input.
		for _, env := range []map[string]uint64{{"a": 0, "b": 0}, {"a": 0, "b": 1}, {"a": 7, "b": 7}, {"a": 1 << 31, "b": 3}} {
			if value := got.eval(env); value != c.want.value {
				t.Errorf("%s: the register holds %s, which is %d on %v, want %d", c.name, got, value, env, c.want.value)
			}
		}
	}
}
