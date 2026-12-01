package nativegen

import (
	"testing"

	"github.com/SCKelemen/oak/asm"
)

// Exercise the plain ARM64 emitter before candidate selection. Both unsigned
// and signed orderings are checked against the Oak expression for every input.
func TestRegisterMinMax(t *testing.T) {
	for _, test := range []struct {
		name, source string
		wantSelects  int
	}{
		{"unsigned_max", "pick: (a: u32, b: u32): u32 = a < b ? { b } | { a }", 1},
		{"signed_min", "pick: (a: i64, b: i64): i64 = a >= b ? { b } | { a }", 1},
		{"narrow_local", "pick: (a: i8, b: i8): i8 { n: i8 = a <= b ? { a } | { b }; n }", 1},
		{"unsigned_byte", "pick: (a: u8, b: u8): u8 = a >= b ? { a } | { b }", 1},
		{"unsigned_half", "pick: (a: u16, b: u16): u16 = a < b ? { a } | { b }", 1},
		{"signed_half", "pick: (a: i16, b: i16): i16 = a > b ? { b } | { a }", 1},
		{"unbraced", "pick: (a: u64, b: u64): u64 = a > b ? a | b", 1},
		{"unrelated_register", "pick: (a: u32, b: u32, c: u32): u32 = a < b ? { c } | { a }", 0},
		{"branch_with_work", "pick: (a: u32, b: u32): u32 { x: u32 = b; a < x ? { x = x + u32(1); x } | { a } }", 0},
	} {
		t.Run(test.name, func(t *testing.T) {
			fn, functions, _, checker := checkedFillFunction(t, test.source, "pick")
			body, err := CompileFor(Lane{Arch: asm.ArchArm64}, fn, functions, nil, nil, nil, checker)
			if err != nil {
				t.Fatal(err)
			}
			got := 0
			for _, item := range body.Items {
				if ins, ok := item.(asm.Instruction); ok && ins.Mnemonic == "csel" {
					got++
				}
			}
			if got != test.wantSelects {
				t.Fatalf("got %d selects, want %d\n%s", got, test.wantSelects, Describe(body))
			}
			if ValueSelects(body) != 0 {
				t.Fatal("plain lowering credited the optional value-select transform")
			}
			if v := asm.Verify(body, fn, fn.Body); v.Kind != asm.VerdictProven {
				t.Fatal(v.Message)
			}
		})
	}
}
