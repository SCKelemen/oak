package nativegen

import (
	"testing"

	"github.com/SCKelemen/oak/asm"
)

func TestCompareZeroBranch(t *testing.T) {
	for _, test := range []struct {
		name     string
		left     asm.Operand
		right    asm.Operand
		code     string
		mnemonic string
		ok       bool
	}{
		{"w unsigned less or equal zero", wr(1), asm.Immediate{}, "ls", "cbz", true},
		{"x unsigned greater zero", xr(2), asm.Immediate{}, "hi", "cbnz", true},
		{"signed greater zero", wr(1), asm.Immediate{}, "gt", "", false},
		{"signed less or equal zero", xr(1), asm.Immediate{}, "le", "", false},
		{"zero equality uses flags", wr(1), asm.Immediate{}, "eq", "", false},
		{"zero inequality uses flags", xr(1), asm.Immediate{}, "ne", "", false},
		{"always true unsigned order", wr(1), asm.Immediate{}, "hs", "", false},
		{"w lo", wr(1), asm.Immediate{Value: 1}, "lo", "cbz", true},
		{"x hs", xr(2), asm.Immediate{Value: 1}, "hs", "cbnz", true},
		{"signed", wr(1), asm.Immediate{Value: 1}, "lt", "", false},
		{"other immediate", wr(1), asm.Immediate{Value: 2}, "lo", "", false},
		{"shifted immediate", wr(1), asm.Immediate{Value: 1, Shift: 12}, "lo", "", false},
		{"zero register", wr(31), asm.Immediate{Value: 1}, "lo", "", false},
		{"non-register left", asm.Immediate{Value: 0}, asm.Immediate{Value: 1}, "lo", "", false},
	} {
		t.Run(test.name, func(t *testing.T) {
			mnemonic, register, ok := compareZeroBranch(test.left, test.right, test.code, true)
			if ok != test.ok || mnemonic != test.mnemonic {
				t.Fatalf("compareZeroBranch = (%q, %#v, %v), want mnemonic %q, ok %v",
					mnemonic, register, ok, test.mnemonic, test.ok)
			}
			if imm := test.right.(asm.Immediate); imm.Value == 0 {
				if _, _, selected := compareZeroBranch(test.left, test.right, test.code, false); selected {
					t.Fatal("ARM64-only zero comparison selected in translated RV lane")
				}
			}
			if ok && register != test.left {
				t.Fatalf("tested register = %#v, want %#v", register, test.left)
			}
		})
	}
}
