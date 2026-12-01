package nativegen

import (
	"fmt"
	"testing"

	"github.com/SCKelemen/oak/asm"
)

func TestScaledAddend(t *testing.T) {
	for _, test := range []struct {
		name, typ, expression, mnemonic string
		shift                           int64
	}{
		{"word address", "u32", "base + x * u32(16)", "add", 4},
		{"word subtraction", "i32", "base - i32(4) * x", "sub", 2},
		{"wide subtraction", "u64", "base - x * u64(0x8000000000000000)", "sub", 63},
		{"wide signed", "i64", "base + i64(0x100000000) * x", "add", 32},
		{"compound", "u32", "base + x * (u32(2) + u32(2))", "", 0},
		{"widened wrapped scale", "u32", "base + x * u32(u8(255) + u8(5))", "", 0},
		{"nonpower", "u32", "base + x * u32(6)", "", 0},
		{"narrow", "u16", "base + x * u16(4)", "", 0},
		{"nonconstant scale", "u32", "base + x * base", "", 0},
	} {
		t.Run(test.name, func(t *testing.T) {
			source := fmt.Sprintf("calc: (base: %s, x: %s): %s = %s", test.typ, test.typ, test.typ, test.expression)
			fn, functions, _, tc := checkedFillFunction(t, source, "calc")
			for _, arch := range []string{asm.ArchArm64, asm.ArchRV64} {
				body, err := CompileFor(Lane{Arch: arch}, fn, functions, nil, nil, nil, tc)
				if err != nil {
					t.Fatal(err)
				}
				if got := asm.Verify(body, fn, fn.Body); got.Kind != asm.VerdictProven {
					t.Fatalf("%s: %s\n%s", arch, got.Message, Describe(body))
				}
				scaled := -1
				for at, item := range body.Items {
					ins, ok := item.(asm.Instruction)
					if !ok || (ins.Mnemonic != "add" && ins.Mnemonic != "sub") || len(ins.Operands) != 3 {
						continue
					}
					index, ok := ins.Operands[2].(asm.Shifted)
					if !ok {
						continue
					}
					if arch != asm.ArchArm64 || ins.Mnemonic != test.mnemonic || index.Kind != "lsl" || index.Amount != test.shift {
						t.Fatalf("unexpected scaled operation in %s:\n%s", arch, Describe(body))
					}
					scaled = at
				}
				if arch != asm.ArchArm64 || test.mnemonic == "" {
					continue
				}
				if scaled < 0 {
					t.Fatalf("missing scaled operand:\n%s", Describe(body))
				}
				// A smaller legal shift computes a different stride.
				wrong := body.Items[scaled].(asm.Instruction)
				wrong.Operands = append([]asm.Operand(nil), wrong.Operands...)
				index := wrong.Operands[2].(asm.Shifted)
				index.Amount--
				wrong.Operands[2] = index
				body.Items[scaled] = wrong
				if got := asm.Verify(body, fn, fn.Body); got.Kind != asm.VerdictMismatch {
					t.Fatalf("wrong stride: %s", got.Message)
				}
			}
		})
	}
}
