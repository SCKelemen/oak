package nativegen

import (
	"testing"

	"github.com/SCKelemen/oak/asm"
)

func TestStepConstsIncompleteMov(t *testing.T) {
	state := registerConsts{7: 42}
	stepConsts(state, asm.Instruction{Mnemonic: "mov"})
	if state[7] != 42 {
		t.Fatal("an instruction without a destination changed a register")
	}
	stepConsts(state, asm.Instruction{Mnemonic: "mov", Operands: []asm.Operand{asm.Register{Class: asm.ClassX, Num: 7}}})
	if _, known := state[7]; known {
		t.Fatal("move without a source retained a destination constant")
	}
}

func TestMaterializeAllOnes(t *testing.T) {
	for _, tc := range []struct {
		name, typ string
		value     uint64
		word      uint32
		result    uint64
	}{
		{"word", "u32", 0xffffffff, 0x12800007, 0xffffffff},
		{"zero extended word", "u64", 0xffffffff, 0x12800007, 0xffffffff},
		{"double word", "u64", ^uint64(0), 0x92800007, ^uint64(0)},
		{"signed byte", "i8", 0xff, 0x12800007, 0xffffffff},
		{"nearby halfword", "u32", 0xffff, 0x529fffe7, 0xffff},
	} {
		t.Run(tc.name, func(t *testing.T) {
			g := generator{defined: map[int]bool{}}
			g.constant(7, tc.value, scalars[tc.typ])
			if len(g.items) != 1 {
				t.Fatalf("expected one instruction, got %v", g.items)
			}
			ins := g.items[0].(asm.Instruction)
			code, _, err := asm.EncodeInstruction(ins, 0, nil)
			if err != nil || code != tc.word {
				t.Fatalf("encoding of %v: %08x, %v; want %08x", ins, code, err, tc.word)
			}
			known := registerConsts{}
			stepConsts(known, ins)
			if v, ok := known[7]; !ok || v != tc.result {
				t.Fatalf("register constant %#x, known=%v; want %#x", v, ok, tc.result)
			}
		})
	}

	// The RV lanes translate the previous sequence of 16-bit chunks.
	g := generator{rvLane: true, defined: map[int]bool{}}
	g.constant(7, ^uint64(0), scalars["u64"])
	if len(g.items) != 4 {
		t.Fatalf("RV all-ones input sequence: %v", g.items)
	}
	for i, item := range g.items {
		op := item.(asm.Instruction).Mnemonic
		if i == 0 && op != "movz" || i > 0 && op != "movk" {
			t.Fatalf("RV all-ones chunk %d: %s", i, op)
		}
	}
}
