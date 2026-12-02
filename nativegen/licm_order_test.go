package nativegen

import (
	"fmt"
	"testing"

	"github.com/SCKelemen/oak/asm"
)

// Loops of one length are listed in the order of their headers
// (findGeneratorLoops). They came in map order: hoist-invariants hands its
// registers out in the order of the list, so the hoisted values of two
// such loops swapped registers from one lowering to the next
// (hash__sha256_ufinal: `add x22, sp, #128` against `add x15, sp, #128`).
func TestGeneratorLoopsAreListedInOneOrder(t *testing.T) {
	var items []asm.Item
	// Eight loops of one length, then a shorter and a longer one.
	for i := 0; i < 8; i++ {
		name := fmt.Sprintf("loop_%d", 8-i)
		items = append(items, asm.Label{Name: name},
			asm.Instruction{Mnemonic: "nop"},
			asm.Instruction{Mnemonic: "b", Operands: []asm.Operand{asm.Symbol{Name: name}}})
	}
	items = append(items, asm.Label{Name: "loop_short"},
		asm.Instruction{Mnemonic: "b", Operands: []asm.Operand{asm.Symbol{Name: "loop_short"}}})
	items = append(items, asm.Label{Name: "loop_long"},
		asm.Instruction{Mnemonic: "nop"}, asm.Instruction{Mnemonic: "nop"},
		asm.Instruction{Mnemonic: "b", Operands: []asm.Operand{asm.Symbol{Name: "loop_long"}}})
	want := []string{"loop_short", "loop_8", "loop_7", "loop_6", "loop_5", "loop_4", "loop_3", "loop_2", "loop_1", "loop_long"}
	for pass := 0; pass < 64; pass++ {
		loops := findGeneratorLoops(items)
		if len(loops) != len(want) {
			t.Fatalf("%d loops, want %d", len(loops), len(want))
		}
		for i, loop := range loops {
			if loop.name != want[i] {
				t.Fatalf("pass %d: loop %d is %s, want %s", pass, i, loop.name, want[i])
			}
		}
	}
}
