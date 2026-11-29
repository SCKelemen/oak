package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
)

func TestE2ENativeNarrowShiftsAndNamedRotates(t *testing.T) {
	requireArm64Host(t)
	const source = `
K: u64 = u64(7)
pub named: (x: u64): u64 = (x >> K) | (x << (u64(64) - K))
pub right8: (x: u8, n: u8): u8 = x >> n
pub left8: (x: u8, n: u8): u8 = x << n
pub right16: (x: u16): u16 = x >> u16(7)
main: (): i32 {
  assert(named(u64(0x8000000000000001)) == u64(0x0300000000000000))
  assert(right8(u8(255), u8(7)) == u8(1))
  assert(left8(u8(255), u8(7)) == u8(128))
  assert(right16(u16(65535)) == u16(511))
  42
}`
	comp := New().WithSource("shifts.oak", source).WithVerifiedProfile()
	model, err := comp.SemanticModel().Get()
	if err != nil {
		t.Fatal(err)
	}
	shapes := map[string]string{}
	for _, fn := range model.AsmFunctions {
		var ops []string
		for _, item := range fn.Items {
			if ins, ok := item.(asm.Instruction); ok {
				ops = append(ops, ins.Mnemonic+ins.Cond)
			}
		}
		shapes[fn.Name] = strings.Join(ops, " ")
	}
	for name, want := range map[string]string{
		"named":   "ror ret",
		"right8":  "cmp b.hs lsr ret brk",
		"left8":   "cmp b.hs lsl and ret brk",
		"right16": "lsr ret",
	} {
		if !strings.Contains(shapes[name], want) {
			t.Errorf("%s body = %q, want %q", name, shapes[name], want)
		}
	}
	if _, code, abnormal := buildAndRunFrom(t, "shifts", comp); abnormal || code != 42 {
		t.Fatalf("verified executable exit = %d, abnormal = %v", code, abnormal)
	}
}
