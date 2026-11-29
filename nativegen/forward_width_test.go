package nativegen

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
)

// Exercise the normal emitter with an arbitrary 64-bit input. A word store
// leaves X0 intact, whereas reloading the word into W0 clears X0's upper half.
func TestForwardSameRegisterWordLoad(t *testing.T) {
	for _, tc := range []struct {
		name, instructions, expression string
		selfMoves                      int
	}{
		{"wide store", "str x0, [sp]\nldr w0, [sp]", "a & u64(4294967295)", 1},
		{"word store", "str w0, [sp]\nldr w0, [sp]", "a & u64(4294967295)", 1},
		{"repeated word load", "str x0, [sp]\nldr w0, [sp]\nldr w0, [sp]", "a & u64(4294967295)", 1},
		{"original wide word survives", "str x0, [sp]\nldr w0, [sp]\nldr x9, [sp]\neor x0, x0, x9", "a ^ (a & u64(4294967295))", 1},
		{"known word writer", "add w0, w0, #0\nstr w0, [sp]\nldr w0, [sp]", "a & u64(4294967295)", 0},
		{"same width wide", "str x0, [sp]\nldr x0, [sp]", "a", 0},
	} {
		t.Run(tc.name, func(t *testing.T) {
			source, _, _, _ := checkedFillFunction(t, "roundtrip: (a: u64): u64 = "+tc.expression, "roundtrip")
			unit, errs := asm.ParseUnit("roundtrip.oakasm", "roundtrip: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber x9\n  frame 16\n  sub sp, sp, #16\n"+tc.instructions+"\n  add sp, sp, #16\n  ret\n}\n")
			if len(errs) != 0 {
				t.Fatal(errs)
			}
			body := *unit.Functions[0]
			g := generator{defined: make(map[int]bool)}
			for _, item := range body.Items {
				g.put(item)
			}
			body.Items = g.items
			if errs := asm.Check(&body, source, nil); len(errs) != 0 {
				t.Fatal(errs)
			}
			if v := asm.Verify(&body, source, source.Body); v.Kind != asm.VerdictProven {
				t.Fatalf("%s: %s\n%s", v.Kind, v.Message, Describe(&body))
			}
			if code := Describe(&body); strings.Count(code, "mov w0, w0") != tc.selfMoves || strings.Contains(code, "ldr w0") {
				t.Fatalf("unexpected word reload or extension:\n%s", code)
			}
		})
	}
}

// The W self-move can change the address through which another word was read.
func TestForwardWordReloadInvalidatesHeldBase(t *testing.T) {
	g := generator{defined: make(map[int]bool)}
	for _, line := range []string{"str x0, [sp]", "ldr x10, [x0]", "ldr w0, [sp]", "ldr x11, [x0]"} {
		ins, err := asm.ParseInstructionLine(asm.ArchArm64, line, 1)
		if err != nil {
			t.Fatal(err)
		}
		g.put(ins)
	}
	if got := g.items[len(g.items)-1].(asm.Instruction).String(); got != "ldr x11, [x0]" {
		t.Fatalf("load through the narrowed base became %s", got)
	}
}
