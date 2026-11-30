package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/nativegen"
)

func TestNativeSpanStoreOperands(t *testing.T) {
	for _, c := range []struct{ typ, store string }{{"u8", "strb"}, {"i16", "strh"}, {"u32", "str"}, {"i64", "str"}} {
		t.Run(c.typ, func(t *testing.T) {
			source := fmt.Sprintf(`put: (dst: [*]%[1]s, i: u32, value: %[1]s): () {
  dst[i] = value
  dst[i + u32(1)] = %[1]s(0)
}`, c.typ)
			model, err := New().WithSource("store.oak", source).Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			fn := model.Tree.Root.Statements[0].(*ast.FunctionStatement)
			body, err := nativegen.CompileFor(nativegen.Lane{Arch: asm.ArchArm64}, fn, nil, nil, nil, nil, model.TypeChecker)
			if err != nil {
				t.Fatal(err)
			}
			if d := asm.Check(body, fn, map[string]bool{"put": true}); len(d) != 0 {
				t.Fatal(d)
			}
			if v := asm.Verify(body, fn, fn.Body); v.Kind != asm.VerdictProven {
				t.Fatalf("machine proof: %s\n%s", v.Message, nativegen.Describe(body))
			}
			var stored []asm.Register
			var lastStore int
			for i, item := range body.Items {
				ins, ok := item.(asm.Instruction)
				if !ok || ins.Mnemonic != c.store {
					continue
				}
				addr, ok := ins.Operands[1].(asm.Memory)
				if !ok || addr.Index == nil {
					continue
				}
				stored = append(stored, ins.Operands[0].(asm.Register))
				lastStore = i
			}
			if len(stored) != 2 || stored[0].Num != 3 || stored[1].Num != 31 {
				t.Fatalf("expected the input register and architectural zero in the stores: %v\n%s", stored, nativegen.Describe(body))
			}
			// Write the runtime input again where the source requires zero. The
			// checker must distinguish these two well-typed store operands.
			wrong := body.Items[lastStore].(asm.Instruction)
			wrong.Operands = append([]asm.Operand{stored[0]}, wrong.Operands[1:]...)
			body.Items[lastStore] = wrong
			if v := asm.Verify(body, fn, fn.Body); v.Kind != asm.VerdictMismatch {
				t.Fatalf("incorrect stored value: %s", v.Message)
			}
		})
	}
}

func TestNativeSpanStoreKeepsIntegerConversions(t *testing.T) {
	requireArm64Host(t)
	t.Setenv("OAK_NATIVE_ONLY", "put")
	const source = `
put: (dst: [*]u32): () {
  dst[0] = u32(u8_trunc_u32(u32(257))) - u32(257)
}
main: (): i32 {
  words: [1]u32
  put(span(&words))
  words[0] == u32(4294967040) ? i32(42) | i32(1)
}`
	code, verdicts := nativeLowered(t, "span_store_conversion", source)
	if code != 42 || !strings.Contains(verdicts, "asm unit put: proven") {
		t.Fatalf("span store with a narrowing conversion returned %d\n%s", code, verdicts)
	}
}
