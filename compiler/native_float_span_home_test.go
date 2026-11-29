package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/nativegen"
	"github.com/SCKelemen/oak/target"
)

func TestNativeFloatLeafUsesIncomingSpanRegisters(t *testing.T) {
	const source = `
read_pair: (a: []f32, b: []f32): f32 = a[0] + b[0]
choose: (a: []f64, b: []f64, take: Bool): f64 = take ? a[0] | b[0]
`
	comp := New().WithSource("leaf_float.oak", source).WithTarget(target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}).WithNativeBodies().WithNativeAsm()
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	seen := map[string]bool{}
	for _, fn := range model.AsmFunctions {
		if fn.Name != "read_pair" && fn.Name != "choose" {
			continue
		}
		seen[fn.Name] = true
		v := model.NativeVerdicts[fn.Name]
		if v.Kind != asm.VerdictProven {
			t.Fatalf("%s: %s", fn.Name, v.Message)
		}
		code := nativegen.Describe(fn)
		if !strings.Contains(code, "[x0") || !strings.Contains(code, "[x2") || strings.Contains(code, "stp x19, x20") {
			t.Fatalf("%s no longer directly reads the incoming span pair:\n%s", fn.Name, code)
		}
	}
	if len(seen) != 2 {
		t.Fatalf("missing native leaves: %v", model.NativeFallbacks)
	}
}
