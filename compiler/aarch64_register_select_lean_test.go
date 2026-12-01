package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/target"
)

// Each leaf receives a and b in registers 0 and 1 and returns in register 0.
// Feed its actual ELF text words to the independent Lean decoder. A prefix,
// suffix, reordered input or intervening flag writer needs a new proof.
func TestAArch64RegisterSelectSourceObjectLean(t *testing.T) {
	type law struct {
		name, width, relation string
		signed, reversed      bool
	}
	var laws []law
	var source strings.Builder
	orders := []struct{ symbol, name string }{{"<", "lt"}, {"<=", "le"}, {">", "gt"}, {">=", "ge"}}
	for _, typ := range []string{"u32", "i32", "u64", "i64"} {
		for _, order := range orders {
			for _, reversed := range []bool{false, true} {
				name := fmt.Sprintf("select_%s_%s_%t", typ, order.name, reversed)
				yes, no := "a", "b"
				if reversed {
					yes, no = no, yes
				}
				fmt.Fprintf(&source, "%s: (a: %s, b: %s): %s = a %s b ? { %s } | { %s }\n",
					name, typ, typ, typ, order.symbol, yes, no)
				width := "w32"
				if strings.HasSuffix(typ, "64") {
					width = "x64"
				}
				laws = append(laws, law{name, width, order.name, typ[0] == 'i', reversed})
			}
		}
	}
	comp := New().WithSource("minmax.oak", source.String()).
		WithTarget(target.Target{OS: target.OSFreestanding, Arch: target.ArchArm64}).WithNativeBodies().WithNativeAsm()
	obj, err := comp.EmitNativeObject(asm.ELF).Get()
	if err != nil {
		t.Fatal(err)
	}
	var examples []string
	for _, law := range laws {
		words := aarch64ObjectFunctionWords(t, obj, "oak_"+law.name)
		if len(words) != 3 || words[2] != 0xd65f03c0 {
			t.Fatalf("%s: want CMP/CSEL/RET in the object, got %08x", law.name, words)
		}
		args := fmt.Sprintf(".%s .%s %t %t 0 0 1 0x%08x#32 0x%08x#32", law.width, law.relation, law.signed, law.reversed, words[0], words[1])
		// Supply both words, all source ordering choices and ABI registers.
		// Lean checks compatibility by reduction before applying the theorem.
		examples = append(examples, fmt.Sprintf("example (s : State) := checked_extremum %s (by decide) s", args))
	}
	checkAArch64SourceLean(t, "AArch64RegisterSelect", examples)
}
