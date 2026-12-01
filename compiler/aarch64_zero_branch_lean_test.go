package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/target"
)

// The first object word selects one of two different returns. The expected
// displacement is therefore independent of the branch decoder under test.
func TestAArch64ZeroBranchSourceObjectLean(t *testing.T) {
	type law struct {
		name, width             string
		greater, branchWhenTrue bool
	}
	var laws []law
	var source strings.Builder
	for _, typ := range []string{"u32", "u64"} {
		width := "w32"
		if typ == "u64" {
			width = "x64"
		}
		for _, order := range []struct{ symbol, name string }{{">", "gt"}, {"<=", "le"}} {
			for _, negated := range []bool{false, true} {
				name := fmt.Sprintf("zero_%s_%s_%t", typ, order.name, negated)
				guard := fmt.Sprintf("x %s %s(0)", order.symbol, typ)
				if negated {
					guard = "!(" + guard + ")"
				}
				fmt.Fprintf(&source, "%s: (x: %s): u32 = %s ? { u32(17) } | { u32(29) }\n", name, typ, guard)
				laws = append(laws, law{name, width, order.name == "gt", negated})
			}
		}
	}
	comp := New().WithSource("zero.oak", source.String()).
		WithTarget(target.Target{OS: target.OSFreestanding, Arch: target.ArchArm64}).WithNativeBodies().WithNativeAsm()
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	obj, err := comp.EmitNativeObject(asm.ELF).Get()
	if err != nil {
		t.Fatal(err)
	}
	var examples []string
	for _, law := range laws {
		if verdict := model.NativeVerdicts[law.name]; verdict.Kind != asm.VerdictProven {
			t.Fatalf("%s: %v, %s", law.name, verdict.Kind, verdict.Message)
		}
		words := aarch64ObjectFunctionWords(t, obj, "oak_"+law.name)
		// Fall through to MOV W0,#17; B RET. Branch +3 words to MOV W0,#29.
		if len(words) != 5 || words[1] != 0x52800220 || words[2] != 0x14000002 || words[3] != 0x528003a0 || words[4] != 0xd65f03c0 {
			t.Fatalf("%s: unexpected branch arms or ABI: %08x", law.name, words)
		}
		examples = append(examples, fmt.Sprintf("example (s : State) := checked_step .%s %t %t 0 3 0x%08x#32 (by decide) s",
			law.width, law.greater, law.branchWhenTrue, words[0]))
	}
	checkAArch64SourceLean(t, "AArch64ZeroBranch", examples)
}

// A computed left operand must execute once before the decision. An ordered
// signed negative value and a nonzero high X half distinguish the W/X and
// signed/unsigned cases that an unqualified zero-test rewrite would confuse.
func TestAArch64ZeroBranchExecution(t *testing.T) {
	requireArm64Host(t)
	const source = `
bump: (cell: [*]u32): u32 {
  cell[0] = cell[0] + u32(1)
  cell[0]
}
probe: (cell: [*]u32): u32 = bump(cell) > u32(0) ? { u32(8) } | { u32(3) }
wide: (x: u64): u32 = x <= u64(0) ? { u32(1) } | { u32(5) }
signed_value: (x: i32): u32 = x > i32(0) ? { u32(1) } | { u32(11) }
main: (): i32 {
  cell: [1]u32 = [u32(4294967295)]
  v := probe(span(&cell))
  w := probe(span(&cell))
  i32_bits_u32(cell[0] + v + w + wide(u64(4294967296)) + signed_value(-1))
}
`
	comp := New().WithSource("computed_zero.oak", source).WithNativeBodies().WithNativeAsm()
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{"probe", "wide", "signed_value"} {
		if _, emitted := model.NativeVerdicts[name]; !emitted {
			t.Fatalf("missing native verdict for %s", name)
		}
	}
	if _, status, abnormal := buildAndRunFrom(t, "zero_branch", comp); abnormal || status != 28 {
		t.Fatalf("exit %d, abnormal=%t; expected 1 + 3 + 8 + 5 + 11", status, abnormal)
	}
}
