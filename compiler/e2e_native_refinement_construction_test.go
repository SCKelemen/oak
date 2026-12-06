package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/target"
)

const refinementConstructionSource = `
Small: type = u16 where value < 300
pub construct: (n: u16): u16 = Small(n)
`

// A handwritten unit over a refinement's construction was taken on trust
// whatever it computed, and built: a mask to eight bits stood for
// `Small(n)`, so the program had 1 where its Oak body has 257 and no trap
// at 300. The unit verifier reads the construction now
// (docs/spec/94-assembler.md §9, "A refinement's construction in a
// unit"): the wrong unit is refused in every profile, and the unit that
// keeps the value and traps where the predicate fails is proven.
func TestExplicitAsmOverARefinementsConstruction(t *testing.T) {
	arm64 := target.Target{OS: target.OSFreestanding, Arch: target.ArchArm64}
	const mask = "construct: (n: u16) -> u16 = {\n bind w0 = n\n and w0, w0, #255\n ret\n}\n"
	const unguarded = "construct: (n: u16) -> u16 = {\n bind w0 = n\n ret\n}\n"
	const right = "construct: (n: u16) -> u16 = {\n bind w0 = n\n and w0, w0, #0xffff\n cmp w0, #300\n b.hs trap\n ret\ntrap:\n brk #1\n}\n"
	for _, c := range []struct{ name, unit, want string }{
		{"a mask to eight bits", mask, "asm unit construct disagrees with its Oak body"},
		{"the value without the trap", unguarded, "Oak traps where the machine yields a value"},
	} {
		for _, strict := range []bool{false, true} {
			comp := New().WithSource("small.oak", refinementConstructionSource).
				WithAsmUnit("small.arm64.oakasm", c.unit).WithTarget(arm64)
			if strict {
				comp = comp.WithVerifiedProfile()
			}
			object, err := comp.EmitNativeObject(asm.ELF).Get()
			if err == nil || len(object) != 0 {
				t.Fatalf("%s, strict %v: the unit was built: %d bytes", c.name, strict, len(object))
			}
			if !strings.Contains(err.Error(), c.want) {
				t.Errorf("%s, strict %v: the refusal lacks %q: %v", c.name, strict, c.want, err)
			}
		}
	}
	comp := New().WithSource("small.oak", refinementConstructionSource).
		WithAsmUnit("small.arm64.oakasm", right).WithTarget(arm64)
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	if v := model.NativeVerdicts["construct"]; v.Kind != asm.VerdictProven {
		t.Fatalf("the construction with its trap: %+v", v)
	}
	if object, err := comp.WithVerifiedProfile().EmitNativeObject(asm.ELF).Get(); err != nil || len(object) == 0 {
		t.Fatalf("the proven unit must build in the verified profile: %v", err)
	}
}
