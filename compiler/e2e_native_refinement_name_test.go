package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/target"
)

const nativeRefinementSource = `
u8: type = u16 where value < 300
pub construct: (n: u16): u16 = u8(n)
pub wrapper: (n: u16): u16 = construct(n)
pub plain: (n: u8): u32 = u32(n)
main: (): i32 = wrapper(INPUT) == 257 ? 42 | 17
`

func TestNativePrimitiveNamedRefinement(t *testing.T) {
	for _, arch := range []string{target.ArchArm64, target.ArchRiscv64} {
		t.Run(arch, func(t *testing.T) {
			src := strings.ReplaceAll(nativeRefinementSource, "INPUT", "257")
			comp := New().WithSource("cast.oak", src).WithTarget(target.Target{OS: target.OSLinux, Arch: arch}).
				WithNativeBodies().WithNativeAsm().WithVerifyFresh()
			model, err := comp.Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			// The root's `u8` stands under a spelling of its own
			// (ast.GivenUpName), so the lane reads it as a refinement
			// under any other name: the function that constructs it is
			// the C backend's, and its callers are units that are not
			// verified. None of the three is proven, and each line names
			// the refinement as the program wrote it.
			if reason := model.NativeFallbacks["construct"]; !strings.Contains(reason, "a call to u8") {
				t.Errorf("construct: fallback %q, verdict %v", reason, model.NativeVerdicts["construct"])
			}
			for _, name := range []string{"wrapper", "main"} {
				v := model.NativeVerdicts[name]
				if v.Kind != asm.VerdictTrusted || !strings.Contains(v.Message, "a construction of u8") {
					t.Errorf("%s: verdict %v, fallback %q", name, v, model.NativeFallbacks[name])
				}
			}
			for _, name := range []string{"construct", "wrapper", "main"} {
				if text := model.NativeFallbacks[name] + model.NativeVerdicts[name].Message; strings.Contains(text, "0own_") {
					t.Errorf("%s: an internal spelling is printed: %s", name, text)
				}
			}
			if v := model.NativeVerdicts["plain"]; v.Kind != asm.VerdictProven {
				t.Errorf("ordinary u32 cast: %v, fallback %s", v, model.NativeFallbacks["plain"])
			}
		})
	}
	t.Run("runtime", func(t *testing.T) {
		requireArm64Host(t)
		for _, input := range []string{"257", "300"} {
			src := strings.ReplaceAll(nativeRefinementSource, "INPUT", input)
			comp := New().WithSource("cast.oak", src).WithNativeBodies().WithNativeAsm()
			_, code, abnormal := buildAndRunFrom(t, "cast", comp)
			if input == "257" && (abnormal || code != 42) || input == "300" && !abnormal {
				t.Errorf("construct(%s): exit %d, abnormal %v", input, code, abnormal)
			}
		}
	})
}

func TestHandwrittenPrimitiveNamedRefinement(t *testing.T) {
	// A mask to eight bits is the builtin's u8(n), not the construction
	// of the root's refinement u8. The unit verifier reads the
	// construction (docs/spec/94-assembler.md §9, "A refinement's
	// construction in a unit"), so the unit is a mismatch and the build
	// is refused, under this name as under any other.
	const unit = "construct: (n: u16) -> u16 = {\n bind w0 = n\n and w0, w0, #255\n ret\n}\n"
	src := strings.ReplaceAll(nativeRefinementSource, "INPUT", "257")
	arm64 := target.Target{OS: target.OSLinux, Arch: target.ArchArm64}
	_, err := New().WithSource("cast.oak", src).WithAsmUnit("cast.arm64.oakasm", unit).WithTarget(arm64).Check().Get()
	if err == nil || !strings.Contains(err.Error(), "asm unit construct disagrees with its Oak body") {
		t.Fatalf("the masking unit over the construction must be refused: %v", err)
	}
	if strings.Contains(err.Error(), "0own_") {
		t.Errorf("the refusal prints an internal spelling: %v", err)
	}
	model, err := New().WithSource("cast.oak", src).WithTarget(arm64).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	verify := func(unit string) asm.Verdict {
		t.Helper()
		parsed, errs := asm.ParseUnit("cast.arm64.oakasm", unit)
		if len(errs) != 0 {
			t.Fatal(errs)
		}
		machine := parsed.Functions[0]
		machine.ADTs = RefinementDeclarations(model.PublicRoot)
		fn := entryFunction(model.PublicRoot, "construct")
		if fn == nil {
			t.Fatal("missing declared construct")
		}
		return asm.Verify(machine, fn, fn.Body)
	}
	if v := verify(unit); v.Kind != asm.VerdictMismatch {
		t.Fatalf("unchecked mask earned verdict %v", v)
	}
	// The unit that keeps the value and traps where the predicate fails
	// is proven, and the program built with it has its value and its trap.
	const right = "construct: (n: u16) -> u16 = {\n bind w0 = n\n and w0, w0, #0xffff\n cmp w0, #300\n b.hs trap\n ret\ntrap:\n brk #1\n}\n"
	if v := verify(right); v.Kind != asm.VerdictProven {
		t.Fatalf("the construction with its trap: %v", v)
	}
	t.Run("runtime", func(t *testing.T) {
		requireArm64Host(t)
		for _, input := range []string{"257", "300"} {
			program := strings.ReplaceAll(nativeRefinementSource, "INPUT", input)
			mixed := New().WithSource("cast.oak", program).WithAsmUnit("cast.arm64.oakasm", right).WithNativeBodies().WithNativeAsm()
			_, code, abnormal := buildAndRunFrom(t, "mixed", mixed)
			if input == "257" && (abnormal || code != 42) || input == "300" && !abnormal {
				t.Errorf("the guarded unit, construct(%s): exit %d, abnormal %v", input, code, abnormal)
			}
		}
	})

	// The declaration changes what the invocation u8(n) does. A plain
	// annotation still uses the byte ABI. This body binds w0, reads just
	// eight bits, and is genuinely equivalent for all primitive inputs.
	decl := "u8: type = u16 where value < 300\nplain: (n: u8) -> u32 = u32(n)\n"
	const unitABI = "plain: (n: u8) -> u32 = {\n bind w0 = n\n and w0, w0, #255\n ret\n}\n"
	plain, err := New().WithSource("abi.oak", decl).WithAsmUnit("plain.arm64.oakasm", unitABI).
		WithTarget(target.Target{OS: target.OSLinux, Arch: target.ArchArm64}).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	if v := plain.NativeVerdicts["plain"]; v.Kind != asm.VerdictProven {
		t.Fatalf("plain u8 annotation: %v", v)
	}
}
