package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/diagnostic"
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
			for _, name := range []string{"construct", "wrapper", "main"} {
				if reason := model.NativeFallbacks[name]; !strings.Contains(reason, "refinement u8") {
					t.Errorf("%s: fallback %q, verdict %v", name, reason, model.NativeVerdicts[name])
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
	const unit = "construct: (n: u16) -> u16 = {\n bind w0 = n\n and w0, w0, #255\n ret\n}\n"
	src := strings.ReplaceAll(nativeRefinementSource, "INPUT", "257")
	var notes []string
	comp := New().WithSource("cast.oak", src).WithAsmUnit("cast.arm64.oakasm", unit).
		WithTarget(target.Target{OS: target.OSLinux, Arch: target.ArchArm64}).
		WithDiagnosticSink(func(d *diagnostic.Diagnostic) { notes = append(notes, d.Message) })
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	if len(model.AsmFunctions) != 0 || !strings.Contains(strings.Join(notes, "\n"), "using its Oak body because the refinement u8") {
		t.Fatalf("expected portable fallback, got %d machine functions and diagnostics %v", len(model.AsmFunctions), notes)
	}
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
	if v := asm.Verify(machine, fn, fn.Body); v.Kind != asm.VerdictTrusted || !strings.Contains(v.Message, "refinement u8") {
		t.Fatalf("unchecked mask earned verdict %v", v)
	}
	t.Run("runtime", func(t *testing.T) {
		requireArm64Host(t)
		for _, input := range []string{"257", "300"} {
			program := strings.ReplaceAll(nativeRefinementSource, "INPUT", input)
			mixed := New().WithSource("cast.oak", program).WithAsmUnit("cast.arm64.oakasm", unit).WithNativeBodies().WithNativeAsm()
			_, code, abnormal := buildAndRunFrom(t, "mixed", mixed)
			if input == "257" && (abnormal || code != 42) || input == "300" && !abnormal {
				t.Errorf("masking unit, construct(%s): exit %d, abnormal %v", input, code, abnormal)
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
