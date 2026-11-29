package compiler

import (
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/nativegen"
	"github.com/SCKelemen/oak/target"
)

func TestE2ENativeSiblingTailCalls(t *testing.T) {
	requireArm64Host(t)
	// A loop keeps step out of the frontend's leaf inliner. One member
	// must save LR across an ordinary call before its tail transfer. The
	// other only permutes register arguments and needs no frame.
	const source = `step(n: u32): u32 {
  i: u32 = n
  while i == n { i = i - u32(1) }
  i
}
tail_6(n: u32, a: u32, b: u32): u32 = n == u32(0) ? a | hop(step(n), b, a)
hop(n: u32, a: u32, b: u32): u32 = tail_6(n, a, b)
main(): i32 = hop(u32(1000001), u32(1), u32(42)) == u32(42) ? i32(42) | i32(1)`
	for _, selected := range []string{"step,tail_6,hop,main", "tail_6", "hop"} {
		t.Run(selected, func(t *testing.T) {
			t.Setenv("OAK_NATIVE_ONLY", selected)
			comp := New().WithSource("sibling.oak", source).WithNativeBodies().WithNativeAsm()
			model, err := comp.Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			for _, name := range strings.Split(selected, ",") {
				if _, ok := model.NativeVerdicts[name]; !ok {
					t.Fatalf("%s was left to C", name)
				}
			}
			for _, fn := range model.AsmFunctions {
				body := nativegen.Describe(fn)
				switch fn.Name {
				case "hop":
					if fn.Frame != 0 || !strings.Contains(body, "  b tail_6\n") {
						t.Fatalf("expected a frameless jump into tail_6:\n%s", body)
					}
				case "tail_6":
					if fn.Frame == 0 || !strings.Contains(body, "  bl step\n") || !strings.Contains(body, "  b hop\n") {
						t.Fatalf("expected a call to step and a tail transfer to hop:\n%s", body)
					}
				}
			}
			if _, code, abnormal := buildAndRunFrom(t, "native_sibling", comp); abnormal || code != 42 {
				t.Fatalf("native exit=%d abnormal=%v", code, abnormal)
			}
		})
	}
}

func TestE2ENativeStackArgumentTailCycleUsesTrampoline(t *testing.T) {
	requireArm64Host(t)
	const source = `
one(n,a,b,c,d,e,f,g,h: u32): u32 = n == u32(0) ? a | two(n-u32(1),h,a,b,c,d,e,f,g)
two(n,a,b,c,d,e,f,g,h: u32): u32 = one(n,a,b,c,d,e,f,g,h)
main(): i32 = i32_bits_u32(one(u32(1000001),u32(1),u32(2),u32(3),u32(4),u32(5),u32(6),u32(7),u32(42)))`
	comp := New().WithSource("stack_group.oak", source).WithNativeBodies().WithNativeAsm()
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, member := range []string{"one", "two"} {
		if !strings.Contains(model.NativeFallbacks[member], "trampoline") {
			t.Fatalf("%s missing bounded-stack fallback: %v", member, model.NativeFallbacks)
		}
	}
	if _, code, abnormal := buildAndRunFrom(t, "stack_group", comp); abnormal || code != 42 {
		t.Fatalf("exit=%d abnormal=%v", code, abnormal)
	}
}

// The caller returning the cycle's result and both edges of the cycle must
// survive verified-profile closure for each native executable format.
func TestVerifiedScalarTailEntry(t *testing.T) {
	source, err := os.ReadFile("testdata/syntax/functions/verified_tail_entry.exit42.oak")
	if err != nil {
		t.Fatal(err)
	}
	for _, osName := range []string{target.OSDarwin, target.OSLinux} {
		t.Run(osName, func(t *testing.T) {
			comp := New().WithTarget(target.Target{OS: osName, Arch: target.ArchArm64}).
				WithSource("entry.oak", string(source)).WithVerifiedProfile()
			model, err := comp.Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			for _, fn := range model.AsmFunctions {
				if fn.Name != "right" {
					continue
				}
				// Every argument is already in the peer's ABI register.
				var instructions []string
				for _, item := range fn.Items {
					if ins, ok := item.(asm.Instruction); ok {
						instructions = append(instructions, fn.Spell(ins))
					}
				}
				if !slices.Equal(instructions, []string{"b left"}) {
					t.Fatalf("expected a single forwarding jump, got %v", instructions)
				}
			}
			for member, peer := range map[string]string{"main": "right", "right": "left", "left": "right"} {
				v := model.NativeVerdicts[member]
				if v.Kind != asm.VerdictProven || !slices.Equal(v.Callees, []string{peer}) {
					t.Fatalf("%s: got %+v, want a proof depending on %s", member, v, peer)
				}
			}
			if _, err := comp.EmitExecutable().Get(); err != nil {
				t.Fatal(err)
			}
			// The division may trap. The caller can still prove its entry
			// transfer, but an unproven peer must hold the whole image back.
			partial := strings.Replace(string(source), "= left(n, a, b)", "= left(n, a / b, b)", 1)
			held := New().WithTarget(target.Target{OS: osName, Arch: target.ArchArm64}).
				WithSource("partial.oak", partial).WithVerifiedProfile()
			if _, err := held.EmitExecutable().Get(); err == nil || !strings.Contains(err.Error(), "main (via right)") {
				t.Fatalf("expected the unproven peer to hold main back, got %v", err)
			}
		})
	}
}

func TestVerifiedFramedScalarTailEntry(t *testing.T) {
	source, err := os.ReadFile("testdata/syntax/functions/verified_framed_tail_entry.exit42.oak")
	if err != nil {
		t.Fatal(err)
	}
	for _, osName := range []string{target.OSDarwin, target.OSLinux} {
		t.Run(osName, func(t *testing.T) {
			comp := New().WithTarget(target.Target{OS: osName, Arch: target.ArchArm64}).
				WithSource("entry.oak", string(source)).WithVerifiedProfile()
			model, err := comp.Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			for _, fn := range model.AsmFunctions {
				if fn.Name == "left" && (fn.Frame == 0 || fn.Frame > 48) {
					t.Fatalf("expected a private frame of at most 48 bytes for the five saved registers, got %d", fn.Frame)
				}
			}
			for member, deps := range map[string][]string{
				"main": {"right"}, "right": {"left"}, "left": {"right", "step"}, "step": {},
			} {
				v := model.NativeVerdicts[member]
				if v.Kind != asm.VerdictProven || !slices.Equal(v.Callees, deps) {
					t.Fatalf("%s: got %+v, want a proof depending on %v", member, v, deps)
				}
			}
			if _, err := comp.EmitExecutable().Get(); err != nil {
				t.Fatal(err)
			}
			// The machine call to step is an independent obligation. Losing
			// its proof must also hold back the cycle and its entry point.
			model.NativeVerdicts["step"] = asm.Verdict{Kind: asm.VerdictTrusted}
			err = comp.verifiedProfile(&LoweredProgram{Model: model})
			if err == nil || !strings.Contains(err.Error(), "left (via step)") || !strings.Contains(err.Error(), "main (via right)") {
				t.Fatalf("missing transitive refusal after removing the helper proof: %v", err)
			}
		})
	}
}

func TestVerifiedScalarTailDispatch(t *testing.T) {
	source, err := os.ReadFile("testdata/syntax/functions/verified_tail_dispatch.exit42.oak")
	if err != nil {
		t.Fatal(err)
	}
	for _, osName := range []string{target.OSDarwin, target.OSLinux} {
		t.Run(osName, func(t *testing.T) {
			comp := New().WithTarget(target.Target{OS: osName, Arch: target.ArchArm64}).
				WithSource("dispatch.oak", string(source)).WithVerifiedProfile()
			model, err := comp.Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			v := model.NativeVerdicts["route"]
			if v.Kind != asm.VerdictProven || !slices.Equal(v.Callees, []string{"even", "odd"}) {
				t.Fatalf("missing dispatch dependencies: %+v", v)
			}
			if _, err := comp.EmitExecutable().Get(); err != nil {
				t.Fatal(err)
			}
			for _, peer := range v.Callees {
				saved := model.NativeVerdicts[peer]
				model.NativeVerdicts[peer] = asm.Verdict{Kind: asm.VerdictTrusted}
				err := comp.verifiedProfile(&LoweredProgram{Model: model})
				model.NativeVerdicts[peer] = saved
				if err == nil || !strings.Contains(err.Error(), "main (via route)") {
					t.Fatalf("unproven %s must hold back main: %v", peer, err)
				}
			}
		})
	}
}
