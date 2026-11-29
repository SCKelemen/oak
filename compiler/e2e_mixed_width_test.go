package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/target"
)

// mixedWidthProgram exercises the implicit widening of
// docs/spec/20-types.md section 11.1: operands of one signedness and two
// widths promote to the wider, widening is value-preserving (a signed
// operand sign-extends), and each operator wraps in its own width, so a
// narrow result widens only after it has wrapped. Every backend and the
// verifier lowered these at the context's width with zero extension: an
// i32 -1 summed into an i64 added 4294967295, `a < b` over i32 and i64
// compared 32-bit values, and `x + 1` over a u32 returned as a u64 never
// wrapped. The native verifier agreed with the miscompiled code, since
// its own Oak-side terms made the same mistake.
const mixedWidthProgram = `add: (a: i64, b: i32): i64 = a + b
less: (a: i32, b: i64): Bool = a < b
widen_signed: (b: i32): i64 = b
wrap_then_widen: (x: u32): u64 = x + 1
negate_then_widen: (b: i32): i64 = -b
complement_then_widen: (x: u8): u64 = ^x

main: (): i32 {
  m: i32 = i32(0) - 2147483647 - 1
  ok: Bool = add(i64(0), i32(0) - 1) == i64(0) - 1 && less(i32(0) - 1, i64(0)) && !less(i32(0), i64(0) - 1) && widen_signed(i32(0) - 5) == i64(0) - 5 && wrap_then_widen(u32(4294967295)) == u64(0) && negate_then_widen(m) == i64(m) && complement_then_widen(u8(0)) == u64(255)
  ok ? 42 | 1
}
`

var mixedWidthUnits = []string{"add", "less", "widen_signed", "wrap_then_widen", "negate_then_widen", "complement_then_widen"}

func nativeMixedWidthUnits(t *testing.T, tgt *target.Target) (map[string]*asm.Function, string, Compilation) {
	t.Helper()
	var infos []string
	comp := New().WithSource("mixed.oak", mixedWidthProgram).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			infos = append(infos, d.Message)
		}
	})
	if tgt != nil {
		comp = comp.WithTarget(*tgt)
	}
	model, err := comp.SemanticModel().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v\n%s", err, strings.Join(infos, "\n"))
	}
	units := map[string]*asm.Function{}
	for _, fn := range model.AsmFunctions {
		units[fn.Name] = fn
	}
	return units, strings.Join(infos, "\n"), comp
}

func TestE2EMixedWidthC(t *testing.T) {
	if code, abnormal := buildAndRun(t, "mixed", mixedWidthProgram); abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

func TestE2ENativeMixedWidthProven(t *testing.T) {
	requireArm64Host(t)
	units, joined, comp := nativeMixedWidthUnits(t, nil)
	for _, name := range mixedWidthUnits {
		if units[name] == nil {
			t.Fatalf("%s was not lowered natively:\n%s", name, joined)
		}
		if !strings.Contains(joined, "asm unit "+name+": proven") {
			t.Fatalf("%s must be proven equal to its Oak body:\n%s", name, joined)
		}
	}
	_, code, abnormal := buildAndRunFrom(t, "mixed_native", comp)
	if abnormal || code != 42 {
		t.Fatalf("native: exit = (%d, abnormal=%v), want 42\n%s", code, abnormal, joined)
	}
}

func TestE2ENativeRV64MixedWidthProven(t *testing.T) {
	tgt := target.Target{OS: target.OSLinux, Arch: target.ArchRiscv64}
	_, joined, _ := nativeMixedWidthUnits(t, &tgt)
	for _, name := range mixedWidthUnits {
		if !strings.Contains(joined, "asm unit "+name+": proven") {
			t.Fatalf("%s must be proven equal to its Oak body on the RV64 lane:\n%s", name, joined)
		}
	}
}
