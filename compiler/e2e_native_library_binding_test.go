package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A library's name steps aside for a binding of its spelling
// (docs/spec/92-ffi.md section 2): under a local `arm64` of a sum type,
// `arm64.rev32(y)` is the type's method. The native lane read the callee's
// spelling, lowered the instruction, and the verifier, which read it the
// same way, proved the body: the program returned another value than the
// C lane's with a proven verdict. The lane's readers now take a call for
// the library's only by the checker's mark (ast.CallLibrary,
// docs/spec/94-assembler.md §9, "A library call is the checker's fact").
// Each program computes its value on the native lane, and no body is
// reported as realized by an instruction of the library it does not call.
func TestE2ENativeLibraryNameUnderABinding(t *testing.T) {
	requireArm64Host(t)
	cases := []struct {
		name, source string
		// realized is a report fragment that must not appear.
		realized string
	}{
		{"method_under_local", `Arm: type = | Big | Little

fn (a: Arm) rev32(x: u32) -> u32 { x + u32(1) }

f: (x: u32): u32 {
  y: u32 = arm64.rev32(arm64.rev32(x))
  arm64: Arm = Arm.Big
  arm64.rev32(y)
}

main: (): i32 = f(u32(41)) == u32(42) ? 0 | 1
`, ""},
		{"method_under_parameter", `Arm: type = | Big | Little

fn (a: Arm) rorv32(x: u32, n: u32) -> u32 { x + n }

f: (arm64: Arm, x: u32): u32 = arm64.rorv32(x, u32(1))

main: (): i32 = f(Arm.Little, u32(41)) == u32(42) ? 0 | 1
`, "realized as arm64.rorv32"},
		{"simd_method_under_local", `Vec: type = | Big | Little

fn (a: Vec) add_u32x4(p: u32, q: u32) -> u32 { p + q * u32(1) }

f: (x: u32): u32 {
  va: simd.U32x4 = simd.splat_u32x4(x)
  vs: simd.U32x4 = simd.add_u32x4(va, va)
  y: u32 = simd.all_u32x4(simd.eq_u32x4(vs, simd.splat_u32x4(x + x))) ? x | u32(0)
  simd: Vec = Vec.Big
  simd.add_u32x4(y, u32(1))
}

main: (): i32 = f(u32(41)) == u32(42) ? 0 | 1
`, ""},
		// The lane expands flip into f: the copied call is the library's
		// under f's local of the library's name, and stays the library's.
		{"library_helper_expanded_under_local", `Arm: type = | Big | Little

fn (a: Arm) rev32(x: u32) -> u32 { x + u32(1) }

flip: (x: u32): u32 = arm64.rev32(x)

f: (x: u32): u32 {
  arm64: Arm = Arm.Big
  flip(x) + arm64.rev32(u32(0))
}

main: (): i32 = f(u32(16777216)) == u32(2) ? 0 | 1
`, ""},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var msgs []string
			comp := New().WithSource(tc.name+".oak", tc.source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					msgs = append(msgs, d.Message)
				}
			})
			if _, err := comp.SemanticModel().Get(); err != nil {
				t.Fatalf("the native lane must build the program: %v\n%s", err, strings.Join(msgs, "\n"))
			}
			if report := strings.Join(msgs, "\n"); tc.realized != "" && strings.Contains(report, tc.realized) {
				t.Errorf("a method called through a binding was realized as the library's instruction:\n%s", report)
			}
			if failures, abnormal := runNativeLane(t, tc.name, tc.source); abnormal || failures != 0 {
				t.Errorf("the native lane computed another value: exit %d, abnormal %v\n%s", failures, abnormal, strings.Join(msgs, "\n"))
			}
		})
	}
}
