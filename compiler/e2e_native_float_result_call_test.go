package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A function with a float result returns in v0 (fa0 on RV64), so x0 (a0)
// is to it an argument register like any other: a call in it that passes
// an integer writes it. Both lanes left the first integer register out
// of such a function's clobbers, as the place of its result, and the
// lane's own check refused the body: "write to undeclared register w0"
// (docs/spec/94-assembler.md §9, "The first integer register of a
// function with a float result"). Every other lane built the program.
// Here: a float result through a call that takes an integer, with a
// float, a constructor, and a generic callee; both lanes build it, and
// the AArch64 program has its value.
func TestE2ENativeFloatResultFunctionPassesAnInteger(t *testing.T) {
	cases := []struct{ name, source string }{
		{"a generic callee", `zq9[T]: (v: T, k: u32): f32 = 8.5
tail0: (): f32 {
  q0: f32 = 1.5
  zq9(q0, 16)
}
class0: (v: f32): i32 = v == 1.5 ? 1 | (v == 8.5 ? 2 | 3)
main: (): i32 = class0(tail0()) + 40
`},
		{"an integer argument alone", `pick: (k: u32): f64 = k == 16 ? 8.5 | 1.5
tail0: (): f64 = pick(16)
class0: (v: f64): i32 = v == 1.5 ? 1 | (v == 8.5 ? 2 | 3)
main: (): i32 = class0(tail0()) + 40
`},
		{"an integer after a float, not in tail position", `scale: (v: f64, k: u64): f64 = k == 3 ? v + v | v
twice: (v: f64): f64 {
  w: f64 = scale(v, 3)
  w + 0.0
}
main: (): i32 = twice(2.25) == 4.5 ? 42 | 1
`},
	}
	for _, tc := range cases {
		for _, tgt := range nativeLanes {
			t.Run(tc.name+"/"+tgt.Arch, func(t *testing.T) {
				var msgs []string
				comp := New().WithSource("float_result.oak", tc.source).WithTarget(tgt).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
					if d.Source == "native" {
						msgs = append(msgs, d.Message)
					}
				})
				if _, err := comp.SemanticModel().Get(); err != nil {
					t.Fatalf("the native lane must build the program: %v\n%s", err, strings.Join(msgs, "\n"))
				}
			})
		}
		t.Run(tc.name+"/value", func(t *testing.T) {
			requireArm64Host(t)
			if code, abnormal := runNativeLane(t, "float_result", tc.source); abnormal || code != 42 {
				t.Errorf("the native lane gives %d, want 42 (abnormal %v)", code, abnormal)
			}
		})
	}
}
