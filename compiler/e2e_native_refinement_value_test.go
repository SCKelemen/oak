package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A refinement is its base (docs/spec/20-types.md section 12): the C
// backend passes a `S: type = u64 where value < 4` in one register. Its
// declaration has the shape of a sum type of one variant, and the native
// lane laid a parameter of it out as one, a tag and a payload in two
// registers, so a unit read its next parameter from the register after:
// `a: (g: S, x: u64)` compared its callee's result with what x2 held
// (docs/spec/94-assembler.md §9, "A value of a refinement"). The unit
// was trusted, its callee being the C backend's, and the program had
// another value than on every other lane. A function that takes, holds,
// or returns such a value is left to the C backend.
func TestE2ENativeRefinementValueIsLeftToC(t *testing.T) {
	requireArm64Host(t)
	cases := []struct{ name, source string }{
		{"a parameter before another", `S: type = u64 where value < 4
sub: (g: S, x: u64): u64 = x + S(0)
pub a: (g: S, x: u64): Bool = sub(g, x) == x
main: (): i32 = a(3, 18446744073709551610) ? 42 | 1
`},
		{"a generic callee at the refinement", `S: type = u64 where value < 4
sub[T]: (g: T, x: u64): u64 = x + T(0)
twin: (g: S, x: u64): u64 = x
pub a: (g: S, x: u64): Bool = sub(g, x) == twin(g, x)
main: (): i32 = a(3, 18446744073709551610) ? 42 | 1
`},
		{"a parameter read alone", `S: type = u64 where value < 4
pub second: (g: S, x: u64): u64 = x
main: (): i32 = second(3, 18446744073709551610) == 18446744073709551610 ? 42 | 1
`},
		{"a result", `S: type = u64 where value < 4
pub make: (x: u64): S = S(x)
pub add: (g: S, x: u64): u64 = g + x
main: (): i32 = add(make(3), 39) == 42 ? 42 | 1
`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var msgs []string
			comp := New().WithSource("refined_value.oak", tc.source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					msgs = append(msgs, d.Message)
				}
			})
			report := func() string { return strings.Join(msgs, "\n") }
			if _, err := comp.SemanticModel().Get(); err != nil {
				t.Fatalf("the native lane must build the program: %v\n%s", err, report())
			}
			for _, msg := range msgs {
				if strings.HasPrefix(msg, "native backend: asm unit ") {
					t.Errorf("a unit of the lane holds a value of the refinement: %s", msg)
				}
			}
			if code, abnormal := runNativeLane(t, "refined_value", tc.source); abnormal || code != 42 {
				t.Errorf("the native lane gives %d, want 42 (abnormal %v)\n%s", code, abnormal, report())
			}
		})
	}
}
