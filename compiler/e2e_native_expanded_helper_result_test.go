package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// The native lane expands a small helper over aggregates in its caller
// (nativegen aggregateHelper). It took any type name that is not a
// scalar it places for a record's, a builtin it does not place among
// them, so `pub H: (): u128 = 18446744073709551610` was expanded, and the
// literal stood in `H() > 3` without the type the helper gave it: two
// literals, compared signed at 32 bits (docs/spec/94-assembler.md §9,
// "The result of an expanded helper"). The caller is trusted, its
// comparison having no operand the verifier types, and the program had
// another value than on every other lane. The same for a helper that
// takes a record and whose body is a literal. A helper whose result the
// checker types by its context is not expanded.
func TestE2ENativeExpandedHelperKeepsItsResultType(t *testing.T) {
	requireArm64Host(t)
	cases := []struct{ name, source string }{
		{"a u128", `pub H: (): u128 = 18446744073709551610
twin: (): Bool = H() > 3
main: (): i32 = twin() ? 42 | 7
`},
		{"a uint", `pub H: (): uint = 4294967290
twin: (): Bool = H() > 3
main: (): i32 = twin() ? 42 | 7
`},
		{"a literal behind a record parameter", `P: type = struct { a: u64, b: u64 }
pub H: (p: P): u64 = 18446744073709551610
twin: (p: P): Bool = H(p) > 3
main: (): i32 {
  p: P = P { a: 1, b: 2 }
  twin(p) ? 42 | 7
}
`},
		{"a conditional of literals behind a record parameter", `P: type = struct { a: u64, b: u64 }
pub H: (p: P): u64 = p.a == 1 ? 18446744073709551610 | 18446744073709551611
twin: (p: P): Bool = H(p) > 3
main: (): i32 {
  p: P = P { a: 1, b: 2 }
  twin(p) ? 42 | 7
}
`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var msgs []string
			comp := New().WithSource("expanded.oak", tc.source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					msgs = append(msgs, d.Message)
				}
			})
			report := func() string { return strings.Join(msgs, "\n") }
			if _, err := comp.SemanticModel().Get(); err != nil {
				t.Fatalf("the native lane must build the program: %v\n%s", err, report())
			}
			if strings.Contains(report(), "twin: layer A — helper expansion") {
				t.Errorf("the helper was expanded in twin:\n%s", report())
			}
			if code, abnormal := runNativeLane(t, "expanded", tc.source); abnormal || code != 42 {
				t.Errorf("the native lane gives %d, want 42 (abnormal %v)\n%s", code, abnormal, report())
			}
		})
	}
}
