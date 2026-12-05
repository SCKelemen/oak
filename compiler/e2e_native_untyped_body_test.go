package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A unit the verifier declines because it could not give an operand of
// the body a type or a width is one the native lane lowered at a type of
// its own choosing with nothing to check the choice: `q := 7 | x` over a
// u64 was a 32-bit local in such a unit, and the wrong program was built
// (docs/spec/94-assembler.md §9, "A body the verifier does not type").
// Such a function is left to the C backend, with the verifier's reason;
// its callers stay the lane's. Here the reason is the inferred local's,
// the one a program reaches most easily; asm/untyped_body_test.go holds
// the list.
func TestE2ENativeBodyTheVerifierDoesNotTypeIsLeftToC(t *testing.T) {
	requireArm64Host(t)
	cases := []struct{ name, source string }{
		{"an operator with a literal on the left", `f: (x: u64): u64 {
  q := 7 | x
  q + 10
}
main: (): i32 = f(18446744073709551000) == u64(18446744073709551017) ? 42 | 7
`},
		{"a narrow sum", `f: (x: u8): u64 {
  q := x + 200
  u64(q)
}
main: (): i32 = f(100) == 44 ? 42 | 7
`},
		{"a conditional of float literals", `f: (x: f64): f64 {
  q := x > 1.0 ? 2.5 | 3.5
  q + x
}
main: (): i32 = f(2.0) == 4.5 ? 42 | 7
`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var msgs []string
			comp := New().WithSource("untyped.oak", tc.source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					msgs = append(msgs, d.Message)
				}
			})
			report := func() string { return strings.Join(msgs, "\n") }
			model, err := comp.SemanticModel().Get()
			if err != nil {
				t.Fatalf("the native lane must build the program: %v\n%s", err, report())
			}
			const want = "native backend: f left to the C backend (the verifier does not type its body: an inferred local without an unambiguous source primitive type)"
			if !strings.Contains(report(), want) {
				t.Errorf("the report lacks %q:\n%s", want, report())
			}
			if strings.Contains(report(), "asm unit f:") {
				t.Errorf("f is still a unit of the lane:\n%s", report())
			}
			if reason := model.NativeFallbacks["f"]; !strings.Contains(reason, "the verifier does not type its body") {
				t.Errorf("f is not among the functions left to the C backend: %v", model.NativeFallbacks)
			}
			if !strings.Contains(report(), "asm unit main:") {
				t.Errorf("main, which only calls f, is not the lane's:\n%s", report())
			}
			if code, abnormal := runNativeLane(t, "untyped", tc.source); abnormal || code != 42 {
				t.Errorf("the native lane gives %d, want 42 (abnormal %v)\n%s", code, abnormal, report())
			}
		})
	}
}
