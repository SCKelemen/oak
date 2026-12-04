package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A named conversion `{T}_{row}_{S}` states its operand's type, and the
// checker types the operand by it (docs/spec/20-types.md §11.3.4). The
// native lane typed the operand by the target instead; an integer
// literal under a float target has no integer type to take from it and
// was an i32, so `f32_round_u64(18446744073709551614)` converted the low
// 32 bits as signed: -2.0 for 2^64 (docs/spec/94-assembler.md §9, "The
// operand of a named conversion"). Where the verifier reads the unit it
// refused; in a function with an effect, which is trusted, the wrong
// value was built. Here each literal converted in place equals the same
// value converted from a typed local, which was right; under a caller
// the verifier reads and a trusted one.
func TestE2ENativeNamedConversionTypesItsLiteralOperand(t *testing.T) {
	requireArm64Host(t)
	var checks strings.Builder
	count := 0
	for _, row := range []struct {
		target, source string
		literals       []string
	}{
		{"f32", "u32", []string{"2147483648", "4294967294", "4294967295", "7"}},
		{"f64", "u32", []string{"2147483648", "4294967295"}},
		{"f32", "u64", []string{"2147483648", "4294967295", "4294967296", "9223372036854775808", "18446744073709551614"}},
		{"f64", "u64", []string{"4294967295", "9223372036854775808", "18446744073709551615"}},
		{"f32", "i64", []string{"2147483648", "4294967296", "9223372036854775807"}},
		{"f64", "i64", []string{"4294967295", "4294967296", "9223372036854775807"}},
		{"f64", "i32", []string{"2147483647", "7"}},
	} {
		for _, literal := range row.literals {
			conv := fmt.Sprintf("%s_round_%s", row.target, row.source)
			fmt.Fprintf(&checks, "  v%d: %s = %s\n", count, row.source, literal)
			fmt.Fprintf(&checks, "  bad = bad + (%s(%s) == %s(v%d) ? 0 | 1)\n", conv, literal, conv, count)
			count++
		}
	}
	const say = `write: (fd: c.Int32, data: c.Ptr, n: c.Size): c.Int64 effects { Host.Write } = c.extern("write")
say: (): () effects { Host.Write } {
  line: [1]u8 = [u8(10)]
  bytes: []u8 = view(&line)
  _ = write(c.Int32(1), c.span_of(bytes))
}
`
	cases := []struct{ name, source string }{
		{"caller_the_verifier_reads", "main: (): i32 {\n  bad: i32 = 0\n" + checks.String() + "  bad\n}\n"},
		{"caller_that_is_trusted", say + "main: (): i32 effects { Host.Write } {\n  say()\n  bad: i32 = 0\n" + checks.String() + "  bad\n}\n"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var msgs []string
			comp := New().WithSource(tc.name+".oak", tc.source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					msgs = append(msgs, d.Message)
				}
			})
			report := func() string { return strings.Join(msgs, "\n") }
			if _, err := comp.SemanticModel().Get(); err != nil {
				t.Fatalf("the native lane must build the program: %v\n%s", err, report())
			}
			if strings.Contains(report(), "main left to the C backend") {
				t.Errorf("main is the C backend's, so the lane converted nothing:\n%s", report())
			}
			if failures, abnormal := runNativeLane(t, tc.name, tc.source); abnormal || failures != 0 {
				t.Errorf("%d of %d literals convert to another value on the native lane (abnormal %v)\n%s", failures, count, abnormal, report())
			}
		})
	}
}
