package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// The arms of a conditional widen into its type (docs/spec/20-types.md
// §11.1): `c ? n | x` with an i32 `n` and an i64 `x` is an i64. The
// native lane read a conditional in value position at its first arm's
// type, so the wider arm was cut to that width and what was left was
// extended: 4294967294 came out as -2. A call with literal arguments
// expands to such a conditional. Where the verifier reads the caller the
// build was refused; where the caller is trusted the wrong value was
// built (docs/spec/94-assembler.md §9, "The type of a conditional's
// arms"). Both callers are here, over every pair of widths, signed and
// unsigned, with the narrow arm first and second, as a call and as a
// local's value.
func TestE2ENativeConditionalArmsWidenIntoOneType(t *testing.T) {
	requireArm64Host(t)
	var functions, checks strings.Builder
	count := 0
	add := func(narrow, wide, small, large string) {
		for _, order := range []struct {
			name, body string
			narrowWhen bool
		}{
			{"first", "c ? n | x", true},
			{"second", "c ? x | n", false},
		} {
			fn := fmt.Sprintf("%s_%s_%s", order.name, wide, narrow)
			fmt.Fprintf(&functions, "%s: (c: Bool, x: %s, n: %s): %s = %s\n", fn, wide, narrow, wide, order.body)
			fmt.Fprintf(&functions, "%s_local: (c: Bool, x: %s, n: %s): %s {\n  r: %s = %s\n  r\n}\n", fn, wide, narrow, wide, wide, order.body)
			for _, name := range []string{fn, fn + "_local"} {
				fmt.Fprintf(&checks, "  bad = bad + (%s(%t, %s, %s) == %s(%s) ? 0 | 1)\n", name, !order.narrowWhen, large, small, wide, large)
				fmt.Fprintf(&checks, "  bad = bad + (%s(%t, %s, %s) == %s(%s) ? 0 | 1)\n", name, order.narrowWhen, large, small, wide, small)
				count += 2
			}
		}
	}
	widths := []int{8, 16, 32, 64}
	for _, sign := range []string{"u", "i"} {
		for wi, narrow := range widths {
			for _, wide := range widths[wi+1:] {
				// The wide arm's value has the narrow type's sign bit and
				// a bit above its width set, so a cut and either extension
				// both show.
				large := uint64(1)<<uint(narrow) | uint64(1)<<uint(narrow-1) | 2
				small := "7"
				if sign == "i" {
					small = "-3"
				}
				add(fmt.Sprintf("%s%d", sign, narrow), fmt.Sprintf("%s%d", sign, wide), small, fmt.Sprint(large))
			}
		}
	}
	const say = `write: (fd: c.Int32, data: c.Ptr, n: c.Size): c.Int64 effects { Host.Write } = c.extern("write")
say: (): () effects { Host.Write } {
  line: [1]u8 = [u8(10)]
  bytes: []u8 = view(&line)
  _ = write(c.Int32(1), c.span_of(bytes))
}
`
	cases := []struct {
		name, source, report string
	}{
		{"caller_the_verifier_reads", functions.String() + "main: (): i32 {\n  bad: i32 = 0\n" + checks.String() + "  bad\n}\n", ""},
		{"caller_that_is_trusted", say + functions.String() + "main: (): i32 effects { Host.Write } {\n  say()\n  bad: i32 = 0\n" + checks.String() + "  bad\n}\n", "asm unit main: not verified"},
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
			if tc.report != "" && !strings.Contains(report(), tc.report) {
				t.Errorf("the report lacks %q, so this caller is not the trusted one:\n%s", tc.report, report())
			}
			// A candidate form the optimizer tried and dropped also says
			// "disagrees"; a unit's own verdict starts the line.
			for _, msg := range msgs {
				if strings.HasPrefix(msg, "native backend: asm unit ") && strings.Contains(msg, "disagrees") {
					t.Errorf("a unit disagrees with its Oak body: %s", msg)
				}
			}
			if failures, abnormal := runNativeLane(t, tc.name, tc.source); abnormal || failures != 0 {
				t.Errorf("%d of %d conditionals have another value on the native lane (abnormal %v)\n%s", failures, count, abnormal, report())
			}
		})
	}
}
