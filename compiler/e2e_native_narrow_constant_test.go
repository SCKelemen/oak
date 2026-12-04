package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A narrow operator that is one side of a wider one wraps at its own
// width before it widens (docs/spec/20-types.md §11.1). With literal
// arguments the expanded call is constant, `u16(1) + (u8(255) + u8(1))`,
// and the native lane folded the narrow side at the wider width: 257
// where every other lane has 1. Where the verifier reads the caller the
// build was refused; where the caller is trusted the wrong value was
// built (docs/spec/94-assembler.md §9, "A narrow constant under a wider
// operator"). Both callers are here, over every pair of widths, signed
// and unsigned, for the three wrapping operators and both sides.
func TestE2ENativeNarrowConstantUnderAWiderOperator(t *testing.T) {
	requireArm64Host(t)
	var functions, checks strings.Builder
	count := 0
	widths := []int{8, 16, 32, 64}
	for _, sign := range []string{"u", "i"} {
		for wi, narrow := range widths {
			for _, wide := range widths[wi+1:] {
				n, w := fmt.Sprintf("%s%d", sign, narrow), fmt.Sprintf("%s%d", sign, wide)
				top := uint64(1)<<uint(narrow) - 1 // the unsigned maximum
				if sign == "i" {
					top = uint64(1)<<uint(narrow-1) - 1
				}
				// inner is the narrow operator's value, wrapped at its width.
				for _, op := range []struct {
					name, sym string
					b, c      uint64
				}{
					{"add", "+", top, 1},
					{"sub", "-", 0, 1},
					{"mul", "*", top/2 + 1, 2},
				} {
					var inner int64
					raw := map[string]uint64{"+": op.b + op.c, "-": op.b - op.c, "*": op.b * op.c}[op.sym] & (uint64(1)<<uint(narrow) - 1)
					inner = int64(raw)
					if sign == "i" && raw>>uint(narrow-1) == 1 {
						inner = int64(raw) - int64(1)<<uint(narrow)
					}
					want := inner + 1
					for _, side := range []struct{ name, body string }{
						{"right", "a + (b " + op.sym + " c)"},
						{"left", "(b " + op.sym + " c) + a"},
					} {
						fn := fmt.Sprintf("%s_%s_%s_%s", side.name, op.name, w, n)
						fmt.Fprintf(&functions, "%s: (a: %s, b: %s, c: %s): %s = %s\n", fn, w, n, n, w, side.body)
						fmt.Fprintf(&checks, "  bad = bad + (%s(1, %d, %d) == %s(%d) ? 0 | 1)\n", fn, op.b, op.c, w, want)
						count++
					}
				}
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
				t.Errorf("%d of %d constant calls have another value on the native lane (abnormal %v)\n%s", failures, count, abnormal, report())
			}
		})
	}
}
