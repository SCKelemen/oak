package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A value of a signed type narrower than its register sits there extended
// by its sign: an i8 -4 is 0xfffffffc. The AArch64 lane folds a constant
// operand to its bits at the type's width, 252, which serves a sum or a
// difference (the result is normalized after it) and not a comparison,
// which reads the register as it is: `cmp w9, #252` against -4 was not
// equal, so `assert((y + (3 - 10)) == (y + (3 - 10)))` trapped
// (docs/spec/94-assembler.md §9, "A negative constant in a narrow
// comparison"). The verifier refused the unit where it read it; a trusted
// one would have trapped. Here: the comparisons against a folded negative
// constant at i8 and i16 (and at i16 the constants whose bits take the
// shifted immediate), asserted, as a value, and selecting a value;
// under a caller the verifier reads and a trusted one.
func TestE2ENativeNarrowNegativeConstantIsComparedExtended(t *testing.T) {
	requireArm64Host(t)
	var functions, checks strings.Builder
	count := 0
	for _, typ := range []string{"i8", "i16"} {
		zero := "z_" + typ
		fmt.Fprintf(&functions, "%s: %s = 0\n", zero, typ)
		for i, constant := range []string{
			typ + "(0) + (3 - 10)",
			zero + " + (3 - 10)",
			"(3 - 10) + " + typ + "(0)",
			"(3 - 10) * " + typ + "(1)",
			typ + "(0) + (0 - 7)",
		} {
			name := fmt.Sprintf("%s_%d", typ, i)
			// Asserted: the function returns its argument or traps.
			fmt.Fprintf(&functions, "asserted_%s: (y: %s): %s {\n  assert((%s) == (%s))\n  assert((y + (3 - 10)) == (y - 7))\n  y\n}\n", name, typ, typ, constant, constant)
			fmt.Fprintf(&checks, "  bad = bad + (asserted_%s(3) == 3 ? 0 | 1)\n", name)
			// As a value, each comparison at a value below, at, and above -7.
			for _, op := range []struct {
				name, sym       string
				below, at, over bool
			}{
				{"eq", "==", false, true, false},
				{"lt", "<", true, false, false},
				{"ge", ">=", false, true, true},
			} {
				fn := fmt.Sprintf("%s_%s", op.name, name)
				fmt.Fprintf(&functions, "%s: (y: %s): Bool = y %s (%s)\n", fn, typ, op.sym, constant)
				fmt.Fprintf(&functions, "pick_%s: (y: %s): i32 {\n  r: i32 = y %s (%s) ? 5 | 9\n  r\n}\n", fn, typ, op.sym, constant)
				for _, at := range []struct {
					value string
					want  bool
				}{{"-100", op.below}, {"-7", op.at}, {"3", op.over}} {
					fmt.Fprintf(&checks, "  bad = bad + (%s(%s) == %t ? 0 | 1)\n", fn, at.value, at.want)
					picked := 9
					if at.want {
						picked = 5
					}
					fmt.Fprintf(&checks, "  bad = bad + (pick_%s(%s) == %d ? 0 | 1)\n", fn, at.value, picked)
					count += 2
				}
			}
			count++
		}
	}
	// At i16 the bits of a negative constant are an immediate only where
	// their low twelve bits are zero (the shifted form): -4096 is 0xf000.
	for i, k := range []int{-4096, -8192, -28672} {
		fn := fmt.Sprintf("eq_i16_shifted_%d", i)
		fmt.Fprintf(&functions, "%s: (y: i16): Bool = y == (i16(0) + (0 - %d))\n", fn, -k)
		fmt.Fprintf(&checks, "  bad = bad + (%s(%d) == true ? 0 | 1)\n", fn, k)
		fmt.Fprintf(&checks, "  bad = bad + (%s(%d) == false ? 0 | 1)\n", fn, k+1)
		count += 2
	}
	const say = `write: (fd: c.Int32, data: c.Ptr, n: c.Size): c.Int64 effects { Host.Write } = c.extern("write")
say: (): () effects { Host.Write } {
  line: [1]u8 = [u8(10)]
  bytes: []u8 = view(&line)
  _ = write(c.Int32(1), c.span_of(bytes))
}
`
	cases := []struct{ name, source string }{
		{"caller_the_verifier_reads", functions.String() + "main: (): i32 {\n  bad: i32 = 0\n" + checks.String() + "  bad\n}\n"},
		{"caller_that_is_trusted", say + functions.String() + "main: (): i32 effects { Host.Write } {\n  say()\n  bad: i32 = 0\n" + checks.String() + "  bad\n}\n"},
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
			for _, msg := range msgs {
				if strings.HasPrefix(msg, "native backend: asm unit ") && strings.Contains(msg, "disagrees") {
					t.Errorf("a unit disagrees with its Oak body: %s", msg)
				}
			}
			if failures, abnormal := runNativeLane(t, tc.name, tc.source); abnormal || failures != 0 {
				t.Errorf("%d of %d checks have another value on the native lane (abnormal %v)\n%s", failures, count, abnormal, report())
			}
		})
	}
}
