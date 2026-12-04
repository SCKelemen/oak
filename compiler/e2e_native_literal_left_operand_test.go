package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// An operand built from literals alone has no type of its own: beside a
// typed operand it takes that operand's (docs/spec/25-type-inference.md).
// Where the checker left no record for the operator, the native lane
// typed it by its left operand, and a bare literal with no context reads
// i32: `q := 7 | x` over a u64 `x` was a 32-bit local, so a value past 32
// bits lost its upper half (docs/spec/94-assembler.md §9, "A literal-only
// operand"). The unit is trusted, its inferred local being one the
// verifier does not type, and the program had another value than on
// every other lane. Here: the operators, a literal and a literal-only
// expression on either side, the 64-bit types and a narrow one, the
// operator bound without an annotation, under a comparison, and over a
// conditional.
func TestE2ENativeLiteralOnlyOperandTakesItsPeersType(t *testing.T) {
	requireArm64Host(t)
	var functions, checks strings.Builder
	count := 0
	add := func(name, typ, body string, arg, want uint64) {
		fmt.Fprintf(&functions, "%s: (x: %s): %s {\n%s\n}\n", name, typ, typ, body)
		fmt.Fprintf(&checks, "  bad = bad + (%s(%d) == %s(%d) ? 0 | 1)\n", name, arg, typ, want)
		count++
	}
	const big = uint64(18446744073709551000) // past 32 bits, low byte 0x98
	for _, typ := range []string{"u64", "u16"} {
		x := big
		mask := ^uint64(0)
		if typ == "u16" {
			x, mask = 0xff00, 0xffff
		}
		for _, op := range []struct {
			name, sym string
			apply     func(a, b uint64) uint64
		}{
			{"or", "|", func(a, b uint64) uint64 { return a | b }},
			{"xor", "^", func(a, b uint64) uint64 { return a ^ b }},
			{"and", "&", func(a, b uint64) uint64 { return a & b }},
			{"add", "+", func(a, b uint64) uint64 { return a + b }},
		} {
			for _, lit := range []struct {
				name, text string
				value      uint64
			}{
				{"literal", "7", 7},
				{"difference", "(9 - 2)", 7},
			} {
				value := op.apply(lit.value, x) & mask
				base := fmt.Sprintf("%s_%s_%s", op.name, lit.name, typ)
				add(base+"_left", typ, fmt.Sprintf("  q := %s %s x\n  q + 10", lit.text, op.sym), x, (value+10)&mask)
				add(base+"_right", typ, fmt.Sprintf("  q := x %s %s\n  q + 10", op.sym, lit.text), x, (value+10)&mask)
				add(base+"_conditional", typ, fmt.Sprintf("  q := %s %s (x > 3 ? x | x)\n  q + 10", lit.text, op.sym), x, (value+10)&mask)
				compared := uint64(1)
				if value > x {
					compared = 2
				}
				add(base+"_compared", typ, fmt.Sprintf("  (%s %s x) > x ? 2 | 1", lit.text, op.sym), x, compared)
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
				t.Errorf("%d of %d functions have another value on the native lane (abnormal %v)\n%s", failures, count, abnormal, report())
			}
		})
	}
}
