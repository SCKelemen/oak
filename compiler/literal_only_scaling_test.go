package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/typechecker"
)

// literalOnlyLine is a long line of n additions, where the question "is this
// operand built from literals alone" is asked: in the body of a function, or
// as the claim of a static assertion. A line of operators parses as a
// left-deep tree, n operators deep.
func literalOnlyLine(shape string, n int) string {
	line := func(first, term string) string {
		var b strings.Builder
		b.WriteString(first)
		for i := 0; i < n; i++ {
			b.WriteString("+")
			b.WriteString(term)
		}
		return b.String()
	}
	function := func(first, term string) string {
		return "main: (): i32 {\n  x: u64 = u64(1)\n  total: u64 = " + line(first, term) + "\n  total > x ? 0 | 1\n}\n"
	}
	switch shape {
	case "literals":
		return function("1", "1")
	case "a name, then literals":
		return function("x", "1")
	case "names":
		return function("x", "x")
	case "a claim over literals":
		return fmt.Sprintf("static_assert(%s == %d)\n\nmain: (): i32 = 0\n", line("1", "1"), n+1)
	case "a claim that begins with a size":
		return fmt.Sprintf("static_assert(%s == u32(%d))\n\nmain: (): i32 = 0\n", line("size_of[u32]()", "1"), n+4)
	}
	panic("unknown shape " + shape)
}

// TestLiteralOnlyQuestionIsLinearInABuild holds the cost of the literal-only
// question through a whole build to C: the checker asks it, the static
// assertions ask it and their own form of it (isUntyped) of every part of a
// claim, and the C backend asks it of every operator it emits. Each walked
// a long operand once for every operator above it. The count is the nodes
// the two questions visit, which depends on the program alone. For 1,000
// and 2,000 additions it was
//
//	literals                         1,003,005 and 4,006,005
//	a name, then literals            1,502,504 and 6,005,004
//	names                            1,502,504 and 6,005,004
//	a claim over literals            1,007,006 and 4,014,006
//	a claim that begins with a size  1,004,005 and 4,008,005
//
// and is between 5,003 and 8,006 for 1,000 and twice that for 2,000. A line
// twice as long may cost at most 2.5 times as much.
func TestLiteralOnlyQuestionIsLinearInABuild(t *testing.T) {
	visits := func(source string) uint64 {
		t.Helper()
		before := typechecker.LiteralOnlyVisits() + untypedVisits.Load()
		if _, err := New().WithSource("main.oak", source).EmitC().Get(); err != nil {
			t.Fatalf("the program is rejected: %v", err)
		}
		return typechecker.LiteralOnlyVisits() + untypedVisits.Load() - before
	}
	for _, shape := range []string{
		"literals",
		"a name, then literals",
		"names",
		"a claim over literals",
		"a claim that begins with a size",
	} {
		t.Run(shape, func(t *testing.T) {
			const n = 1000
			small := visits(literalOnlyLine(shape, n))
			large := visits(literalOnlyLine(shape, 2*n))
			t.Logf("nodes visited: %d for %d additions, %d for %d (%.2fx)", small, n, large, 2*n, float64(large)/float64(small))
			if small == 0 {
				t.Fatalf("the question visited no node for %d additions: the counter is not counting", n)
			}
			if 10*large > 25*small {
				t.Fatalf("%d nodes visited for %d additions and %d for %d: more than 2.5 times as many for twice the line", large, 2*n, small, n)
			}
		})
	}
}
