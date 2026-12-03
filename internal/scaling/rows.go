package scaling

import (
	"fmt"
	"strings"
)

// The rows: programs that are long without being deep. A shape of Shapes
// grows by functions. A row grows inside one function, by something that
// stands in a row in the source and nests nothing: guard clauses, the
// operands of a line, the calls of a line, the arms of a match. Generated
// code is made of these (a validator, a dispatcher, a table), and each of
// them was a cost that grew with the square of the row or worse
// (docs/notes/library-language-requests-2026-11.md, D47): the statements
// after an early return are put into the branch that did not return, and
// an operator holds what stands on its left, so a row in the source is a
// tree as deep as the row is long (docs/spec/10-syntax.md section 15), and
// a pass that reads what is under a node for every node reads the square
// of the row.
//
// A test compiles a row at two lengths and compares what the compiler
// counted, as for the shapes.

// Rows names the rows, in the order the tests run them.
var Rows = []string{
	"guards",
	"guards-second",
	"match-second",
	"two-paths",
	"propagations",
	"conjunction",
	"comparisons",
	"uniform-calls",
	"arms",
	"variants",
}

// Row returns the program of the named row with n terms.
func Row(row string, n int) string {
	switch row {
	case "guards":
		return Guards(n)
	case "guards-second":
		return GuardsSecond(n)
	case "match-second":
		return MatchSecond(n)
	case "two-paths":
		return TwoPaths(n)
	case "propagations":
		return Propagations(n)
	case "conjunction":
		return Conjunction(n)
	case "comparisons":
		return Comparisons(n)
	case "uniform-calls":
		return UniformCalls(n)
	case "arms":
		return Arms(n)
	case "variants":
		return Variants(n)
	}
	panic("scaling: no row " + row)
}

// body writes a function of n lines, each made by line, between head and
// tail.
func body(head string, n int, line func(i int) string, tail string) string {
	var b strings.Builder
	b.WriteString(head)
	for i := 0; i < n; i++ {
		b.WriteString(line(i))
	}
	b.WriteString(tail)
	return b.String()
}

const rowMain = "main: (): i32 = 0\n"

// Guards: guard clauses, each of which returns in its first branch.
func Guards(n int) string {
	return body("pick: (x: u32): u32 {\n", n, func(i int) string {
		return fmt.Sprintf("  x == u32(%d) ? { return u32(%d) }\n", i, i+1)
	}, "  u32(0)\n}\n") + rowMain
}

// GuardsSecond: guard clauses that return in the second branch.
func GuardsSecond(n int) string {
	return body("pick: (x: u32): u32 {\n", n, func(i int) string {
		return fmt.Sprintf("  x != u32(%d) ? { } | { return u32(%d) }\n", i, i+1)
	}, "  u32(0)\n}\n") + rowMain
}

// MatchSecond: matches on a sum whose first arm goes on and whose second
// arm returns.
func MatchSecond(n int) string {
	return "Opt: type = | None | Some: u32\n" +
		"get: (i: u32, x: u32): Opt = i == x ? .None | .Some(i)\n" +
		body("all: (x: u32): u32 {\n  s: u32 = u32(0)\n", n, func(i int) string {
			return fmt.Sprintf("  get(u32(%d), x) ? .Some(k) => { s = s + k } | .None => { return u32(%d) }\n", i, i+1)
		}, "  s\n}\n") + rowMain
}

// TwoPaths: conditionals both of whose paths go on, with a guard clause
// in the first branch of each. Past the first few, which are copied, they
// are joined through the function's cell and flag
// (docs/spec/10-syntax.md section 15), and the cell is read nowhere but
// inside them.
func TwoPaths(n int) string {
	return body("pick: (has: u32, x: u32): u32 {\n", n, func(i int) string {
		return fmt.Sprintf("  has > u32(%d) ? { x == u32(%d) ? { return u32(%d) } }\n", i, i, i+1)
	}, "  u32(0)\n}\n") + rowMain
}

// Propagations: a `try` for each line, in a function that declares the
// Result it propagates. The function forbids an effect, so the effect
// analysis reads its body (docs/spec/60-effects-allocation.md section 2),
// where every binder of a propagation is a binding in scope for the ones
// after it.
func Propagations(n int) string {
	return "Result[T, E]: type = | Ok: T | Err: E\n" +
		"step: (i: u32, x: u32): Result[u32, u32] = i == x ? .Err(i) | .Ok(i)\n" +
		body("run: (x: u32): Result[u32, u32] forbids { Os.Syscall } {\n  s: u32 = u32(0)\n", n, func(i int) string {
			return fmt.Sprintf("  v%d: u32 = try step(u32(%d), x)\n  s = s + v%d\n", i, i, i)
		}, "  .Ok(s)\n}\n") + rowMain
}

// Conjunction: one line of `&&` over two Bool parameters.
func Conjunction(n int) string {
	return "all: (a: Bool, b: Bool): Bool = a" + strings.Repeat(" && b", n) + "\n" + rowMain
}

// Comparisons: one line of `&&` whose operands compare two parameters.
// Each establishes a fact and a pair of bindings to resolve.
func Comparisons(n int) string {
	return "all: (x: u32, y: u32): Bool = x < y" + strings.Repeat(" && x < y", n) + "\n" + rowMain
}

// UniformCalls: x.inc().inc()..., one call on the result of another.
func UniformCalls(n int) string {
	return "inc: (v: u32): u32 = v + u32(1)\n" +
		"all: (x: u32): u32 = x" + strings.Repeat(".inc()", n) + "\n" + rowMain
}

// Arms: one match of n literal arms and a catch-all.
func Arms(n int) string {
	return body("pick: (x: u32): u32 {\n  x ?\n", n, func(i int) string {
		return fmt.Sprintf("    | %d => u32(%d)\n", i, i+1)
	}, "    | _ => u32(0)\n}\n") + rowMain
}

// Variants: a sum of n variants and a match with an arm for each.
func Variants(n int) string {
	return body("T: type =\n", n, func(i int) string {
		return fmt.Sprintf("  | V%d\n", i)
	}, "") + body("pick: (t: T): u32 {\n  t ?\n", n, func(i int) string {
		return fmt.Sprintf("    | .V%d => u32(%d)\n", i, i+1)
	}, "}\n") + rowMain
}
