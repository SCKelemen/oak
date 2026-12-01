// Package scaling writes the programs the scaling tests grow: six shapes of
// n functions with no imports, in which every binding and signature is
// fully annotated. A test compiles a shape at two sizes and compares what
// the compiler counted (internal/stats): a count that grows faster than the
// program is a cost that is not linear in it.
//
// The shapes are the ones the v1 readiness review measured with
// (docs/notes/v1-roadmap-2026-12/performance-measurement.md, table A2).
// Each isolates one way a declaration can depend on the rest of a program:
// a call to an earlier function, none, a view and a record, a call to a
// later function, a type parameter, a package-level binding.
package scaling

import (
	"fmt"
	"strings"
)

// Shapes names the six shapes, in the order the tests run them.
var Shapes = []string{"chain", "flat", "span", "forward", "generic", "constants"}

// Program returns the program of the named shape with n functions.
func Program(shape string, n int) string {
	switch shape {
	case "chain":
		return Chain(n)
	case "flat":
		return Flat(n)
	case "span":
		return Span(n)
	case "forward":
		return Forward(n)
	case "generic":
		return Generic(n)
	case "constants":
		return Constants(n)
	}
	panic("scaling: no shape " + shape)
}

// multiplier is the constant the i-th function multiplies by: distinct in
// each, so that no two bodies are the same text.
func multiplier(i int) uint64 {
	return uint64(6364136223846793005) + 2*uint64(i)
}

// loop is the body the first four shapes share up to its last line: a
// local, a counted loop, arithmetic at two widths.
func loop(b *strings.Builder, i int, factor string) {
	fmt.Fprintf(b, `fx%d: (x: u64): u64 {
  acc: u64 = x
  i: u32 = u32(0)
  while i < u32(4) {
    acc = acc * %s + u64(i)
    i = i + u32(1)
  }
`, i, factor)
}

// Chain: each function calls the one declared before it.
func Chain(n int) string {
	var b strings.Builder
	b.WriteString("fx0: (x: u64): u64 = x * u64(3) + u64(1)\n")
	for i := 1; i < n; i++ {
		loop(&b, i, fmt.Sprintf("u64(%d)", multiplier(i)))
		fmt.Fprintf(&b, "  acc > u64(%d) ? acc ^ fx%d(x) | acc + u64(%d)\n}\n", i, i-1, i)
	}
	fmt.Fprintf(&b, "main: (): i32 {\n  r: u64 = fx%d(u64(7))\n  (r & u64(1)) == u64(0) ? 0 | 1\n}\n", n-1)
	return b.String()
}

// Flat: independent leaf functions.
func Flat(n int) string {
	var b strings.Builder
	for i := 0; i < n; i++ {
		loop(&b, i, fmt.Sprintf("u64(%d)", multiplier(i)))
		fmt.Fprintf(&b, "  acc > u64(%d) ? acc ^ x | acc + u64(%d)\n}\n", i, i)
	}
	fmt.Fprintf(&b, "main: (): i32 {\n  r: u64 = fx0(u64(7)) + fx%d(u64(9))\n  (r & u64(1)) == u64(0) ? 0 | 1\n}\n", n-1)
	return b.String()
}

// Span: functions over a view, indexed under a loop bound, and a record.
func Span(n int) string {
	var b strings.Builder
	b.WriteString("P: type = struct { a: u64, b: u32 }\n")
	for i := 0; i < n; i++ {
		fmt.Fprintf(&b, `g%d: (src: []u8, p: P): u64 {
  acc: u64 = p.a + u64(%d)
  at: u32 = u32(0)
  while at < len(src) {
    acc = (acc ^ u64(src[at])) * u64(1099511628211)
    at = at + u32(1)
  }
  acc + u64(p.b)
}
`, i, i)
	}
	b.WriteString("main: (): i32 {\n  data: [4]u8 = [u8(1), u8(2), u8(3), u8(4)]\n  src: []u8 = view(&data)\n  p: P = P { a: u64(1), b: u32(2) }\n")
	fmt.Fprintf(&b, "  r: u64 = g0(src, p) + g%d(src, p)\n  (r & u64(1)) == u64(0) ? 0 | 1\n}\n", n-1)
	return b.String()
}

// Forward: each function calls the one declared after it.
func Forward(n int) string {
	var b strings.Builder
	for i := 0; i < n-1; i++ {
		loop(&b, i, fmt.Sprintf("u64(%d)", multiplier(i)))
		fmt.Fprintf(&b, "  acc > u64(%d) ? acc ^ fx%d(x) | acc + u64(%d)\n}\n", i, i+1, i)
	}
	fmt.Fprintf(&b, "fx%d: (x: u64): u64 = x * u64(3) + u64(1)\n", n-1)
	b.WriteString("main: (): i32 {\n  r: u64 = fx0(u64(7))\n  (r & u64(1)) == u64(0) ? 0 | 1\n}\n")
	return b.String()
}

// Generic: functions of one type parameter with a local of that type, each
// called once.
func Generic(n int) string {
	var b strings.Builder
	for i := 0; i < n; i++ {
		result := "first"
		if i%2 != 0 {
			result = "second"
		}
		fmt.Fprintf(&b, "gx%d[T]: (x: T, y: T): T {\n  first: T = x\n  second: T = y\n  %s\n}\n", i, result)
	}
	b.WriteString("main: (): i32 {\n  r: u64 = u64(0)\n")
	for i := 0; i < n; i++ {
		fmt.Fprintf(&b, "  r = r + gx%d(u64(%d), u64(1))\n", i, i)
	}
	b.WriteString("  (r & u64(1)) == u64(0) ? 0 | 1\n}\n")
	return b.String()
}

// Constants: the chain, with one package-level constant for each function,
// read by that function inside its loop. The program has n functions and n
// constants.
func Constants(n int) string {
	var b strings.Builder
	for i := 0; i < n; i++ {
		fmt.Fprintf(&b, "K%d: u64 = u64(%d)\n", i, multiplier(i))
	}
	b.WriteString("fx0: (x: u64): u64 = x * u64(3) + K0\n")
	for i := 1; i < n; i++ {
		loop(&b, i, fmt.Sprintf("K%d", i))
		fmt.Fprintf(&b, "  acc > u64(%d) ? acc ^ fx%d(x) | acc + u64(%d)\n}\n", i, i-1, i)
	}
	fmt.Fprintf(&b, "main: (): i32 {\n  r: u64 = fx%d(u64(7))\n  (r & u64(1)) == u64(0) ? 0 | 1\n}\n", n-1)
	return b.String()
}
