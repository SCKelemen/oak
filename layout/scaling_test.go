package layout

import (
	"runtime/debug"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/scanner"
)

// Normalization is linear in its input (road map A14, review
// `syntax-frontend` F8). Each `fn` of `fn(fn(fn(...)))` asked where the
// group after it ends, and was answered by walking the group, so the time
// to normalize a file was the square of its nesting: 80 KB of `fn(` took
// six seconds, 80 KB of `a: (` three, 240 KB of `struct {` nine. Seconds
// mean little on a machine that is busy, so the pass counts the tokens it
// steps over, its loop and its scans together, and the test holds the count
// for an input twice as long under two and a half times the count for the
// input. parser/scaling_test.go holds the scanner and the parser.
func TestNormalizationIsLinear(t *testing.T) {
	const (
		units = 5000
		bound = 2.5
	)
	repeat := strings.Repeat
	for _, input := range []struct {
		name  string
		build func(n int) string
	}{
		// The generators the review timed, by the names of its probes.
		{"fn_nested", func(n int) string { return "x := " + repeat("fn(", n) + repeat(")", n) + "\n" }},
		{"fn_open", func(n int) string { return "x := " + repeat("fn(", n) + "\n" }},
		{"colon_paren", func(n int) string { return repeat("a: (", n) + "\n" }},
		{"struct_open", func(n int) string { return "x: " + repeat("struct { a: ", n) + "\n" }},
		{"amp_chain", func(n int) string { return "x := " + repeat("&", n) + "y\n" }},
		{"garbage_close", func(n int) string { return repeat(")", n) }},
		{"slash_star", func(n int) string { return repeat("/*", n) }},
		{"string_join", func(n int) string { return "x: string = \"a\"" + repeat(" + \"a\"", n) + "\n" }},
		{"cond_chain", func(n int) string { return "x := " + repeat("a ? ", n) + "1\n" }},
		{"qmark_line", func(n int) string { return repeat("a ? ", n) + "\n" }},
		// The same shapes closed, and the spans a type is made of: a scan
		// that succeeds must not be repeated either.
		{"annotations", func(n int) string { return repeat("a: (", n) + "u8" + repeat(")", n) + "\n" }},
		{"struct types", func(n int) string { return "x: " + repeat("struct { a: ", n) + "u8" + repeat(" }", n) + "\n" }},
		{"slice types", func(n int) string { return "x: " + repeat("[]", n) + "u8\n" }},
		{"function types", func(n int) string { return "x: " + repeat("(u8) -> ", n) + "u8\n" }},
		{"intersections", func(n int) string { return "x: " + repeat("A & ", n) + "A\n" }},
		{"annotations of values", func(n int) string { return repeat("a: (", n) + "fn" + repeat(")", n) + "\n" }},
		{"calls", func(n int) string { return repeat("f(", n) + "1" + repeat(")", n) + "\n" }},
		{"function literals with bodies", func(n int) string { return "x := " + repeat("fn() { ", n) + repeat("}", n) + "\n" }},
		{"functions", func(n int) string { return repeat("f: (a: u8, b: u8): u8\n  a\n", n) }},
	} {
		t.Run(input.name, func(t *testing.T) {
			once := New(scanner.New(input.build(units))).steps
			twice := New(scanner.New(input.build(2 * units))).steps
			if once == 0 || float64(twice) > bound*float64(once) {
				t.Errorf("%d steps for %d units and %d for %d, %.2f times as many (the bound is %.1f)",
					once, units, twice, 2*units, float64(twice)/float64(once), bound)
			}
		})
	}
}

// The scans do not recurse: a group nested as deep as a file is long is
// stepped over like any other, on a stack of 4 MiB. The scans before these
// called themselves once for each level, in a group and in a type that ends
// in another type, and a Go stack overflow cannot be recovered.
func TestNormalizationDoesNotRecurse(t *testing.T) {
	const depth = 1 << 17
	previous := debug.SetMaxStack(4 << 20)
	defer debug.SetMaxStack(previous)
	for name, source := range map[string]string{
		"parentheses":    "x: " + strings.Repeat("(", depth) + "u8" + strings.Repeat(")", depth) + "\n",
		"slice types":    "x: " + strings.Repeat("[]", depth) + "u8\n",
		"function types": "x: " + strings.Repeat("(u8) -> ", depth) + "u8\n",
		"intersections":  "x: " + strings.Repeat("A & ", depth) + "A\n",
		"brackets":       strings.Repeat("[", depth),
	} {
		if tokens := New(scanner.New(source)); tokens.steps > 4*len(tokens.tokens) {
			t.Errorf("%s: %d steps over %d tokens, nested %d deep", name, tokens.steps, len(tokens.tokens), depth)
		}
	}
}
