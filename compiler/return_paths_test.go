package compiler

import (
	"fmt"
	"strings"
	"testing"
)

// Returns in conditionals more than one arm of which goes on
// (parser/return_paths.go; docs/spec/10-syntax.md sections 2e and 15). A
// body with a few of them has the statements after each copied into its
// arms, and a body with many has them joined: the returns set the
// function's cell and flag and a test of the flag follows the conditional.
// Whichever the lowering does, a return leaves the function with its
// value, what stood before it has run once and what stands after it has
// not. Each function below is written twice, short enough to be copied and
// long enough to be joined, and is run in the interpreter and as a built
// program against what the source says.

// The trace is a number that each call of mark folds its digit into, so
// two runs that mark the same digits in the same order end with the same
// trace and any other run with another.
const pathsPrelude = `
trace: u64 = 0
mark: (digit: u32): u32 {
  trace = (trace * u64(31) + u64(digit)) % u64(1000000007)
  digit
}
Maybe: type = None | Some: u32
value: (m: Maybe): u32 = m ? .None => u32(0) | .Some(v) => v + u32(1)
`

// folded is the trace after marking the digits.
func folded(digits ...uint64) uint64 {
	var trace uint64
	for _, digit := range digits {
		trace = (trace*31 + digit) % 1000000007
	}
	return trace
}

// pathCase is one function of n conditionals, the calls of it that are
// checked, and what each returns and marks.
type pathCase struct {
	name string
	// define writes the function, named name_n.
	define func(name string, n int) string
	// calls gives, for n, the argument lists to call it with.
	calls func(n int) []string
	// want is what the call returns and the trace it leaves.
	want func(n int, args []uint64) (result uint64, trace uint64)
	// unit marks a function without a value: the call is a statement and
	// the result is read from the trace alone.
	unit bool
}

// body writes a function: its signature, the statements it begins with,
// n lines and its last statement.
func body(signature, first string, n int, line func(i int) string, tail string) string {
	var b strings.Builder
	b.WriteString(signature + " {\n" + first)
	for i := 0; i < n; i++ {
		b.WriteString(line(i) + "\n")
	}
	b.WriteString(tail + "\n}\n")
	return b.String()
}

// pairs are argument lists (has, x) around the ends of a row of n.
func pairs(n int) []string {
	var calls []string
	for _, has := range []int{0, 1, n / 2, n - 1, n, n + 1} {
		for _, x := range []int{0, 1, n / 2, n - 1, n} {
			calls = append(calls, fmt.Sprintf("u32(%d), u32(%d)", has, x))
		}
	}
	return calls
}

var pathCases = []pathCase{
	{
		name: "optional",
		define: func(name string, n int) string {
			return body(name+": (has: u32, x: u32): u32", "", n, func(i int) string {
				return fmt.Sprintf("  has > u32(%d) ? { _ = mark(u32(1)); x == u32(%d) ? { return mark(u32(%d)) }; _ = mark(u32(2)) }", i, i, i+3)
			}, "  mark(u32(9))")
		},
		calls: pairs,
		want: func(n int, a []uint64) (uint64, uint64) {
			var digits []uint64
			for i := uint64(0); i < uint64(n); i++ {
				if a[0] > i {
					digits = append(digits, 1)
					if a[1] == i {
						return i + 3, folded(append(digits, i+3)...)
					}
					digits = append(digits, 2)
				}
			}
			return 9, folded(append(digits, 9)...)
		},
	},
	{
		name: "either",
		define: func(name string, n int) string {
			return body(name+": (a: u32, b: u32): u32", "  s: u32 = u32(0)\n", n, func(i int) string {
				return fmt.Sprintf("  a > u32(%d) ? { b == u32(%d) ? { return s + u32(100) } } | { s = s + u32(1); _ = mark(u32(4)) }", i, i)
			}, "  s")
		},
		calls: pairs,
		want: func(n int, a []uint64) (uint64, uint64) {
			var s uint64
			var digits []uint64
			for i := uint64(0); i < uint64(n); i++ {
				if a[0] > i {
					if a[1] == i {
						return s + 100, folded(digits...)
					}
				} else {
					s++
					digits = append(digits, 4)
				}
			}
			return s, folded(digits...)
		},
	},
	{
		name: "without",
		unit: true,
		define: func(name string, n int) string {
			return body(name+": (has: u32, x: u32): ()", "", n, func(i int) string {
				return fmt.Sprintf("  has > u32(%d) ? { x == u32(%d) ? { _ = mark(u32(%d)); return }; _ = mark(u32(2)) }", i, i, i+3)
			}, "  _ = mark(u32(9))")
		},
		calls: pairs,
		want: func(n int, a []uint64) (uint64, uint64) {
			var digits []uint64
			for i := uint64(0); i < uint64(n); i++ {
				if a[0] > i {
					if a[1] == i {
						return 0, folded(append(digits, i+3)...)
					}
					digits = append(digits, 2)
				}
			}
			return 0, folded(append(digits, 9)...)
		},
	},
	{
		name: "arms",
		define: func(name string, n int) string {
			return body(name+": (x: u32, y: u32): u32", "", n, func(i int) string {
				return fmt.Sprintf("  x ? | %d => { y == u32(%d) ? { return mark(u32(5)) }; _ = mark(u32(1)) } | %d => { return mark(u32(6)) } | _ => { _ = mark(u32(2)) }", 2*i, i, 2*i+1)
			}, "  mark(u32(9))")
		},
		calls: func(n int) []string {
			var calls []string
			for _, x := range []int{0, 1, 2, 3, n, 2*n - 2, 2*n - 1, 2 * n} {
				for _, y := range []int{0, 1, n/2 - 1, n - 1, n} {
					calls = append(calls, fmt.Sprintf("u32(%d), u32(%d)", x, y))
				}
			}
			return calls
		},
		want: func(n int, a []uint64) (uint64, uint64) {
			var digits []uint64
			for i := uint64(0); i < uint64(n); i++ {
				switch a[0] {
				case 2 * i:
					if a[1] == i {
						return 5, folded(append(digits, 5)...)
					}
					digits = append(digits, 1)
				case 2*i + 1:
					return 6, folded(append(digits, 6)...)
				default:
					digits = append(digits, 2)
				}
			}
			return 9, folded(append(digits, 9)...)
		},
	},
	{
		name: "deferred",
		define: func(name string, n int) string {
			return body(name+": (has: u32, x: u32): u32", "  defer _ = mark(u32(7))\n", n, func(i int) string {
				return fmt.Sprintf("  has > u32(%d) ? { x == u32(%d) ? { return mark(u32(%d)) } }", i, i, i+10)
			}, "  mark(u32(9))")
		},
		calls: pairs,
		want: func(n int, a []uint64) (uint64, uint64) {
			for i := uint64(0); i < uint64(n); i++ {
				if a[0] > i && a[1] == i {
					return i + 10, folded(i+10, 7)
				}
			}
			return 9, folded(9, 7)
		},
	},
	{
		name: "looped",
		define: func(name string, n int) string {
			return body(name+": (has: u32, x: u32): u32", "", n, func(i int) string {
				return fmt.Sprintf("  has > u32(%d) ? {\n    j: u32 = u32(%d)\n    while j < u32(%d) {\n      j == x ? { return mark(j + u32(3)) }\n      j = j + u32(1)\n    }\n  }", i, i, i+1)
			}, "  mark(u32(2))")
		},
		calls: pairs,
		want: func(n int, a []uint64) (uint64, uint64) {
			for i := uint64(0); i < uint64(n); i++ {
				if a[0] > i && a[1] == i {
					return i + 3, folded(i + 3)
				}
			}
			return 2, folded(2)
		},
	},
	{
		name: "blocked",
		define: func(name string, n int) string {
			return body(name+": (has: u32, x: u32): u32", "", n, func(i int) string {
				return fmt.Sprintf("  {\n    has > u32(%d) ? { x == u32(%d) ? { return mark(u32(%d)) } }\n    _ = mark(u32(1))\n  }", i, i, i+3)
			}, "  mark(u32(2))")
		},
		calls: pairs,
		want: func(n int, a []uint64) (uint64, uint64) {
			var digits []uint64
			for i := uint64(0); i < uint64(n); i++ {
				if a[0] > i && a[1] == i {
					return i + 3, folded(append(digits, i+3)...)
				}
				digits = append(digits, 1)
			}
			return 2, folded(append(digits, 2)...)
		},
	},
	{
		// A result that is no scalar: its conditionals are copied however
		// many they are.
		name: "sum",
		define: func(name string, n int) string {
			return body(name+"_m: (has: u32, x: u32): Maybe", "", n, func(i int) string {
				return fmt.Sprintf("  has > u32(%d) ? { x == u32(%d) ? { return .Some(mark(u32(%d))) } }", i, i, i+3)
			}, "  .None") + name + ": (has: u32, x: u32): u32 = value(" + name + "_m(has, x))\n"
		},
		calls: pairs,
		want: func(n int, a []uint64) (uint64, uint64) {
			for i := uint64(0); i < uint64(n); i++ {
				if a[0] > i && a[1] == i {
					return i + 4, folded(i + 3)
				}
			}
			return 0, folded()
		},
	},
}

// TestReturnsFromConditionalsOfTwoPaths runs each function with 2
// conditionals, which are copied, and with 9, which pass what the body may
// copy and are joined (a result that is no scalar: copied, so 7), in the
// interpreter and built to C.
func TestReturnsFromConditionalsOfTwoPaths(t *testing.T) {
	var defs, main strings.Builder
	defs.WriteString(pathsPrelude)
	main.WriteString("main: (): i32 {\n")
	for _, test := range pathCases {
		for _, n := range []int{2, 9} {
			if test.name == "sum" && n == 9 {
				n = 7
			}
			name := fmt.Sprintf("%s_%d", test.name, n)
			definition := test.define(name, n)
			var checks strings.Builder
			for _, call := range test.calls(n) {
				var args []uint64
				for _, arg := range strings.Split(call, ", ") {
					var value uint64
					fmt.Sscanf(arg, "u32(%d)", &value)
					args = append(args, value)
				}
				result, trace := test.want(n, args)
				if test.unit {
					fmt.Fprintf(&checks, "  trace = u64(0)\n  %s(%s)\n  assert(trace == u64(%d))\n", name, call, trace)
				} else {
					fmt.Fprintf(&checks, "  trace = u64(0)\n  assert(%s(%s) == u32(%d) && trace == u64(%d))\n", name, call, result, trace)
				}
			}
			t.Run(name, func(t *testing.T) {
				source := pathsPrelude + definition + "main: (): i32 {\n" + checks.String() + "  42\n}\n"
				// A return in a loop sets the flag whatever the body is.
				if joined := strings.Contains(lowered(t, source, name), "return__done"); test.name != "looped" && joined != (n > 2 && test.name != "sum") {
					t.Errorf("joined through the flag: %v", joined)
				}
				if got := interpretChecked(t, source); got != 42 {
					t.Fatalf("the interpreter returned %d", got)
				}
			})
			defs.WriteString(definition)
			main.WriteString(checks.String())
		}
	}
	if t.Failed() {
		return
	}
	if got := buildAndReturn(t, "return_paths", defs.String()+main.String()+"  42\n}\n"); got != 42 {
		t.Fatalf("the built program returned %d", got)
	}
}

// lowered is the body of a function of a source as the parser lowered it.
func lowered(t *testing.T, source, function string) string {
	t.Helper()
	tree, err := New().WithSource("paths.oak", source).Parse().Get()
	if err != nil {
		t.Fatalf("parse: %v", err)
	}
	for _, statement := range tree.Root.Statements {
		if text := statement.String(); strings.Contains(text, "fn "+function+"(") {
			return text
		}
	}
	t.Fatalf("no function %s in the tree", function)
	return ""
}
