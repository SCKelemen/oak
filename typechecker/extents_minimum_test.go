package typechecker

import (
	"slices"
	"testing"
)

// minimumLoop is a function that binds limit to the given initializer and
// reads v[i] for every i below it.
func minimumLoop(params, initializer string) string {
	return "peek: (" + params + "): u32 {\n  limit: u32 = " + initializer + "\n  t: u32 = 0\n  i: u32 = 0\n" +
		"  while i < limit {\n    t = t + u32(v[i])\n    i = i + u32(1)\n  }\n  t\n}\n"
}

// `limit: u32 = x < y ? x | y` is at most x and at most y only when each
// operand is one value: the conditional evaluates the operand it yields
// twice, once in the condition and once in the arm (docs/spec/50-borrowing.md,
// minimum through a conditional). The checker compared the operands as text
// and took `limit <= len(v)` from the length operand whatever the other
// one was, so `next() < len(v) ? next() | len(v)` bounded a loop by the
// second call's result and `v[i]` lost its check (review:
// redteam-memory-safety MS-9). In each program below an operand is not one
// value and `v[i]` under `i < limit` must keep its check.
func TestMinimumNeedsOperandsThatAreOneValue(t *testing.T) {
	const next = "COUNTER: u32 = 0\nnext: (): u32 {\n  COUNTER = COUNTER + u32(1)\n  COUNTER == u32(1) ? u32(0) | u32(7)\n}\n"
	const atomic = "A: Atomic[u32]\n"
	const global = "G: u32 = 0\nbump: (): u32 {\n  G = u32(7)\n  u32(0)\n}\n"
	tests := []struct {
		name   string
		source string
	}{
		// A call, on either side of the comparison and in each of its
		// four spellings.
		{"call on the left, <", next + minimumLoop("v: []u8", "next() < len(v) ? next() | len(v)")},
		{"call on the left, <=", next + minimumLoop("v: []u8", "next() <= len(v) ? next() | len(v)")},
		{"call on the right, >", next + minimumLoop("v: []u8", "len(v) > next() ? next() | len(v)")},
		{"call on the right, >=", next + minimumLoop("v: []u8", "len(v) >= next() ? next() | len(v)")},
		{"call as the larger operand, <", next + minimumLoop("v: []u8", "len(v) < next() ? len(v) | next()")},
		{"call as the larger operand, >", next + minimumLoop("v: []u8", "next() > len(v) ? len(v) | next()")},
		// An expression that holds a call.
		{"call in a sum", next + minimumLoop("v: []u8", "next() + u32(0) < len(v) ? next() + u32(0) | len(v)")},
		{"call under a conversion", next + minimumLoop("v: []u8", "u32(next()) < len(v) ? u32(next()) | len(v)")},
		{"call in an index", next + minimumLoop("v: []u8, c: [8]u32", "c[next()] < len(v) ? c[next()] | len(v)")},
		// An atomic cell: a load may see another thread's store, and a
		// fetch-add changes the cell itself.
		{"atomic load", atomic + minimumLoop("v: []u8", "atomic_load_relaxed(A) < len(v) ? atomic_load_relaxed(A) | len(v)")},
		{"atomic fetch-add", atomic + minimumLoop("v: []u8", "atomic_fetch_add_relaxed(A, u32(7)) < len(v) ? atomic_fetch_add_relaxed(A, u32(7)) | len(v)")},
		// A global variable, which a call may write: alone, and in an
		// expression with the call that writes it.
		{"global variable", global + minimumLoop("v: []u8", "G < len(v) ? G | len(v)")},
		{"global written by a call", global + minimumLoop("v: []u8", "G + bump() < len(v) ? G + bump() | len(v)")},
		// The other operand a literal or a bounded binding: the bound is
		// inherited from it, not from a length.
		{"call beside a literal", next + minimumLoop("v: [4]u8", "next() < u32(4) ? next() | u32(4)")},
		{"call beside a bounded binding", next + "peek: (v: [4]u8, n: u32): u32 {\n  t: u32 = 0\n  n <= u32(4) ? {\n    limit: u32 = next() < n ? next() | n\n" +
			"    i: u32 = 0\n    while i < limit {\n      t = t + u32(v[i])\n      i = i + u32(1)\n    }\n  } | {}\n  t\n}\n"},
		// A maximum is not a minimum, whatever its operands.
		{"maximum", minimumLoop("v: []u8, n: u32", "n > len(v) ? n | len(v)")},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if proven, _, _ := provenAfterCheck(t, test.source); slices.Contains(proven, "v") {
				t.Fatalf("v[i] was proven under a limit that is not a minimum of two values:\n%s", test.source)
			}
		})
	}
}

// A minimum of bindings, lengths and literals bounds the loop as before.
func TestMinimumOfPlainOperandsBoundsTheLoop(t *testing.T) {
	tests := []struct {
		name   string
		source string
	}{
		{"binding and length, <", minimumLoop("v: []u8, n: u32", "n < len(v) ? n | len(v)")},
		{"binding and length, <=", minimumLoop("v: []u8, n: u32", "n <= len(v) ? n | len(v)")},
		{"length and binding, >", minimumLoop("v: []u8, n: u32", "len(v) > n ? n | len(v)")},
		{"length and binding, >=", minimumLoop("v: []u8, n: u32", "len(v) >= n ? n | len(v)")},
		{"length as the smaller operand", minimumLoop("v: []u8, n: u32", "len(v) < n ? len(v) | n")},
		{"owned array", minimumLoop("v: [8]u8, n: u32", "n < len(v) ? n | len(v)")},
		{"binding and literal", minimumLoop("v: [4]u8, n: u32", "n < u32(4) ? n | u32(4)")},
		{"field and length", "Run: type = struct { count: u32, pad: u32 }\n" + minimumLoop("v: []u8, r: Run", "r.count < len(v) ? r.count | len(v)")},
		{"two bindings, one bounded", "peek: (v: [4]u8, n: u32, m: u32): u32 {\n  t: u32 = 0\n  n <= u32(4) ? {\n    limit: u32 = m < n ? m | n\n" +
			"    i: u32 = 0\n    while i < limit {\n      t = t + u32(v[i])\n      i = i + u32(1)\n    }\n  } | {}\n  t\n}\n"},
		{"constant global and length", "CAP: u32 = 64\n" + minimumLoop("v: []u8", "CAP < len(v) ? CAP | len(v)")},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if proven, _, _ := provenAfterCheck(t, test.source); !slices.Equal(proven, []string{"v"}) {
				t.Fatalf("proven = %v, want [v]: a minimum of plain operands bounds the loop:\n%s", proven, test.source)
			}
		})
	}
}
