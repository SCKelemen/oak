package compiler

import (
	"strings"
	"testing"
)

// TestMinimumThroughAConditionalNeedsOperandsThatAreOneValue checks the
// rule of docs/spec/50-borrowing.md ("Minimum through a conditional").
// `limit: u32 = x < y ? x | y` is at most each operand only when each is one
// value, because the conditional evaluates the operand it yields twice. The
// checker read `next() < len(v) ? next() | len(v)` as a minimum and took
// `limit <= len(v)` from the length operand, but the first call returned 0
// and the second 7, so the loop read v[4], v[5] and v[6] of a four-byte
// view unchecked (review: redteam-memory-safety MS-9). Each program below
// now keeps the check and traps.
func TestMinimumThroughAConditionalNeedsOperandsThatAreOneValue(t *testing.T) {
	// next returns 0 the first time and 7 after that; the spin keeps it
	// out of the source inliner.
	const next = "COUNTER: u32 = 0\nspin: (n: u32): u32 = n == u32(0) ? u32(0) | spin(n - u32(1))\n" +
		"next: (): u32 {\n  COUNTER = COUNTER + u32(1) + spin(u32(2))\n  COUNTER == u32(1) ? u32(0) | u32(7)\n}\n"
	const loop = "  t: u32 = 0\n  i: u32 = 0\n  while i < limit {\n    t = t + u32(v[i])\n    i = i + u32(1)\n  }\n  t\n}\n"
	const viewMain = "main: (): i32 {\n  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }\n  i32_bits_u32(peek(view(&a)))\n}\n"
	overView := func(initializer string) string {
		return "peek: (v: []u8): u32 {\n  limit: u32 = " + initializer + "\n" + loop + viewMain
	}
	cases := []struct{ name, program string }{
		{"call on the left", next + overView("next() < len(v) ? next() | len(v)")},
		{"call on the right", next + overView("len(v) >= next() ? next() | len(v)")},
		{"call as the larger operand", next + overView("len(v) < next() ? len(v) | next()")},
		{"call in a sum", next + overView("next() + u32(0) < len(v) ? next() + u32(0) | len(v)")},
		// The cell holds 0, then 7: the second fetch-add returns 7.
		{"atomic fetch-add", "A: Atomic[u32]\n" + overView("atomic_fetch_add_relaxed(A, u32(7)) < len(v) ? atomic_fetch_add_relaxed(A, u32(7)) | len(v)")},
		// bump writes G between the two reads of the operand.
		{"global written by a call", "G: u32 = 0\nspin: (n: u32): u32 = n == u32(0) ? u32(0) | spin(n - u32(1))\n" +
			"bump: (): u32 {\n  G = u32(7) + spin(u32(2))\n  u32(0)\n}\n" + overView("G + bump() < len(v) ? G + bump() | len(v)")},
		// The bound comes from the literal operand: limit < 5 was taken
		// to keep i below the four elements of an owned array.
		{"call beside a literal", next + "peek: (): u32 {\n  v: [4]u8 = [4]u8{ 1, 2, 3, 4 }\n  limit: u32 = next() < u32(4) ? next() | u32(4)\n" + loop +
			"main: (): i32 = i32_bits_u32(peek())\n"},
	}
	for _, test := range cases {
		t.Run(test.name, func(t *testing.T) {
			if code, abnormal := buildAndRun(t, "minimum_operands", test.program); !abnormal {
				t.Fatalf("exit = %d: an access under a limit that is not a minimum of two values must keep its check and trap\n%s", code, test.program)
			}
		})
	}

	// A minimum of a binding and a length bounds the loop as before: the
	// reads are direct and the program runs (1 + 2 + 3, then 1 + 2 + 3 + 4).
	kept := "peek: (v: []u8, n: u32): u32 {\n  limit: u32 = n < len(v) ? n | len(v)\n" + loop +
		"main: (): i32 {\n  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }\n  i32_bits_u32(peek(view(&a), u32(3)) + peek(view(&a), u32(9)))\n}\n"
	if code, abnormal := buildAndRun(t, "minimum_kept", kept); abnormal || code != 16 {
		t.Fatalf("exit = (%d, abnormal=%v), want 16", code, abnormal)
	}
	c, err := New().WithSource("kept.oak", kept).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(c, "( v ).base[ i ]") || strings.Contains(c, "oak_view_index_u8( ") {
		t.Fatalf("a minimum of a binding and a length keeps the elision of v[i]:\n%s", c)
	}
}
