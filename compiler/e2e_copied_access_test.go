package compiler

import (
	"strings"
	"testing"
)

// TestCopiedAccessKeepsItsCheck checks the rule of docs/spec/50-borrowing.md
// ("One position, several copies"). The parser copies a deferred statement
// before every exit of its block and leaves the original at the block's end,
// and copies the rest of a block into every arm that does not return. The
// copies share a source position, and the checker recorded a proof by
// position: the copy under `i < len(s)` was proven, and the backend then
// emitted every copy unchecked. With i past the end only the unguarded copy
// runs, and it wrote or read outside the array (review:
// redteam-memory-safety MS-3). Now a position keeps its check unless every
// copy is proven, so each program below traps.
func TestCopiedAccessKeepsItsCheck(t *testing.T) {
	const loopHead = "  n: u32 = 0\n  while n < u32(1) {\n"
	const loopTail = "    n = n + u32(1)\n  }\n"
	const storeMain = "main: (): i32 {\n  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }\n  poke(span(&a), IDX)\n  i32(a[0])\n}\n"
	cases := []struct{ name, program string }{
		{"deferred store before a break", "IDX: u32 = 6\npoke: (s: [*]u8, i: u32): () {\n" + loopHead +
			"    defer s[i] = 9\n    i < len(s) ? { break }\n" + loopTail + "}\n" + storeMain},
		{"deferred call before a return", "IDX: u32 = 6\nSINK: u32 = 0\nnote: (b: u8): () { SINK = SINK + u32(b) }\n" +
			"peek: (v: []u8, i: u32): () {\n" + loopHead + "    defer note(v[i])\n    i < len(v) ? { return }\n" + loopTail + "}\n" +
			"main: (): i32 {\n  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }\n  peek(view(&a), IDX)\n  i32_bits_u32(SINK)\n}\n"},
		{"guard after the exit", "IDX: u32 = 6\npoke: (s: [*]u8, i: u32, c: Bool): () {\n" + loopHead +
			"    defer s[i] = 9\n    c ? { break }\n    assert(i < len(s))\n" + loopTail + "}\n" +
			"main: (): i32 {\n  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }\n  poke(span(&a), IDX, IDX == u32(6))\n  i32(a[0])\n}\n"},
		{"rest of a block after a return", "IDX: u32 = 6\nspin: (n: u32): u32 = n == u32(0) ? u32(0) | spin(n - u32(1))\n" +
			"get: (v: []u8, i: u32, c: Bool): u8 {\n  z: u32 = spin(u32(1))\n" +
			"  i < len(v) ? { c ? { return u8_trunc_u32(z + u32(7)) } | {} } | {}\n  v[i]\n}\n" +
			"main: (): i32 {\n  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }\n  i32(get(view(&a), IDX, IDX == u32(0)))\n}\n"},
		// The construction Slot(i) is discharged by position as an access
		// is proven: the copy at the end of the body constructed Slot(999)
		// with no guard, and TABLE[999] was read unchecked.
		{"deferred refinement construction", "Slot: type = u16 where value < u16(4)\nTABLE: [4]u8 = [4]u8{ 1, 2, 3, 4 }\n" +
			"get: (i: Slot): u8 = TABLE[i]\nIDX: u16 = 999\nSINK: u32 = 0\nnote: (s: Slot): () { SINK = SINK + u32(get(s)) }\n" +
			"peek: (i: u16): () {\n" + loopHead + "    defer note(Slot(i))\n    i < u16(4) ? { break }\n" + loopTail + "}\n" +
			"main: (): i32 {\n  peek(IDX)\n  i32_bits_u32(SINK)\n}\n"},
	}
	for _, test := range cases {
		t.Run(test.name, func(t *testing.T) {
			if code, abnormal := buildAndRun(t, "copied_access", test.program); !abnormal {
				t.Fatalf("exit = %d: the copy no guard dominates must keep its check and trap\n%s", code, test.program)
			}
		})
	}

	// With the guard around the loop both copies are in range: the check is
	// still removed from both, and the program runs.
	kept := "IDX: u32 = 2\npoke: (s: [*]u8, i: u32): () {\n  i < len(s) ? {\n  " + loopHead +
		"      defer s[i] = 9\n      n == u32(0) ? { break }\n  " + loopTail + "  } | { }\n}\n" +
		"main: (): i32 {\n  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }\n  poke(span(&a), IDX)\n  i32(a[2])\n}\n"
	if code, abnormal := buildAndRun(t, "copied_access_kept", kept); abnormal || code != 9 {
		t.Fatalf("exit = (%d, abnormal=%v), want 9", code, abnormal)
	}
	c, err := New().WithSource("kept.oak", kept).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if got := strings.Count(c, "( s ).base[ i ] = 9;"); got != 2 {
		t.Fatalf("%d direct stores, want 2: both copies are under the guard and keep their elision:\n%s", got, c)
	}
}
