package compiler

import (
	"strings"
	"testing"
)

// TestLowerBoundDoesNotSurviveAWrappingIncrement checks the lower-bound
// rule of docs/spec/50-borrowing.md ("Lower bound and subtraction"): a
// literal lower bound on a loop counter survives the loop only when the
// trailing increment cannot wrap, which needs the loop's bound plus the
// step to fit the counter's type (Oak.Extents.increment_without_wrap). The
// checker kept `16 <= i` through any loop that bounded i above, so
// `w[i - u8(16)]` was emitted unchecked although `i = i + u8(255)` takes i
// from 16 to 15 and the index to 255 of 48 (review: redteam-memory-safety
// MS-6). Each program below now keeps the check and traps.
func TestLowerBoundDoesNotSurviveAWrappingIncrement(t *testing.T) {
	cases := []struct{ name, program string }{
		{"u8 store, step 255", "main: (): i32 {\n  w: [48]u8\n  i: u8 = 16\n  while i < u8(64) {\n    w[i - u8(16)] = 7\n    i = i + u8(255)\n  }\n  i32(w[0])\n}\n"},
		// An ordinary step: i goes 16, 26, ... 246, then 246 + 10 is 0.
		{"u8 read, step 10", "main: (): i32 {\n  w: [234]u8\n  t: u32 = 0\n  i: u8 = 16\n  while i < u8(250) {\n    t = t + u32(w[i - u8(16)])\n    i = i + u8(10)\n  }\n  i32_bits_u32(t)\n}\n"},
		// A signed counter wraps to a negative number: 16 + 127 is -113.
		{"i8 store, step 127", "main: (): i32 {\n  w: [48]u8\n  i: i8 = 16\n  while i < i8(64) {\n    w[i - i8(16)] = 7\n    i = i + i8(127)\n  }\n  i32(w[0])\n}\n"},
		{"inclusive bound", "main: (): i32 {\n  w: [48]u8\n  i: u8 = 16\n  while i <= u8(63) {\n    w[i - u8(16)] = 7\n    i = i + u8(255)\n  }\n  i32(w[0])\n}\n"},
		// The lower bound left by an earlier loop's exit, and a counter
		// that is a record field.
		{"bound from a loop exit", "main: (): i32 {\n  w: [48]u8\n  i: u8 = 0\n  while i < u8(16) {\n    i = i + u8(1)\n  }\n  while i < u8(64) {\n    w[i - u8(16)] = 7\n    i = i + u8(255)\n  }\n  i32(w[0])\n}\n"},
		{"field counter", "T: type = struct { i: u8, pad: u8 }\nmain: (): i32 {\n  w: [48]u8\n  t: T = T { i: 16, pad: 0 }\n  t.i >= u8(16) ? {\n    while t.i < u8(64) {\n      w[t.i - u8(16)] = 7\n      t.i = t.i + u8(255)\n    }\n  } | {}\n  i32(w[0])\n}\n"},
	}
	for _, test := range cases {
		t.Run(test.name, func(t *testing.T) {
			if code, abnormal := buildAndRun(t, "wrapping_increment", test.program); !abnormal {
				t.Fatalf("exit = %d: the index under a counter that wrapped must keep its check and trap\n%s", code, test.program)
			}
		})
	}

	// A step that fits keeps the bound and the elision: 63 + 1 is a u8, and
	// a u32 counter under a length is below 2^32 - 1 before a step of one.
	kept := "delta: (v: [*]u8): () {\n  i: u32 = 1\n  while i < len(v) {\n    v[i - u32(1)] = v[i]\n    i = i + u32(1)\n  }\n}\n" +
		"main: (): i32 {\n  w: [48]u8\n  i: u8 = 16\n  while i < u8(64) {\n    w[i - u8(16)] = 7\n    i = i + u8(1)\n  }\n" +
		"  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }\n  delta(span(&a))\n  i32(w[0]) + i32(w[47]) + i32(a[0]) + i32(a[2])\n}\n"
	if code, abnormal := buildAndRun(t, "fitting_increment", kept); abnormal || code != 20 {
		t.Fatalf("exit = (%d, abnormal=%v), want 20", code, abnormal)
	}
	c, err := New().WithSource("kept.oak", kept).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, direct := range []string{
		"w.v[ oak_sub_u8( i, ((u8)( 16 )) ) ] = 7;",
		"( v ).base[ oak_sub_u32( i, ((u32)( 1 )) ) ] = ( v ).base[ i ]",
	} {
		if !strings.Contains(c, direct) {
			t.Fatalf("a counter whose increment fits keeps its lower bound and the elision; missing %q:\n%s", direct, c)
		}
	}
}
