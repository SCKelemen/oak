package typechecker

import (
	"slices"
	"strings"
	"testing"
)

// A literal lower bound on a loop counter survives the loop only when the
// trailing increment cannot wrap (docs/spec/50-borrowing.md, lower bound and
// subtraction; Oak.Extents.increment_without_wrap: i < U and U + c <= 2^w).
// The checker kept `16 <= i` through any loop that bounded i above, so
// `w[i - 16]` lost its check although `i = i + u8(255)` takes i from 16 to
// 15 and the index to 255 (review: redteam-memory-safety MS-6). In each
// program below the access w[i - K] must keep its check.
func TestLowerBoundDiesWhenTheIncrementMayWrap(t *testing.T) {
	// counted is `i: T = 16`, `while i < T(64)`, `w[i - T(16)] = 7`, and the
	// given step, for a counter type T whose literals are spelled lit(n).
	counted := func(typ string, lit func(string) string, step string) string {
		return "main: (): i32 {\n  w: [48]u8\n  i: " + typ + " = 16\n  while i < " + lit("64") + " {\n    w[i - " + lit("16") + "] = 7\n    i = i + " + step + "\n  }\n  0\n}\n"
	}
	cast := func(typ string) func(string) string {
		return func(n string) string { return typ + "(" + n + ")" }
	}
	bare := func(n string) string { return n }
	tests := []struct {
		name   string
		source string
	}{
		// Every counter width and signedness: the step is the largest
		// value of the type, so 16 + step wraps to 15 (unsigned) or to a
		// negative number (signed).
		{"u8", counted("u8", cast("u8"), "u8(255)")},
		{"u16", counted("u16", cast("u16"), "u16(65535)")},
		{"u32", counted("u32", cast("u32"), "u32(4294967295)")},
		{"i8", counted("i8", cast("i8"), "i8(127)")},
		{"i16", counted("i16", cast("i16"), "i16(32767)")},
		{"i32", counted("i32", bare, "2147483647")},
		{"i64", counted("i64", cast("i64"), "i64(9223372036854775807)")},
		// An ordinary step wraps too when the bound is near the top of
		// the type: 246 + 10 is 0 in u8.
		{"u8 step 10 under 250", "main: (): i32 {\n  w: [234]u8\n  i: u8 = 16\n  while i < u8(250) {\n    w[i - u8(16)] = 7\n    i = i + u8(10)\n  }\n  0\n}\n"},
		// The other spellings of the bound and of the increment.
		{"inclusive bound", strings.Replace(counted("u8", cast("u8"), "u8(255)"), "i < u8(64)", "i <= u8(63)", 1)},
		{"reversed bound and sum", strings.Replace(strings.Replace(counted("u8", cast("u8"), "u8(255)"), "i < u8(64)", "u8(64) > i", 1), "i = i + u8(255)", "i = u8(255) + i", 1)},
		// The comparison is made at u32, so it does not keep a u8 counter
		// below 255: after 255 the counter is 0 and `16 <= i` is false.
		{"bound compared at a wider type", "main: (): i32 {\n  w: [284]u8\n  i: u8 = 16\n  while i < u32(300) {\n    w[i - u8(16)] = 7\n    i = i + u8(1)\n  }\n  0\n}\n"},
		{"field counter", "T: type = struct { i: u8, pad: u8 }\nmain: (): i32 {\n  w: [48]u8\n  t: T = T { i: 16, pad: 0 }\n  t.i >= u8(16) ? {\n    while t.i < u8(64) {\n      w[t.i - u8(16)] = 7\n      t.i = t.i + u8(255)\n    }\n  } | {}\n  0\n}\n"},
		// The lower bound from a loop's exit and from a guard, not from
		// the initializer.
		{"bound from a loop exit", "main: (): i32 {\n  w: [48]u8\n  i: u8 = 0\n  while i < u8(16) {\n    i = i + u8(1)\n  }\n  while i < u8(64) {\n    w[i - u8(16)] = 7\n    i = i + u8(255)\n  }\n  0\n}\n"},
		{"bound from a guard", "fill: (i0: u8): i32 {\n  w: [48]u8\n  i: u8 = i0\n  i >= u8(16) ? {\n    while i < u8(64) {\n      w[i - u8(16)] = 7\n      i = i + u8(255)\n    }\n  } | {}\n  0\n}\n"},
		// A bound that is a length: a u32 counter under `i < len(w)` may
		// be anything below 2^32 - 1, so only a step of one is safe, and a
		// narrow counter under a length is not bounded below its own top.
		{"length bound, step wraps", "fill: (w: [*]u8): () {\n  i: u32 = 16\n  while i < len(w) {\n    w[i - u32(16)] = 7\n    i = i + u32(4294967295)\n  }\n}\n"},
		{"length bound, step two", "fill: (w: [*]u8): () {\n  i: u32 = 16\n  while i < len(w) {\n    w[i - u32(16)] = 7\n    i = i + u32(2)\n  }\n}\n"},
		{"binding bound, step two", "fill: (w: [*]u8, n: u32): () {\n  i: u32 = 16\n  while i < n && i < len(w) {\n    w[i - u32(16)] = 7\n    i = i + u32(2)\n  }\n}\n"},
		{"narrow counter under a length", "fill: (w: [*]u8): () {\n  i: u8 = 16\n  while i < len(w) {\n    w[i - u8(16)] = 7\n    i = i + u8(1)\n  }\n}\n"},
		// The shapes that already killed the bound and must go on doing so:
		// a decrement, a step that is a variable or a global, and a
		// counter written twice in the body.
		{"decrement", strings.Replace(counted("u32", cast("u32"), "u32(1)"), "i = i + u32(1)", "i = i - u32(1)", 1)},
		{"variable step", "main: (): i32 {\n  w: [48]u8\n  step: u8 = 255\n  i: u8 = 16\n  while i < u8(64) {\n    w[i - u8(16)] = 7\n    i = i + step\n  }\n  0\n}\n"},
		{"global step", "STEP: u8 = 255\n" + counted("u8", cast("u8"), "STEP")},
		{"two updates", "main: (): i32 {\n  w: [48]u8\n  i: u8 = 16\n  while i < u8(64) {\n    i = i + u8(255)\n    w[i - u8(16)] = 7\n    i = i + u8(1)\n  }\n  0\n}\n"},
		{"second update in an arm", "FLAG: u32 = 1\nmain: (): i32 {\n  w: [48]u8\n  i: u8 = 16\n  while i < u8(64) {\n    FLAG == u32(1) ? { i = u8(3) } | {}\n    w[i - u8(16)] = 7\n    i = i + u8(1)\n  }\n  0\n}\n"},
		{"second update of the record", "T: type = struct { i: u8, pad: u8 }\nmain: (): i32 {\n  w: [48]u8\n  t: T = T { i: 16, pad: 0 }\n  t.i >= u8(16) ? {\n    while t.i < u8(64) {\n      t = T { i: 3, pad: 0 }\n      w[t.i - u8(16)] = 7\n      t.i = t.i + u8(1)\n    }\n  } | {}\n  0\n}\n"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if proven, _, _ := provenAfterCheck(t, test.source); slices.Contains(proven, "w") {
				t.Fatalf("w[i - K] was proven although the counter may wrap or is written again:\n%s", test.source)
			}
		})
	}
}

// Where the loop's own condition keeps the counter far enough below the
// top of its type, the increment cannot wrap, the lower bound survives the
// loop, and `w[i - K]` still loses its check.
func TestLowerBoundSurvivesAnIncrementThatFits(t *testing.T) {
	tests := []struct {
		name   string
		source string
	}{
		// The SHA-256 schedule: 16 <= i < 64, step one.
		{"u32 under a literal", "main: (): i32 {\n  w: [48]u8\n  i: u32 = 16\n  while i < u32(64) {\n    w[i - u32(16)] = 7\n    i = i + u32(1)\n  }\n  0\n}\n"},
		{"u8 under a literal", "main: (): i32 {\n  w: [48]u8\n  i: u8 = 16\n  while i < u8(64) {\n    w[i - u8(16)] = 7\n    i = i + u8(1)\n  }\n  0\n}\n"},
		{"u8 up to its top", "main: (): i32 {\n  w: [240]u8\n  i: u8 = 16\n  while i <= u8(254) {\n    w[i - u8(16)] = 7\n    i = i + u8(1)\n  }\n  0\n}\n"},
		{"step four under a literal", "main: (): i32 {\n  w: [48]u8\n  i: u32 = 16\n  while i < u32(64) {\n    w[i - u32(16)] = 7\n    i = i + u32(4)\n  }\n  0\n}\n"},
		{"i32 under a literal", "main: (): i32 {\n  w: [48]u8\n  i: i32 = 16\n  while i < 64 {\n    w[i - 16] = 7\n    i = i + 1\n  }\n  0\n}\n"},
		{"field counter", "T: type = struct { i: u8, pad: u8 }\nmain: (): i32 {\n  w: [48]u8\n  t: T = T { i: 16, pad: 0 }\n  t.i >= u8(16) ? {\n    while t.i < u8(64) {\n      w[t.i - u8(16)] = 7\n      t.i = t.i + u8(1)\n    }\n  } | {}\n  0\n}\n"},
		// A length bounds a u32 counter below 2^32 - 1, so a step of one
		// fits; the bound may be the length itself or a binding of it.
		{"u32 under a length", "diff: (w: [*]u8): () {\n  i: u32 = 1\n  while i < len(w) {\n    w[i - u32(1)] = 7\n    i = i + u32(1)\n  }\n}\n"},
		{"u32 under a length binding", "diff: (w: [*]u8): () {\n  n: u32 = len(w)\n  i: u32 = 1\n  while i < n {\n    w[i - u32(1)] = 7\n    i = i + u32(1)\n  }\n}\n"},
		{"u64 under a length, step four", "diff: (w: [*]u8): () {\n  i: u64 = 4\n  while i < len(w) {\n    w[i - u64(4)] = 7\n    i = i + u64(4)\n  }\n}\n"},
		{"static length, step four", "main: (): i32 {\n  w: [64]u8\n  i: u32 = 4\n  while i < len(w) {\n    w[i - u32(4)] = 7\n    i = i + u32(4)\n  }\n  0\n}\n"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if proven, _, _ := provenAfterCheck(t, test.source); !slices.Contains(proven, "w") {
				t.Fatalf("w[i - K] lost its proof (%v) although the increment cannot wrap:\n%s", proven, test.source)
			}
		})
	}
}
