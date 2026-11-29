package compiler

import (
	"strings"
	"testing"
)

// TestGlobalIndexFactsDieAtCalls checks the call kill of
// docs/spec/50-borrowing.md ("a cursor that is a global"): a guard's fact
// over a global index dies at any call to a program function, which may
// write the global. The kill ran only between the statements of a plain
// block. A function body, a conditional's arm, a value block and the
// conjunct after a guard kept the fact across `smash()`, which set the
// index past the span, so the store after it was emitted unchecked and
// overwrote the next field (review: effects-discipline-memory F1).
func TestGlobalIndexFactsDieAtCalls(t *testing.T) {
	const prelude = "IDX: u32 = 0\nPair: type = struct { table: [4]u32, canary: u32 }\n" +
		"smash: (): Bool {\n  j: u32 = u32(0)\n  while j < u32(1) {\n    IDX = u32(4)\n    j = j + u32(1)\n  }\n  true\n}\n"
	const main = "main: (): i32 {\n  p: Pair = Pair { table: [u32(0), u32(0), u32(0), u32(0)], canary: u32(7) }\n  put(span(&p.table))\n  p.canary == u32(7) ? i32(0) | i32(1)\n}\n"
	cases := map[string]string{
		"function body":   "put: (t: [*]u32): () {\n  assert(IDX < len(t))\n  _ = smash()\n  t[IDX] = u32(3735928559)\n}\n",
		"conditional arm": "put: (t: [*]u32): () {\n  IDX < len(t) ? {\n    _ = smash()\n    t[IDX] = u32(3735928559)\n  } | { }\n}\n",
		"later conjunct":  "put: (t: [*]u32): () {\n  IDX < len(t) && smash() ? {\n    t[IDX] = u32(3735928559)\n  } | { }\n}\n",
		"loop body arm":   "put: (t: [*]u32): () {\n  n: u32 = u32(0)\n  while n < u32(1) {\n    IDX < len(t) ? {\n      _ = smash()\n      t[IDX] = u32(3735928559)\n    } | { }\n    n = n + u32(1)\n  }\n}\n",
	}
	for name, put := range cases {
		t.Run(name, func(t *testing.T) {
			if code, abnormal := buildAndRun(t, "global_index", prelude+put+main); !abnormal {
				t.Fatalf("exit = %d: the store after smash() must keep its bounds check and trap", code)
			}
		})
	}

	// A program function named like a builtin is still a call the facts
	// die at: the checker read `cap()` as the builtin that writes nothing.
	namedCap := "CURSOR: u32 = 0\nspin: (n: u32): u32 = n == u32(0) ? u32(0) | spin(n - u32(1))\n" +
		"cap: (): u32 {\n  CURSOR = u32(6) + spin(u32(2))\n  u32(0)\n}\n" +
		"main: (): i32 {\n  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }\n  r: i32 = 0\n  n: u32 = 0\n  while n < u32(1) {\n" +
		"    assert(CURSOR < u32(4))\n    x: u32 = cap()\n    r = i32(a[CURSOR]) + i32_bits_u32(x)\n    n = n + u32(1)\n  }\n  r\n}\n"
	if code, abnormal := buildAndRun(t, "global_index_cap", namedCap); !abnormal {
		t.Fatalf("exit = %d: the read after a user `cap()` must keep its bounds check and trap", code)
	}

	// A value block reading through the stale fact read past the span.
	read := "IDX: u32 = 0\nTABLE: [4]u32\nsmash: (): () {\n  j: u32 = u32(0)\n  while j < u32(1) {\n    IDX = u32(1000000)\n    j = j + u32(1)\n  }\n}\n" +
		"get: (t: []u32): u32 {\n  IDX < len(t) ? {\n    smash()\n    t[IDX]\n  } | u32(0)\n}\n" +
		"main: (): i32 = i32_bits_u32(get(view(&TABLE)))\n"
	if code, abnormal := buildAndRun(t, "global_index_read", read); !abnormal {
		t.Fatalf("exit = %d: the read after smash() must keep its bounds check and trap", code)
	}

	// With no call between the guard and the store, the fact holds and
	// the check is still removed. (The global must be written somewhere
	// to be an index participant: an unwritten one is a constant.)
	kept := "IDX: u32 = 0\nset_idx: (v: u32): () {\n  IDX = v\n}\nput: (t: [*]u32): () {\n  IDX < len(t) ? {\n    t[IDX] = u32(42)\n  } | { }\n}\n" +
		"main: (): i32 {\n  a: [4]u32\n  set_idx(u32(2))\n  put(span(&a))\n  i32_bits_u32(a[2])\n}\n"
	if code, abnormal := buildAndRun(t, "global_index_kept", kept); abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
	c, err := New().WithSource("kept.oak", kept).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(c, "( t ).base[ IDX ] = ") {
		t.Fatalf("a guarded store with no call before it keeps its elision:\n%s", c)
	}
}
