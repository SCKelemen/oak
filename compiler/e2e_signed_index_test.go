package compiler

import (
	"strings"
	"testing"
)

// TestSignedIndexNeedsALowerBoundToLoseItsCheck checks bounds-check elision
// for a signed index (docs/spec/50-borrowing.md, extent facts): the extent
// laws are stated over naturals (Oak.ExtentsRefinement.indexUnder_sound),
// so an upper bound alone does not keep a negative index in range. Under
// `i < 4` with i = -1 the store was emitted unchecked and wrote p.b[-1],
// the neighbouring field's last byte (review: type-system F1). Now it keeps
// its check and traps; with `i >= 0 && i < 4` the check is still removed.
func TestSignedIndexNeedsALowerBoundToLoseItsCheck(t *testing.T) {
	const record = "P: type = struct { a: [4]u8, b: [4]u8 }\n"
	unguarded := record + "minus: (k: i32): i32 = k - 2\nmain: (): i32 = {\n  p: P\n  i: i32 = minus(1)\n  i < 4 ? { p.b[i] = 99 } | {}\n  i32(p.a[3])\n}\n"
	if code, abnormal := buildAndRun(t, "unguarded", unguarded); !abnormal {
		t.Fatalf("exit = %d: a negative index under an upper bound alone must trap, not write a neighbouring field", code)
	}

	guarded := record + "plus: (k: i32): i32 = k + 2\nmain: (): i32 = {\n  p: P\n  i: i32 = plus(1)\n  i >= 0 && i < 4 ? { p.b[i] = 42 } | {}\n  i32(p.b[3])\n}\n"
	if code, abnormal := buildAndRun(t, "guarded", guarded); abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
	c, err := New().WithSource("guarded.oak", guarded).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(c, "p.b.v[ i ] = 42;") {
		t.Fatalf("a signed index bounded on both sides keeps its elision:\n%s", c)
	}
}
