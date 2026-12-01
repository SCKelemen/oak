package repl

import "testing"

// An array literal where a view is expected is a view of the literal's own
// storage (docs/spec/90-backend.md section 6a): an argument of a
// region-indexed function, or the initializer of a view binding. The
// compiled lanes build that view. The interpreter kept the array, which an
// index and `len` read as well, and refused it where a derivation asked for
// a view: `frame([1, 2, 3, 4], 1)[0]` was 2 in a built program and "subslice
// requires a view or span" in a session.
func TestSessionDerivesFromAnArrayLiteralAsAView(t *testing.T) {
	session := NewSession(t.TempDir())
	declare := func(input string) {
		t.Helper()
		if outcome, err := session.Submit(input); err != nil || !outcome.Committed {
			t.Fatalf("%s: %+v %v", input, outcome, err)
		}
	}
	evaluate := func(expression, want string) {
		t.Helper()
		outcome, err := session.Submit(expression)
		if err != nil || outcome.Value == nil || outcome.Value.Inspect() != want {
			t.Errorf("%s: %+v %v, want %s", expression, outcome, err, want)
		}
	}
	declare("frame[R]: (buf: View[u8, R], at: u32): View[u8, R] = subslice(buf, at, len(buf) - at)")
	evaluate("frame([1, 2, 3, 4], u32(1))[0]", "2")
	evaluate("len(frame([1, 2, 3, 4], u32(1)))", "3")
	evaluate("frame(frame([1, 2, 3, 4], u32(1)), u32(1))[1]", "4")
	declare("v: []u8 = [5, 6, 7, 8]")
	evaluate("subslice(v, u32(2), u32(2))[1]", "8")
	evaluate("frame(v, u32(3))[0]", "8")
}
