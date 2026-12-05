package zerovalues_test

import (
	"testing"

	"github.com/SCKelemen/oak/repl"
)

// A session evaluates its declarations again for each expression, as one
// program. Storage it declares without a value reads as the zero of its
// type there too (docs/spec/125-verification.md section 4.4): the session
// printed 1 for the first expression below, where the built program and
// the storage's twin give 0, an error for the second, and 1 for the last,
// whose global is declared above its type in one input.
func TestASessionZeroesStorageDeclaredWithoutAValue(t *testing.T) {
	session := repl.NewSession(t.TempDir())
	for _, declaration := range []string{
		"Under[L: u8]: type = u64 where value != L",
		"Table[M: u8]: type = struct { slot: Under[M], n: u8 }",
		"Holder: type = struct { t: Table[41], n: u8 }",
		"Either: type = Left: Holder | Right",
		"x: Either",
		"y: Either = .Left(Holder { t: Table { slot: Under[41](u64(0)), n: 0 }, n: 0 })",
		"v: []u8",
		"p: c.Ptr",
		"q: c.Ptr",
		// One input that holds a global and, below it, its type.
		"tag: Color\nColor: type = Red | Green",
	} {
		outcome, err := session.Submit(declaration)
		if err != nil || !outcome.Committed {
			t.Fatalf("%s: %v (committed %v)", declaration, err, outcome.Committed)
		}
	}
	for _, c := range []struct{ expression, want string }{
		{"x ? | .Left(h) => u32(0) | _ => u32(1)", "0"},
		{"y ? | .Left(h) => u32(0) | _ => u32(1)", "0"},
		{"len(v)", "0"},
		{"x ? | .Left(h) => u32(h.t.n) + u32(u8_trunc_u64(h.t.slot)) | .Right => u32(9)", "0"},
		{"p == q", "true"},
		{"tag == .Red ? u32(0) | u32(1)", "0"},
		{"tag ? | .Red => u32(0) | _ => u32(1)", "0"},
	} {
		outcome, err := session.Submit(c.expression)
		if err != nil || outcome.Text != c.want {
			t.Errorf("%s: %q %v, want %s", c.expression, outcome.Text, err, c.want)
		}
	}
}
