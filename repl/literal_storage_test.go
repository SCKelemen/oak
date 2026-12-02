package repl

import (
	"testing"
)

// A session evaluates a span over a list literal as the built program has
// it: storage of the literal's own, which every copy of the span selects
// (docs/spec/10-syntax.md section 2c). The interpreter kept the literal as
// an array and copied it at a call, so `passed()` below was 2 in a session
// and 9 in a build (docs/notes/library-language-requests-2026-11.md, D37).
//
// What a session prints for the binding changes with it. A literal in a
// view or span context is the view or the span, and prints as one, by the
// elements it selects: `span[0:3]` where the session printed `[1, 2, 3]`.
// The literal that no context typed is the array of its elements, as
// before, and so is an owned array.
func TestSessionEvaluatesALiteralSpanAsItsStorage(t *testing.T) {
	session := NewSession(t.TempDir())
	submit := func(input string) Outcome {
		t.Helper()
		outcome, err := session.Submit(input)
		if err != nil {
			t.Fatalf("%s: %v", input, err)
		}
		return outcome
	}
	prints := func(input, want string) {
		t.Helper()
		if outcome := submit(input); outcome.Text != want {
			t.Errorf("%s prints %q, want %q", input, outcome.Text, want)
		}
	}
	declares := func(input, want string) {
		t.Helper()
		if outcome := submit(input); !outcome.Committed || outcome.Type == nil || outcome.Type.String() != want {
			t.Fatalf("%s: %+v, want a declaration of type %s", input, outcome, want)
		}
	}

	submit("put: (s: [*]u8) {\n  s[1] = u8(9)\n}")
	submit("bump: (s: [*]u8) {\n  s[0] = s[0] + u8(1)\n}")
	submit("twice: (s: [*]u8): u8 {\n  bump(s)\n  bump(s)\n  s[0]\n}")
	submit("passed: (): u8 {\n  t: [*]u8 = [1, 2, 3]\n  put(t)\n  t[1]\n}")
	prints("passed()", "9")
	prints("twice([1, 2, 3])", "3")

	declares("buf: [*]u8 = [1, 2, 3]", "[*]u8")
	prints("buf", "span[0:3]")
	prints("buf[1]", "2")
	prints("len(buf)", "3")
	prints("buf[1:3]", "span[1:3]")
	prints("twice(buf)", "3")

	declares("win: []u8 = [4, 5, 6]", "[]u8")
	prints("win", "view[0:3]")
	prints("win[2]", "6")
	prints("win[1:3]", "view[1:3]")
	prints("subslice(win, u32(1), u32(2))[1]", "6")

	// An owned array, and the literal that no context typed.
	declares("owned: [3]u8 = [1, 2, 3]", "[3]u8")
	prints("owned", "[1, 2, 3]")
	submit("xs := [u8(1), u8(2), u8(3)]")
	prints("xs", "[1, 2, 3]")
	prints("[u8(7), u8(8)]", "[7, 8]")
}
