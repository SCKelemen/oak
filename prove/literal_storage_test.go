package prove

import (
	"strings"
	"testing"
)

// A span over a list literal selects storage of the literal's own, and every
// copy of the span selects the same elements (docs/spec/10-syntax.md
// section 2c). The exhaustive rung is the interpreter, which evaluated the
// literal to an array and copied it where the span was passed: it decided
// `copied` below and refuted `stored`, and the built program returns 9
// (docs/notes/library-language-requests-2026-11.md, D37). Each pair here is
// a claim the copy made true beside the claim the built program makes
// true: the first is refuted now and the second decided.
func TestTheoremsFollowTheStorageOfALiteralSpan(t *testing.T) {
	const src = `
Opt[T]: type = Some: T | None
Holder[R]: type = struct { items: Span[u8, R], tag: u32 }
hold[R]: (s: Span[u8, R]): Holder[R] = Holder { items: s, tag: u32(1) }

put: (s: [*]u8) {
  s[1] = u8(9)
}
put_at: (s: [*]u8, v: u8) {
  s[1] = v
}
put_held[R]: (h: Holder[R]) {
  h.items[1] = u8(9)
}
put_some: (s: [*]Opt[u8]) {
  s[1] = .Some(u8(9))
}
bump: (s: [*]u8) {
  s[0] = s[0] + u8(1)
}
twice: (s: [*]u8): u8 {
  bump(s)
  bump(s)
  s[0]
}

passed: (): u8 {
  t: [*]u8 = [1, 2, 3]
  put(t)
  t[1]
}
given: (x: u8): u8 {
  t: [*]u8 = [1, 2, 3]
  put_at(t, x)
  t[1]
}
argument: (): u8 = twice([1, 2, 3])
held: (): u8 {
  t: [*]u8 = [1, 2, 3]
  put_held(hold(t))
  t[1]
}
unspelled: (): u8 {
  x: Opt[u8] = .Some(u8(1))
  y: Opt[u8] = .None
  t: [*]Opt[u8] = [x, y]
  put_some(t)
  t[1] ? | .Some(v) => v | .None => u8(0)
}
looped: (): u8 {
  total: u8 = 0
  i: u32 = 0
  while i < u32(3) {
    t: [*]u8 = [1, 2, 3]
    put(t)
    total = total + t[1] + t[0]
    t[0] = u8(7)
    i = i + u32(1)
  }
  total
}

passed_copied: theorem () { passed() == u8(2) }
passed_stored: theorem () { passed() == u8(9) }
given_copied: theorem (x: u8) { given(x) == u8(2) }
given_stored: theorem (x: u8) { given(x) == x }
argument_copied: theorem () { argument() == u8(1) }
argument_stored: theorem () { argument() == u8(3) }
held_copied: theorem () { held() == u8(2) }
held_stored: theorem () { held() == u8(9) }
unspelled_copied: theorem () { unspelled() == u8(0) }
unspelled_stored: theorem () { unspelled() == u8(9) }
looped_copied: theorem () { looped() == u8(9) }
looped_stored: theorem () { looped() == u8(30) }

main: (): i32 = 0
`
	rows, err := Theorems(check(t, src), DefaultCases)
	if err != nil {
		t.Fatal(err)
	}
	if len(rows) != 12 {
		t.Fatalf("%d rows, want 12: %+v", len(rows), rows)
	}
	for _, r := range rows {
		want := Refuted
		if strings.HasSuffix(r.Name, "_stored") {
			want = Decided
		}
		if r.Status != want {
			t.Errorf("%s: %s (%s), want %s", r.Name, r.Status, r.Detail, want)
		}
	}
}

// A top-level span over a list literal selects static storage, and every
// function the span is handed to may store through it. No statement writes
// the global, so it loaded as a value no evaluation could change; with the
// literal evaluated as storage a store through the span stays in the
// environment the theorems share. It is package state the finite decider
// does not quantify (proofEnvironment), as a global some statement assigns
// is: a theorem that reads it is open, in whatever order the theorems are
// evaluated. A view is read-only, and a theorem over a top-level view of a
// literal is decided as before.
func TestASpanGlobalOverALiteralIsPackageState(t *testing.T) {
	const src = `
BUF: [*]u8 = [1, 2, 3]
TABLE: []u8 = [1, 2, 3]

bump: (s: [*]u8) {
  s[0] = s[0] + u8(1)
}
next: (): u8 {
  bump(BUF)
  BUF[0]
}
sum: (v: []u8): u8 = v[0] + v[1] + v[2]

first: theorem () { next() == u8(2) }
again: theorem () { next() == u8(2) }
read_only: theorem () { BUF[2] == u8(3) }
cases: theorem (b: Bool) { next() == u8(2) || b }
table: theorem () { sum(TABLE) == u8(6) }

main: (): i32 = 0
`
	rows, err := Theorems(check(t, src), DefaultCases)
	if err != nil {
		t.Fatal(err)
	}
	if len(rows) != 5 {
		t.Fatalf("%d rows, want 5: %+v", len(rows), rows)
	}
	for _, r := range rows {
		if r.Name == "table" {
			if r.Status != Decided {
				t.Errorf("table: %s (%s), want %s: a view is read-only", r.Status, r.Detail, Decided)
			}
			continue
		}
		if r.Status != Open || !strings.Contains(r.Detail, "package state BUF") {
			t.Errorf("%s: %s (%s), want %s with the package state named", r.Name, r.Status, r.Detail, Open)
		}
	}
}
