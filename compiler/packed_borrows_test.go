package compiler

import (
	"errors"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/typechecker"
)

// Borrows of storage inside a packed record (docs/spec/50-borrowing.md
// section 2a; docs/spec/40-records.md section 6a; review: c-backend
// finding 9). A view or span is a pointer to its elements, so an owned
// array that a packed record leaves unaligned for them is not borrowed.
// These tests hold the stage to that: one coded diagnostic where the
// borrow is written, in every shape that reaches such an array, and no
// diagnostic for a borrow the layout shows aligned.

// packedBorrowHelpers are callees that do not know where their view came
// from: each access through the parameter is a plain aligned access in the
// emitted C.
const packedBorrowHelpers = `
fill: (s: [*]u64, x: u64): () {
  i: u32 = 0
  while i < len(s) {
    s[i] = x + u64(i)
    i = i + u32(1)
  }
}
sum: (v: []u64): u64 {
  t: u64 = 0
  i: u32 = 0
  while i < len(v) {
    t = t + v[i]
    i = i + u32(1)
  }
  t
}
bytes: (v: []u8): u32 {
  t: u32 = 0
  i: u32 = 0
  while i < len(v) {
    t = t + u32(v[i])
    i = i + u32(1)
  }
  t
}
`

// packedBorrowRejection requires err to be the stage's rejection and
// returns its diagnostics.
func packedBorrowRejection(t *testing.T, err error) []*diagnostic.Diagnostic {
	t.Helper()
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) {
		t.Fatalf("want a packed-borrow rejection, got %T: %v", err, err)
	}
	if rejected.Phase != "layout" {
		t.Fatalf("rejected in phase %q, want layout: %v", rejected.Phase, err)
	}
	for _, d := range rejected.Diagnostics {
		if d.Code != CodePackedBorrow || d.Severity != diagnostic.SeverityError {
			t.Fatalf("diagnostic is %s[%s], want error[%s]: %s", d.Severity, d.Code, CodePackedBorrow, d.PlainText())
		}
		if err := d.Validate(); err != nil {
			t.Fatalf("malformed diagnostic (%v): %s", err, d.PlainText())
		}
	}
	return rejected.Diagnostics
}

// The review's program: `words` is a [4]u64 at offset 1 of P, and `fill`
// stores through the span it is handed. Before the stage the program passed
// `oak vet` and UndefinedBehaviorSanitizer reported the store in `fill`.
func TestPackedBorrowReviewProgramIsRefused(t *testing.T) {
	const src = `
P: type = struct(packed) { tag: u8, words: [4]u64 }
fill: (s: [*]u64, x: u64): () {
  i: u32 = 0
  while i < len(s) {
    s[i] = x
    i = i + u32(1)
  }
}
main: (): i32 {
  p: P
  fill(span(&p.words), u64(10))
  p.words[3] == u64(10) ? 0 | 1
}
`
	for _, stage := range []struct {
		name string
		run  func(Compilation) error
	}{
		{"check", func(c Compilation) error { _, err := c.Check().Get(); return err }},
		{"emit C", func(c Compilation) error { _, err := c.EmitC().Get(); return err }},
	} {
		t.Run(stage.name, func(t *testing.T) {
			diagnostics := packedBorrowRejection(t, stage.run(New().WithSource("packed.oak", src)))
			if len(diagnostics) != 1 {
				t.Fatalf("got %d diagnostics, want one at the borrow", len(diagnostics))
			}
			d := diagnostics[0]
			if line := d.Range.Start.Line + 1; line != 12 {
				t.Errorf("reported at line %d, want 12 (the borrow): %s", line, d.PlainText())
			}
			text := d.PlainText()
			for _, want := range []string{
				"cannot take a span of p.words",
				"the packed record P aligns it to 1 byte",
				"its u64 elements need 8-byte alignment",
				"words is at offset 1",
				"copy the field into a local",
				"declare P without packed",
			} {
				if !strings.Contains(text, want) {
					t.Errorf("diagnostic lacks %q:\n%s", want, text)
				}
			}
		})
	}
}

// Every way to an unaligned array inside a packed record is refused where
// the borrow is written: the three borrow forms, each kind of binding, an
// array, a span or a view of packed records, records nested around and
// inside the packed one, a declared alignment below the element's, each
// element type wider than a byte, and an instance of a packed template.
func TestPackedBorrowRefusedShapes(t *testing.T) {
	cases := []struct {
		name, src string
		// borrows is the number of refused borrows, one diagnostic each,
		// and want are fragments of the rejection's text.
		borrows int
		want    []string
	}{
		{"view", `
P: type = struct(packed) { tag: u8, words: [4]u64 }
main: (): i32 {
  p: P
  sum(view(&p.words)) == u64(0) ? 0 | 1
}`, 1, []string{"cannot take a view of p.words: the packed record P aligns it to 1 byte, and its u64 elements need 8-byte alignment"}},
		{"slice", `
P: type = struct(packed) { tag: u8, words: [4]u64 }
main: (): i32 {
  p: P
  sum(p.words[0:2]) == u64(0) ? 0 | 1
}`, 1, []string{"cannot take a view of p.words"}},
		{"open slices", `
P: type = struct(packed) { tag: u8, words: [4]u64 }
main: (): i32 {
  p: P
  sum(p.words[1:]) + sum(p.words[:2]) == u64(0) ? 0 | 1
}`, 2, []string{"cannot take a view of p.words", "cannot take a view of p.words"}},
		{"local view used in place", `
P: type = struct(packed) { tag: u8, words: [4]u64 }
main: (): i32 {
  p: P
  v: []u64 = view(&p.words)
  v[0] == u64(0) ? 0 | 1
}`, 1, []string{"cannot take a view of p.words"}},
		{"global", `
P: type = struct(packed) { tag: u8, words: [4]u64 }
g: P
main: (): i32 {
  fill(span(&g.words), u64(1))
  0
}`, 1, []string{"cannot take a span of g.words"}},
		{"parameter", `
P: type = struct(packed) { tag: u8, words: [4]u64 }
of: (p: P): u64 {
  sum(view(&p.words))
}
main: (): i32 {
  p: P
  of(p) == u64(0) ? 0 | 1
}`, 1, []string{"cannot take a view of p.words"}},
		{"element of an owned array", `
P: type = struct(packed) { tag: u8, words: [4]u64 }
main: (): i32 {
  arr: [3]P
  k: u32 = 1
  fill(span(&arr[k].words), u64(1))
  0
}`, 1, []string{"cannot take a span of arr[k].words: the packed record P aligns it to 1 byte"}},
		{"element of a span", `
P: type = struct(packed) { tag: u8, words: [4]u64 }
each: (ps: [*]P): () {
  i: u32 = 0
  while i < len(ps) {
    fill(span(&ps[i].words), u64(1))
    i = i + u32(1)
  }
}
main: (): i32 {
  arr: [3]P
  each(span(&arr))
  0
}`, 1, []string{"cannot take a span of ps[i].words"}},
		{"element of a view", `
P: type = struct(packed) { tag: u8, words: [4]u64 }
each: (ps: []P): u64 {
  t: u64 = 0
  i: u32 = 0
  while i < len(ps) {
    t = t + sum(view(&ps[i].words))
    i = i + u32(1)
  }
  t
}
main: (): i32 {
  arr: [3]P
  each(view(&arr)) == u64(0) ? 0 | 1
}`, 1, []string{"cannot take a view of ps[i].words"}},
		{"first field of a packed record without a declared alignment", `
P: type = struct(packed) { words: [4]u64, tag: u8 }
Q: type = struct { t: u8, p: P }
main: (): i32 {
  qs: [2]Q
  k: u32 = 1
  fill(span(&qs[k].p.words), u64(1))
  0
}`, 1, []string{"cannot take a span of qs[k].p.words: the packed record P aligns it to 1 byte", "words is at offset 0, and P itself is aligned to 1 byte"}},
		{"natural record inside a packed one", `
Leaf: type = struct { words: [4]u64 }
Mid: type = struct(packed) { t: u8, leaf: Leaf }
Top: type = struct { mid: Mid, n: u32 }
main: (): i32 {
  tops: [2]Top
  k: u32 = 1
  fill(span(&tops[k].mid.leaf.words), u64(1))
  0
}`, 1, []string{"cannot take a span of tops[k].mid.leaf.words: the packed record Mid aligns it to 1 byte", "leaf is at offset 1"}},
		{"aligned packed record inside a packed one", `
A: type = struct(packed, align: 8) { words: [4]u64, tag: u8 }
Outer: type = struct(packed) { t: u8, inner: A }
main: (): i32 {
  os: [2]Outer
  k: u32 = 1
  fill(span(&os[k].inner.words), u64(1))
  0
}`, 1, []string{"cannot take a span of os[k].inner.words: the packed record Outer aligns it to 1 byte", "inner is at offset 1"}},
		{"declared alignment below the element's", `
P: type = struct(packed, align: 2) { tag: u16, words: [4]u64 }
main: (): i32 {
  p: P
  fill(span(&p.words), u64(1))
  0
}`, 1, []string{"the packed record P aligns it to 2 bytes, and its u64 elements need 8-byte alignment", "words is at offset 2, and P itself is aligned to 2 bytes"}},
		{"aligned record, unaligned offset", `
P: type = struct(packed, align: 8) { tag: u8, words: [4]u64 }
main: (): i32 {
  p: P
  fill(span(&p.words), u64(1))
  0
}`, 1, []string{"the packed record P aligns it to 1 byte", "words is at offset 1, and P itself is aligned to 8 bytes"}},
		{"record elements", `
Inner: type = struct { a: u64, b: u32 }
Outer: type = struct(packed) { tag: u8, items: [3]Inner }
total: (v: []Inner): u64 {
  t: u64 = 0
  i: u32 = 0
  while i < len(v) {
    t = t + v[i].a + u64(v[i].b)
    i = i + u32(1)
  }
  t
}
main: (): i32 {
  o: Outer
  total(view(&o.items)) == u64(0) ? 0 | 1
}`, 1, []string{"cannot take a view of o.items: the packed record Outer aligns it to 1 byte, and its Inner elements need 8-byte alignment"}},
		{"Bool, f64 and u16 elements", `
P: type = struct(packed) { tag: u8, flags: [4]Bool, xs: [2]f64, hs: [3]u16 }
main: (): i32 {
  p: P
  a: []Bool = view(&p.flags)
  b: []f64 = view(&p.xs)
  c: []u16 = view(&p.hs)
  i32_bits_u32(len(a) + len(b) + len(c))
}`, 3, []string{"its Bool elements need 4-byte alignment", "its f64 elements need 8-byte alignment", "its u16 elements need 2-byte alignment"}},
		{"instance of a packed template", `
Slot[T]: type = struct(packed) { tag: u8, items: [4]T }
main: (): i32 {
  a: Slot[u8]
  b: Slot[u64]
  ok: Bool = bytes(view(&a.items)) == u32(0) && sum(view(&b.items)) == u64(0)
  ok ? 0 | 1
}`, 1, []string{"cannot take a view of b.items: the packed record Slot[u64] aligns it to 1 byte"}},
		{"instance of a generic function", `
Slot[T]: type = struct(packed) { tag: u8, items: [4]T }
count[T]: (s: Slot[T]): u32 {
  v: []T = view(&s.items)
  len(v)
}
main: (): i32 {
  a: Slot[u8]
  b: Slot[u64]
  ok: Bool = count[u8](a) == u32(4) && count[u64](b) == u32(4)
  ok ? 0 | 1
}`, 1, []string{"cannot take a view of s.items: the packed record Slot[u64] aligns it to 1 byte"}},
		{"function literal", `
P: type = struct(packed) { tag: u8, words: [4]u64 }
apply: (f: (u64) -> u64, x: u64): u64 = f(x)
main: (): i32 {
  apply(fn(n: u64): u64 {
    p: P
    p.words[1] = n
    sum(view(&p.words))
  }, u64(4)) == u64(4) ? 0 | 1
}`, 1, []string{"cannot take a view of p.words"}},
		{"helper the source inliner expands", `
P: type = struct(packed) { tag: u8, words: [4]u64 }
first: (p: P): u64 = sum(view(&p.words))
main: (): i32 {
  p: P
  q: P
  ok: Bool = first(p) == u64(0) && first(q) == u64(0)
  ok ? 0 | 1
}`, 1, []string{"cannot take a view of p.words"}},
		{"record declared after its use", `
main: (): i32 {
  p: P
  sum(view(&p.words)) == u64(0) ? 0 | 1
}
P: type = struct(packed) { tag: u8, words: [4]u64 }`, 1, []string{"cannot take a view of p.words"}},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			_, err := New().WithSource("packed.oak", packedBorrowHelpers+c.src).Check().Get()
			diagnostics := packedBorrowRejection(t, err)
			if len(diagnostics) != c.borrows {
				t.Fatalf("got %d diagnostics, want %d:\n%v", len(diagnostics), c.borrows, err)
			}
			text := err.Error()
			for _, want := range c.want {
				if !strings.Contains(text, want) {
					t.Errorf("rejection lacks %q:\n%s", want, text)
				}
			}
		})
	}
}

// The fact the checker derived for a field reached through a chain of
// records was the element's natural alignment whatever the records were:
// `span(&os[k].inner.words)` was `[* align 8]u64` at offset 1 of a packed
// record, and a function requiring the fact stored through it. The borrow
// is refused, so the fact is never formed.
func TestPackedBorrowCannotForgeAnAlignmentFact(t *testing.T) {
	const src = `
A: type = struct(packed, align: 8) { words: [4]u64, tag: u8 }
Outer: type = struct(packed) { t: u8, inner: A }
needs_eight: (s: [* align 8]u64, x: u64): () {
  i: u32 = 0
  while i < len(s) {
    s[i] = x
    i = i + u32(1)
  }
}
main: (): i32 {
  os: [2]Outer
  k: u32 = 1
  needs_eight(span(&os[k].inner.words), u64(10))
  os[1].inner.words[3] == u64(10) ? 0 | 1
}
`
	_, err := New().WithSource("forged.oak", src).Check().Get()
	diagnostics := packedBorrowRejection(t, err)
	if len(diagnostics) != 1 || !strings.Contains(err.Error(), "cannot take a span of os[k].inner.words") {
		t.Fatalf("want one refusal of the borrow, got:\n%v", err)
	}
}

// A borrow the layout shows aligned for its elements is taken as before,
// and the program runs: byte arrays at any offset, arrays of packed records
// (their alignment is 1), a wide array at an aligned offset of a record
// declared `packed, align: N`, the same through an array of such records
// and through a natural record nested at an aligned offset, and a byte
// instance of a packed template. Every callee reads or writes through the
// view it is handed, so with OAK_E2E_SANITIZE=address,undefined a
// misaligned base is a report.
func TestPackedBorrowAdmittedWhereAligned(t *testing.T) {
	const src = packedBorrowHelpers + `
Wire: type = struct(packed) { tag: u8, crc: u32, body: [5]u8 }
Pair: type = struct(packed) { kind: u8, crc: u32 }
Table: type = struct(packed) { tag: u8, pairs: [3]Pair }
First: type = struct(packed, align: 8) { words: [4]u64, tag: u8 }
Later: type = struct(packed, align: 8) { head: u64, words: [4]u64, tag: u8 }
Halves: type = struct(packed, align: 4) { a: u32, cells: [3]u32, t: u8 }
Inner: type = struct { a: u64, words: [2]u64 }
Outer: type = struct(packed, align: 8) { inner: Inner, tag: u8 }
Framed: type = struct { n: u32, header: Wire, t: u8 }
Slot[T]: type = struct(packed) { tag: u8, items: [4]T }

needs_eight: (s: [* align 8]u64, x: u64): () {
  i: u32 = 0
  while i < len(s) {
    s[i] = x
    i = i + u32(1)
  }
}
fill32: (s: [*]u32, x: u32): () {
  i: u32 = 0
  while i < len(s) {
    s[i] = x
    i = i + u32(1)
  }
}
crcs: (ps: []Pair): u32 {
  t: u32 = 0
  i: u32 = 0
  while i < len(ps) {
    t = t + ps[i].crc
    i = i + u32(1)
  }
  t
}
poke: (s: [*]u8, x: u8): () {
  i: u32 = 0
  while i < u32(1) {
    s[1] = x
    i = i + u32(1)
  }
}

main: (): i32 {
  ok: Bool = true
  w: Wire
  w.body[0] = u8(5)
  poke(span(&w.body), u8(7))
  ok = ok && bytes(view(&w.body)) == u32(12) && bytes(w.body[1:2]) == u32(7)

  t: Table
  t.pairs[2].crc = u32(6)
  ok = ok && crcs(view(&t.pairs)) == u32(6)

  f: First
  needs_eight(span(&f.words), u64(3))
  ok = ok && sum(view(&f.words)) == u64(12)

  l: Later
  fill(span(&l.words), u64(1))
  ok = ok && sum(l.words[1:3]) == u64(5)

  ls: [3]Later
  k: u32 = 2
  fill(span(&ls[k].words), u64(4))
  ok = ok && ls[2].words[3] == u64(7)

  h: Halves
  fill32(span(&h.cells), u32(9))
  ok = ok && h.cells[2] == u32(9)

  os: [3]Outer
  fill(span(&os[k].inner.words), u64(10))
  ok = ok && os[2].inner.words[1] == u64(11)

  frames: [2]Framed
  frames[k - u32(1)].header.body[1] = u8(9)
  ok = ok && bytes(view(&frames[k - u32(1)].header.body)) == u32(9)

  s: Slot[u8]
  s.items[3] = u8(4)
  ok = ok && bytes(view(&s.items)) == u32(4)
  ok ? 42 | 1
}
`
	if code, abnormal := buildAndRun(t, "packed_admitted", src); abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

// What the diagnostic tells the author to write runs: the unaligned field
// is copied into a local, the local is borrowed, and a local that was
// spanned is assigned back. Reading and writing the field through the
// record needs no borrow and stays legal, with a computed subscript too:
// the emitted C accesses the member of the packed struct.
func TestPackedFieldCopiedOutAndAccessedInPlace(t *testing.T) {
	const src = packedBorrowHelpers + `
P: type = struct(packed) { tag: u8, words: [4]u64, halves: [4]u32 }
at: (n: u32): u32 {
  i: u32 = 0
  r: u32 = 0
  while i < u32(1) {
    r = n
    i = i + u32(1)
  }
  r
}
main: (): i32 {
  p: P
  words: [4]u64 = p.words
  fill(span(&words), u64(1))
  p.words = words
  k: u32 = at(u32(2))
  p.words[k] = p.words[k] + u64(7)
  p.words[at(u32(3))] = p.words[at(u32(2))] * u64(2)
  p.halves[k] = u32(9)
  copy: [4]u64 = p.words
  ok: Bool = sum(view(&copy)) == u64(33) && p.words[0] == u64(1) && p.words[3] == u64(20) && p.halves[at(u32(2))] == u32(9)
  ok ? 42 | 1
}
`
	if code, abnormal := buildAndRun(t, "packed_copied_out", src); abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

// A record that is not packed is never asked: its fields are placed at
// their own alignment, and the checker records nothing for the stage.
func TestPackedBorrowLeavesNaturalRecordsAlone(t *testing.T) {
	const src = packedBorrowHelpers + `
N: type = struct { tag: u8, words: [4]u64 }
main: (): i32 {
  n: N
  ns: [2]N
  k: u32 = 1
  fill(span(&n.words), u64(1))
  fill(span(&ns[k].words), u64(1))
  (sum(view(&n.words)) + sum(n.words[0:2]) + sum(view(&ns[k].words))) == u64(23) ? 42 | 1
}
`
	model, err := New().WithSource("natural.oak", src).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	if recorded := model.TypeChecker.PackedBorrows(); len(recorded) != 0 {
		t.Fatalf("the checker recorded %d borrows of a natural record's fields", len(recorded))
	}
	if code, abnormal := buildAndRun(t, "packed_natural", src); abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

// The placement of a recorded path, step by step: the packed record's own
// alignment, then each field's offset and each array element's size take
// away what they do not divide. Index steps below a packed record are not
// reachable from a borrow the borrow checker admits today
// (`&s[i].f` names fields below one element), so they are exercised here.
func TestPackedPlacementFollowsThePath(t *testing.T) {
	const src = `
Row: type = struct { a: u64, ws: [2]u64 }
Half: type = struct { a: u32, b: [2]u32 }
Rows: type = struct(packed, align: 8) { rows: [2]Row, tag: u8 }
Halves: type = struct(packed, align: 8) { halves: [2]Half }
Shifted: type = struct(packed, align: 8) { t: u32, rows: [2]Row }
Grid: type = struct(packed, align: 8) { cells: [2][3]u16, t: u8 }
Text: type = struct(packed) { tag: u8, name: string, bytes: [4]u8 }
main: (): i32 = 0
`
	checked, err := New().WithSource("placement.oak", src).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	model := newLayoutModel(checked.Tree.Root, checked.TypeChecker)
	field := func(record, name string) typechecker.PackedBorrowStep {
		return typechecker.PackedBorrowStep{Record: record, Field: name}
	}
	element := func(n int64) typechecker.PackedBorrowStep { return typechecker.PackedBorrowStep{Elements: n} }
	for _, c := range []struct {
		name                 string
		path                 []typechecker.PackedBorrowStep
		guaranteed, required uint32
	}{
		// Rows is 8-aligned, rows at offset 0, a Row is 24 bytes and ws at
		// offset 8 of it: every address is a multiple of 8.
		{"array of records at offset zero", []typechecker.PackedBorrowStep{field("Rows", "rows"), element(2), field("Row", "ws")}, 8, 8},
		// A Half is 12 bytes, so the second one is at offset 12: 4-aligned.
		{"element size takes alignment away", []typechecker.PackedBorrowStep{field("Halves", "halves"), element(2), field("Half", "b")}, 4, 4},
		// rows at offset 4 of an 8-aligned record.
		{"field offset takes alignment away", []typechecker.PackedBorrowStep{field("Shifted", "rows"), element(2), field("Row", "ws")}, 4, 8},
		// An array of arrays: a [3]u16 is 6 bytes, so the second begins at
		// offset 6; its elements need 2.
		{"element of an array of arrays", []typechecker.PackedBorrowStep{field("Grid", "cells"), element(2)}, 2, 2},
		{"tag after the rows", []typechecker.PackedBorrowStep{field("Rows", "tag")}, 8, 1},
	} {
		t.Run(c.name, func(t *testing.T) {
			placement, err := model.packedPlacement(c.path)
			if err != nil {
				t.Fatal(err)
			}
			if placement.guaranteed != c.guaranteed || placement.required != c.required {
				t.Fatalf("guaranteed %d, required %d; want %d and %d", placement.guaranteed, placement.required, c.guaranteed, c.required)
			}
		})
	}
	// A path the model cannot follow has no placement, and a borrow
	// without one is refused: a record the model cannot place (a string
	// has no established placement), a field or record that does not
	// exist, and a path that names no field.
	for name, path := range map[string][]typechecker.PackedBorrowStep{
		"record without a layout": {field("Text", "bytes")},
		"unknown field":           {field("Rows", "missing")},
		"unknown record":          {field("Absent", "rows")},
		"no field":                {element(2)},
		"empty":                   nil,
	} {
		t.Run(name, func(t *testing.T) {
			if placement, err := model.packedPlacement(path); err == nil {
				t.Fatalf("placed at %+v, want an error", placement)
			}
		})
	}
}

// A borrow inside a packed record the layout model cannot place is refused
// with the reason, rather than passed to a backend that fails closed on
// the record.
func TestPackedBorrowWithoutALayoutIsRefused(t *testing.T) {
	const src = packedBorrowHelpers + `
Text: type = struct(packed) { tag: u8, name: string, raw: [4]u8 }
main: (): i32 {
  t: Text
  bytes(view(&t.raw)) == u32(0) ? 0 | 1
}
`
	_, err := New().WithSource("unplaced.oak", src).Check().Get()
	diagnostics := packedBorrowRejection(t, err)
	if len(diagnostics) != 1 || !strings.Contains(err.Error(), "the layout model cannot show it aligned for its elements") {
		t.Fatalf("want one refusal naming the layout model, got:\n%v", err)
	}
}

// A store whose destination is inside a packed record, and whose later
// operands have effects, holds the destination's address while they run
// (docs/spec/90-backend.md section 15). That pointer was typed as the
// destination: `oak_arr_u64_4 *` to offset 1 of a packed element, and the
// store through it was a misaligned access with no borrow in the program.
// Its target is now the destination's type at alignment 1
// (codegen/packed_places.go); a destination in a natural record keeps the
// plain pointer. The stores land where the source says, in source order.
func TestPackedFieldStoreThroughCapturedPlace(t *testing.T) {
	const src = `
Inner: type = struct { a: u64, ws: [2]u64 }
P: type = struct(packed) { tag: u8, words: [4]u64, inner: Inner }
N: type = struct { tag: u8, words: [4]u64 }
calls: u32 = 0
next: (): u32 {
  i: u32 = 0
  while i < u32(1) {
    calls = calls + u32(1)
    i = i + u32(1)
  }
  calls
}
each: (ps: [*]P, k: u32, j: u32): () {
  ps[k].words[j] = u64(next())
  ps[k].inner.a = u64(next())
  ps[k].inner.ws[j - u32(1)] = u64(next())
}
main: (): i32 {
  arr: [3]P
  each(span(&arr), u32(2), u32(1))
  arr[next() - u32(3)].words[next() - u32(2)] = u64(next())
  ns: [2]N
  ns[next() - u32(6)].words[next() - u32(7)] = u64(next())
  ok: Bool = arr[2].words[1] == u64(1) && arr[2].inner.a == u64(2) && arr[2].inner.ws[0] == u64(3) && arr[1].words[3] == u64(6) && ns[1].words[1] == u64(9)
  ok ? 42 | 1
}
`
	emitted, err := New().WithSource("packed_store.oak", src).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	packed, natural := 0, 0
	for _, line := range strings.Split(emitted, "\n") {
		line = strings.TrimSpace(line)
		if !strings.Contains(line, "*oak__place_") || !strings.Contains(line, " = &(") {
			continue
		}
		switch {
		case strings.Contains(line, "&(ns."):
			natural++
			if strings.HasPrefix(line, "oak__unaligned_") {
				t.Errorf("a place in a natural record is held through an unaligned pointer: %s", line)
			}
		default:
			packed++
			if !strings.HasPrefix(line, "oak__unaligned_") {
				t.Errorf("a place in a packed record is held through a pointer of its own type: %s", line)
			}
		}
	}
	if packed == 0 || natural == 0 {
		t.Fatalf("captured %d packed and %d natural places, want some of each:\n%s", packed, natural, emitted)
	}
	if typedefs := strings.Count(emitted, "__attribute__((aligned(1)));"); typedefs != packed {
		t.Errorf("%d alignment-1 typedefs for %d captured packed places", typedefs, packed)
	}
	if code, abnormal := buildAndRun(t, "packed_store", src); abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}
