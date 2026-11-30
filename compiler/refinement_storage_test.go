package compiler

import (
	"errors"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/typechecker"
)

// Nothing but the checked construction produces a refined value
// (docs/spec/20-types.md section 12). The tests in
// refinement_introduction_test.go hold that for expressions; these hold it
// for storage: a scalar view of records, the zero value of a declaration
// without an initializer, and an atomic cell.

// expectRefinementRejected checks that source is refused with a diagnostic
// of the given code and message at line:column, by Check() and by the build
// pipeline, which inlines helpers before it checks and must emit nothing.
func expectRefinementRejected(t *testing.T, source, code, message string, line, column int) {
	t.Helper()
	comp := New().WithSource("refinement_storage.oak", source)
	_, err := comp.Check().Get()
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) {
		t.Fatalf("want a diagnostic rejection, got %v", err)
	}
	found := false
	for _, d := range rejected.Diagnostics {
		if d == nil || d.Code != code || !strings.Contains(d.Message, message) {
			continue
		}
		found = found || (d.Range.Start.Line+1 == line && d.Range.Start.Character+1 == column)
	}
	if !found {
		t.Fatalf("no %s %q at %d:%d among:\n%v", code, message, line, column, err)
	}
	if generated, err := comp.EmitC().Get(); err == nil || generated != "" {
		t.Fatalf("the build pipeline accepted the program: %v\n%s", err, generated)
	}
}

// A scalar view is its record's storage at the target type
// (docs/spec/50-borrowing.md section 8d), so span_as, which writes, is not
// taken over a refined field, and no scalar view has a refined target,
// which would read storage as the refinement. The field test used to
// compare base names: the first program stored 999 into a Slot through
// span_as[u16] and read TABLE[999] unchecked, and a refined target was
// accepted by the checker and failed in the C compiler.
func TestScalarRefinementReinterpretationRejected(t *testing.T) {
	const slot = "Slot: type = u16 where value < u16(4)\n"
	const table = "TABLE: [4]u8 = [4]u8{ 1, 2, 3, 4 }\nget: (i: Slot): u8 = TABLE[i]\n"
	const refined = "Rec: type = struct { p: Slot, q: Slot }\n"
	const plain = "Raw: type = struct { p: u16, q: u16 }\n"
	const recs = "  recs: [1]Rec = [1]Rec{ Rec { p: Slot(1), q: Slot(2) } }\n"
	const raws = "  raws: [1]Raw = [1]Raw{ Raw { p: 999, q: 2 } }\n"
	for _, tc := range []struct {
		name, source, message string
		line, column          int
	}{
		// The review's program, named after its probe (MS-10).
		{"r08", "BIG: u16 = 999\n" + slot + table + refined + "main: (): i32 {\n" + recs + "  true ? {\n    sp: [*]Rec = span(&recs)\n    s: [*]u16 = span_as[u16](sp)\n    s[0] = BIG\n  }\n  i32(get(recs[0].p))\n}",
			"span_as[u16]: field p of Rec holds the refinement Slot, which a store through the span would bypass", 10, 30},
		{"span parameter", slot + refined + "poke: (rows: [*]Rec): () {\n  s: [*]u16 = span_as[u16](rows)\n  s[0] = 999\n}\nmain: (): i32 = 0",
			"span_as[u16]: field p of Rec holds the refinement Slot", 4, 28},
		{"second field", slot + "Rec: type = struct { p: u16, q: Slot }\nmain: (): i32 {\n  recs: [1]Rec = [1]Rec{ Rec { p: 1, q: Slot(2) } }\n  true ? {\n    sp: [*]Rec = span(&recs)\n    s: [*]u16 = span_as[u16](sp)\n    s[1] = 999\n  }\n  0\n}",
			"span_as[u16]: field q of Rec holds the refinement Slot", 7, 30},
		{"array field", slot + "Rec: type = struct { ps: [2]Slot }\nmain: (): i32 {\n  recs: [1]Rec = [1]Rec{ Rec { ps: [2]Slot{ Slot(1), Slot(2) } } }\n  true ? {\n    sp: [*]Rec = span(&recs)\n    s: [*]u16 = span_as[u16](sp)\n    s[1] = 999\n  }\n  0\n}",
			"span_as[u16]: field ps of Rec holds the refinement Slot", 7, 30},
		{"record template at a refinement", slot + "Pair[T]: type = struct { a: T, b: T }\nmain: (): i32 {\n  recs: [1]Pair[Slot]\n  true ? {\n    sp: [*]Pair[Slot] = span(&recs)\n    s: [*]u16 = span_as[u16](sp)\n    s[0] = 999\n  }\n  0\n}",
			"span_as[u16]: field a of Pair[Slot] holds the refinement Slot", 7, 30},
		{"template application", "IrqId[N: u32]: type = u16 where value < N\nRec: type = struct { p: IrqId[4], q: IrqId[4] }\nmain: (): i32 {\n  recs: [1]Rec = [1]Rec{ Rec { p: 1, q: 2 } }\n  true ? {\n    sp: [*]Rec = span(&recs)\n    s: [*]u16 = span_as[u16](sp)\n    s[0] = 999\n  }\n  0\n}",
			"span_as[u16]: field p of Rec holds the refinement IrqId[4]", 7, 30},
		// A refined target would read storage as a refinement.
		{"view to a refined target", slot + table + plain + "main: (): i32 {\n" + raws + "  flat: []Slot = view_as[Slot](view(&raws))\n  i32(get(flat[0]))\n}",
			"view_as[Slot]: the target is a fixed-width integer or floating-point type, not the refinement Slot", 7, 26},
		{"span to a refined target", slot + plain + "main: (): i32 {\n" + raws + "  true ? {\n    sp: [*]Raw = span(&raws)\n    s: [*]Slot = span_as[Slot](sp)\n    s[0] = Slot(1)\n  }\n  0\n}",
			"span_as[Slot]: the target is a fixed-width integer or floating-point type, not the refinement Slot", 7, 26},
		{"view to the fields' refinement", slot + refined + "main: (): i32 {\n" + recs + "  flat: []Slot = view_as[Slot](view(&recs))\n  i32(flat[0])\n}",
			"view_as[Slot]: the target is a fixed-width integer or floating-point type, not the refinement Slot", 5, 26},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expectRefinementRejected(t, tc.source, typechecker.CodeRefinementStorage, tc.message, tc.line, tc.column)
		})
	}
}

// Records without refined fields keep their scalar views. view_as only
// reads, so it is still taken over refined fields, which it reads at their
// base; such a record is written through its own span, where each field
// has its type.
func TestScalarRefinementReinterpretationAdmitted(t *testing.T) {
	const viewed = `
Slot: type = u16 where value < u16(4)
TABLE: [4]u8 = [4]u8{ 1, 2, 3, 4 }
get: (i: Slot): u8 = TABLE[i]
Raw: type = struct { p: u16, q: [2]u16 }
Rec: type = struct { p: Slot, q: Slot }
total: (v: []u16): u16 {
  t: u16 = 0
  i: u32 = 0
  while i < len(v) {
    t = t + v[i]
    i = i + 1
  }
  t
}
second: (rows: []Rec): u8 = get(rows[0].q)
main: (): i32 {
  raws: [2]Raw = [Raw { p: 1, q: [2, 3] }, Raw { p: 4, q: [5, 6] }]
  recs: [2]Rec = [Rec { p: Slot(1), q: Slot(2) }, Rec { p: Slot(3), q: Slot(0) }]
  flat: []u16 = view_as[u16](view(&raws))
  bases: []u16 = view_as[u16](view(&recs))
  // 1 + 2 + 3 + 4 + 5 + 6 = 21 in 6 scalars, 1 + 2 + 3 + 0 = 6 in 4,
  // TABLE[2] = 3, and 2 more
  i32(total(flat)) + i32_bits_u32(len(flat)) + i32(total(bases)) + i32_bits_u32(len(bases)) + i32(second(view(&recs))) + 2
}
`
	if got := interpretChecked(t, viewed); got != 42 {
		t.Fatalf("interpreted %d, want 42", got)
	}
	if got := buildAndReturn(t, "refinement_scalar_view", viewed); got != 42 {
		t.Fatalf("compiled %d, want 42", got)
	}
	// The interpreter has no aliasing storage for span_as
	// (docs/spec/50-borrowing.md section 8d), so the writable form is
	// compiled only.
	const spanned = `
Slot: type = u16 where value < u16(4)
TABLE: [4]u8 = [4]u8{ 1, 2, 3, 4 }
get: (i: Slot): u8 = TABLE[i]
Raw: type = struct { p: u16, q: u16 }
Rec: type = struct { p: Slot, q: Slot }
bump: (rows: [*]Rec): () {
  rows[0].p = Slot(3)
}
main: (): i32 {
  raws: [1]Raw = [Raw { p: 1, q: 2 }]
  recs: [1]Rec = [Rec { p: Slot(1), q: Slot(2) }]
  true ? {
    sp: [*]Raw = span(&raws)
    s: [*]u16 = span_as[u16](sp)
    s[0] = 30
    s[1] = s[1] + 6
  }
  true ? {
    bump(span(&recs))
  }
  // 30 + 8 + TABLE[3] = 42
  i32(raws[0].p) + i32(raws[0].q) + i32(get(recs[0].p))
}
`
	if got := buildAndReturn(t, "refinement_scalar_span", spanned); got != 42 {
		t.Fatalf("compiled %d, want 42", got)
	}
}

// A declaration without an initializer is the zero of its type, so it is
// admitted only when zero satisfies every refinement that value holds
// (docs/spec/20-types.md section 12). A sum's zero is its first variant
// with a zero payload (docs/spec/30-adts-patterns.md section 2). The walk
// used to stop at a sum and at a record template's instantiation: the
// first program was accepted and read TABLE[4294967295] unchecked.
func TestScalarRefinementZeroValueRejected(t *testing.T) {
	const pos = "Pos: type = u32 where value >= u32(1) && value < u32(5)\n"
	const table = "TABLE: [4]u8 = [4]u8{ 1, 2, 3, 4 }\nget: (i: Pos): u8 = TABLE[i - u32(1)]\n"
	const sum = "V: type = A: Pos | B: u32\n"
	const opt = "Opt[T]: type = Some: T | None\n"
	const box = "Box[T]: type = struct { v: T }\n"
	for _, tc := range []struct {
		name, source, message string
		line, column          int
	}{
		// The review's program, named after its probe (MS-11).
		{"r15", pos + table + sum + "main: (): i32 {\n  v: V\n  v ? | .A(p) => i32(get(p)) | .B(n) => 7\n}",
			"variable v: the zero value of V::A is outside the refinement Pos; initialize it", 6, 3},

		// A sum wherever a value-less declaration constructs one.
		{"global sum", pos + sum + "G: V\nmain: (): i32 = 0",
			"variable G: the zero value of V::A is outside the refinement Pos", 3, 1},
		{"sum in a record", pos + sum + "Holder: type = struct { n: u32, v: V }\nmain: (): i32 {\n  h: Holder\n  0\n}",
			"variable h: the zero value of Holder.v::A is outside the refinement Pos", 5, 3},
		{"array of sums", pos + sum + "main: (): i32 {\n  vs: [2]V\n  0\n}",
			"variable vs: the zero value of [2]V[]::A is outside the refinement Pos", 4, 3},
		{"sum in a sum", pos + sum + "W: type = X: V | Y\nmain: (): i32 {\n  w: W\n  0\n}",
			"variable w: the zero value of W::X::A is outside the refinement Pos", 5, 3},
		{"record in a sum", pos + "Rec: type = struct { p: Pos, q: u32 }\nW: type = X: Rec | Y\nmain: (): i32 {\n  w: W\n  0\n}",
			"variable w: the zero value of W::X.p is outside the refinement Pos", 5, 3},
		{"array payload", pos + "W: type = X: [2]Pos | Y\nmain: (): i32 {\n  w: W\n  0\n}",
			"variable w: the zero value of W::X[] is outside the refinement Pos", 4, 3},
		{"single variant", pos + "Id: type = Id: Pos\nmain: (): i32 {\n  x: Id\n  0\n}",
			"variable x: the zero value of Id::Id is outside the refinement Pos", 4, 3},
		{"in a match arm", pos + sum + "main: (): i32 {\n  v: V = .B(3)\n  v ? | .A(p) => 1 | .B(n) => {\n    w: V\n    2\n  }\n}",
			"variable w: the zero value of V::A is outside the refinement Pos", 6, 5},
		{"sum declared before its refinement", sum + pos + "main: (): i32 {\n  v: V\n  0\n}",
			"variable v: the zero value of V::A is outside the refinement Pos", 4, 3},

		// Generic sums and record templates, at their instantiation.
		{"generic sum", pos + opt + "main: (): i32 {\n  o: Opt[Pos]\n  0\n}",
			"variable o: the zero value of Opt[Pos]::Some is outside the refinement Pos", 4, 3},
		{"generic sum of a sum", pos + sum + opt + "main: (): i32 {\n  o: Opt[V]\n  0\n}",
			"variable o: the zero value of Opt[V]::Some::A is outside the refinement Pos", 5, 3},
		{"array of generic sums", pos + opt + "main: (): i32 {\n  os: [3]Opt[Pos]\n  0\n}",
			"variable os: the zero value of [3]Opt[Pos][]::Some is outside the refinement Pos", 4, 3},
		{"record template", pos + box + "main: (): i32 {\n  b: Box[Pos]\n  0\n}",
			"variable b: the zero value of Box[Pos].v is outside the refinement Pos", 4, 3},
		{"record template of two", pos + "Pair[A, B]: type = struct { a: A, b: B }\nmain: (): i32 {\n  p: Pair[u32, Pos]\n  0\n}",
			"variable p: the zero value of Pair[u32, Pos].b is outside the refinement Pos", 4, 3},
		{"record template holding a generic sum", pos + opt + "Holder[T]: type = struct { o: Opt[T], n: u32 }\nmain: (): i32 {\n  h: Holder[Pos]\n  0\n}",
			"variable h: the zero value of Holder[Pos].o::Some is outside the refinement Pos", 5, 3},
		{"record template of a generic sum", pos + opt + box + "main: (): i32 {\n  b: Box[Opt[Pos]]\n  0\n}",
			"variable b: the zero value of Box[Opt[Pos]].v::Some is outside the refinement Pos", 5, 3},
		{"generic sum of a record template", pos + opt + box + "main: (): i32 {\n  o: Opt[Box[Pos]]\n  0\n}",
			"variable o: the zero value of Opt[Box[Pos]]::Some.v is outside the refinement Pos", 5, 3},
		{"generic sum over a record template", pos + box + "Wrap[T]: type = W: Box[T] | E\nmain: (): i32 {\n  w: Wrap[Pos]\n  0\n}",
			"variable w: the zero value of Wrap[Pos]::W.v is outside the refinement Pos", 5, 3},
		{"const template", pos + "Ring[T, N: u32]: type = struct { items: [N]T, n: u32 }\nmain: (): i32 {\n  r: Ring[Pos, 4]\n  0\n}",
			"variable r: the zero value of Ring[Pos, 4].items[] is outside the refinement Pos", 4, 3},
		{"generic function body", pos + opt + "make[T]: (): Opt[T] {\n  o: Opt[T]\n  o\n}\nmain: (): i32 {\n  o: Opt[Pos] = make[Pos]()\n  0\n}",
			"variable o: the zero value of Opt[Pos]::Some is outside the refinement Pos", 4, 3},
		{"standard Optional", "import(std)\n" + pos + "main: (): i32 {\n  o: Optional[Pos]\n  0\n}",
			"variable o: the zero value of Option[Pos]::Some is outside the refinement Pos", 4, 3},
		{"standard Result", "import(std)\n" + pos + "main: (): i32 {\n  r: Result[Pos, u32]\n  0\n}",
			"variable r: the zero value of Result[Pos, u32]::Ok is outside the refinement Pos", 4, 3},

		// A refinement's own instances and shapes without a declared name.
		{"template application in a sum", "Id[N: u32]: type = u16 where value >= N\nW: type = X: Id[1] | Y\nmain: (): i32 {\n  w: W\n  0\n}",
			"variable w: the zero value of W::X is outside the refinement Id[1]", 4, 3},
		{"anonymous record", pos + "main: (): i32 {\n  r: { p: Pos, q: u32 }\n  0\n}",
			"is outside the refinement Pos", 3, 3},
		// The checker does not evaluate 128-bit predicates: the zero value
		// is refused rather than assumed.
		{"undecided predicate", "Big: type = u128 where value < u128(100)\nW: type = X: Big | Y\nmain: (): i32 {\n  w: W\n  0\n}",
			"variable w: the zero value of W::X is not proven inside the refinement Big", 4, 3},

		// The shapes the walk already covered, which no test held.
		{"scalar", pos + "main: (): i32 {\n  p: Pos\n  0\n}",
			"variable p: the zero value of Pos is outside the refinement Pos", 3, 3},
		{"array elements", pos + "main: (): i32 {\n  xs: [4]Pos\n  0\n}",
			"variable xs: the zero value of [4]Pos[] is outside the refinement Pos", 3, 3},
		{"record in an array", pos + "Rec: type = struct { p: Pos, q: u32 }\nmain: (): i32 {\n  rs: [2]Rec\n  0\n}",
			"variable rs: the zero value of [2]Rec[].p is outside the refinement Pos", 4, 3},
		{"global scalar", pos + "G: Pos\nmain: (): i32 = 0",
			"variable G: the zero value of Pos is outside the refinement Pos", 2, 1},
		{"global array", pos + "GS: [4]Pos\nmain: (): i32 = 0",
			"variable GS: the zero value of [4]Pos[] is outside the refinement Pos", 2, 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expectRefinementRejected(t, tc.source, typechecker.CodeRefinementShape, tc.message, tc.line, tc.column)
		})
	}
}

// The zero value of each declaration below satisfies every refinement it
// holds: a predicate zero satisfies, a refined payload in a variant that
// is not the first, an empty owned array, and a view, which construct no
// refined value.
func TestScalarRefinementZeroValueAdmitted(t *testing.T) {
	const src = `
Slot: type = u16 where value < u16(4)
Pos: type = u32 where value >= u32(1) && value < u32(5)
TABLE: [4]u8 = [4]u8{ 1, 2, 3, 4 }
at: (i: Slot): u8 = TABLE[i]
get: (i: Pos): u8 = TABLE[i - u32(1)]
First: type = A: Slot | B: u32
Later: type = B: u32 | A: Pos
Rec: type = struct { s: Slot, n: u32 }
Nested: type = X: Rec | Y
Holder: type = struct { v: Later, w: First }
G: First
GS: [2]Slot
first: (v: First): i32 = v ? | .A(s) => i32(at(s)) | .B(n) => 50
later: (v: Later): i32 = v ? | .B(n) => i32_bits_u32(n) + 2 | .A(p) => 50 + i32(get(p))
main: (): i32 {
  a: First
  b: Later
  r: Rec
  n: Nested
  h: Holder
  xs: [4]Slot
  vs: [2]Later
  none: [0]Pos
  rows: []Pos = view(&none)
  nested: i32 = n ? | .X(rec) => i32(at(rec.s)) + 2 | .Y => 50
  // 1 + 2 + 1 + 3 + 2 + 1 + 1 + 2 + 1 + 1 + 0 + 0 + 27 = 42
  first(a) + later(b) + i32(at(r.s)) + nested + later(h.v) + first(h.w) + i32(at(xs[3])) + later(vs[1]) + first(G) + i32(at(GS[1])) + i32_bits_u32(len(none)) + i32_bits_u32(len(rows)) + 27
}
`
	if _, err := New().WithSource("refinement_zero.oak", src).Check().Get(); err != nil {
		t.Fatal(err)
	}
	if got := interpretChecked(t, src); got != 42 {
		t.Fatalf("interpreted %d, want 42", got)
	}
	if got := buildAndReturn(t, "refinement_zero", src); got != 42 {
		t.Fatalf("compiled %d, want 42", got)
	}
	// Generic sums and record templates at a refinement. The interpreter
	// constructs no zero value for a generic sum, so these are compiled.
	const generic = `
Slot: type = u16 where value < u16(4)
Pos: type = u32 where value >= u32(1) && value < u32(5)
TABLE: [4]u8 = [4]u8{ 1, 2, 3, 4 }
at: (i: Slot): u8 = TABLE[i]
get: (i: Pos): u8 = TABLE[i - u32(1)]
Opt[T]: type = Some: T | None
Absent[T]: type = None | Some: T
Outcome[T, E]: type = Ok: T | Err: E
Box[T]: type = struct { v: T }
Pair[A, B]: type = struct { a: A, b: B }
main: (): i32 {
  some: Opt[Slot]
  none: Absent[Pos]
  ok: Outcome[u32, Pos]
  box: Box[Slot]
  pair: Pair[Slot, Absent[Pos]]
  table: [3]Absent[Pos]
  a: i32 = some ? | .Some(s) => i32(at(s)) | .None => 50
  b: i32 = none ? | .None => 2 | .Some(p) => 50 + i32(get(p))
  c: i32 = ok ? | .Ok(n) => i32_bits_u32(n) + 3 | .Err(p) => 50 + i32(get(p))
  d: i32 = pair.b ? | .None => 4 | .Some(p) => 50 + i32(get(p))
  e: i32 = table[2] ? | .None => 5 | .Some(p) => 50 + i32(get(p))
  // 1 + 2 + 3 + 4 + 5 + 1 + 1 + 25 = 42
  a + b + c + d + e + i32(at(box.v)) + i32(at(pair.a)) + 25
}
`
	if got := buildAndReturn(t, "refinement_zero_generic", generic); got != 42 {
		t.Fatalf("compiled %d, want 42", got)
	}
}

// An atomic cell holds a base value (docs/spec/65-machine-memory.md
// section 1): it starts at zero and atomic_fetch_add_* adds in place, so a
// cell of a refinement would hold values no construction checked. The
// checker used to accept the cell type and the C backend failed on it.
func TestScalarRefinementAtomicCellRejected(t *testing.T) {
	const slot = "Slot: type = u16 where value < u16(4)\n"
	const pos = "Pos: type = u32 where value >= u32(1) && value < u32(5)\n"
	for _, tc := range []struct {
		name, source, message string
		line, column          int
	}{
		{"fetch add past the predicate", slot + "TABLE: [4]u8 = [4]u8{ 1, 2, 3, 4 }\nat: (i: Slot): u8 = TABLE[i]\nmain: (): i32 {\n  cell: Atomic[Slot]\n  atomic_store_relaxed(cell, Slot(3))\n  old: Slot = atomic_fetch_add_relaxed(cell, Slot(3))\n  now: Slot = atomic_load_relaxed(cell)\n  i32(at(now))\n}",
			"Atomic[Slot]: an atomic cell holds a fixed-width integer, not the refinement Slot", 5, 16},
		{"zero cell", pos + "CELL: Atomic[Pos]\nmain: (): i32 {\n  p: Pos = atomic_load_relaxed(CELL)\n  i32_bits_u32(u32(p))\n}",
			"Atomic[Pos]: an atomic cell holds a fixed-width integer, not the refinement Pos", 2, 14},
		{"record field", slot + "Cursor: type = struct { head: Atomic[Slot], n: u32 }\nmain: (): i32 = 0",
			"Atomic[Slot]: an atomic cell holds a fixed-width integer, not the refinement Slot", 2, 38},
		{"array of cells", slot + "main: (): i32 {\n  cells: [2]Atomic[Slot]\n  0\n}",
			"Atomic[Slot]: an atomic cell holds a fixed-width integer, not the refinement Slot", 3, 20},
		{"span of cells", slot + "bump: (cells: [*]Atomic[Slot]): () {\n  atomic_store_relaxed(cells[0], Slot(1))\n}\nmain: (): i32 = 0",
			"Atomic[Slot]: an atomic cell holds a fixed-width integer, not the refinement Slot", 2, 25},
		{"template application", "IrqId[N: u32]: type = u16 where value < N\nmain: (): i32 {\n  cell: Atomic[IrqId[4]]\n  0\n}",
			"Atomic[IrqId[4]]: an atomic cell holds a fixed-width integer, not the refinement IrqId[4]", 3, 23},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expectRefinementRejected(t, tc.source, typechecker.CodeRefinementStorage, tc.message, tc.line, tc.column)
		})
	}
}

// The cell is declared at the base: a refined value is stored freely, and
// a loaded value returns to the refinement through the construction.
func TestScalarRefinementAtomicCellAtBase(t *testing.T) {
	const src = `
Slot: type = u16 where value < u16(4)
TABLE: [4]u8 = [4]u8{ 1, 2, 3, 4 }
at: (i: Slot): u8 = TABLE[i]
CELL: Atomic[u16]
main: (): i32 {
  s: Slot = Slot(3)
  atomic_store_relaxed(CELL, s)
  old: u16 = atomic_fetch_add_relaxed(CELL, 3)
  now: u16 = atomic_load_relaxed(CELL)
  back: Slot = Slot(now & 3)
  // 3 + 6 + TABLE[2] + 30 = 42
  i32(old) + i32(now) + i32(at(back)) + 30
}
`
	output, err := New().WithSource("refinement_atomic.oak", src).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(output, "_Atomic") {
		t.Fatalf("the cell is not atomic storage:\n%s", output)
	}
	if got := buildAndReturn(t, "refinement_atomic", src); got != 42 {
		t.Fatalf("compiled %d, want 42", got)
	}
}

// The same rules hold when the refinement, the sum and the record are
// declared in an imported package.
func TestScalarRefinementStorageAcrossPackages(t *testing.T) {
	const lib = `package lib

pub Pos: type = u32 where value >= u32(1) && value < u32(5)
pub Slot: type = u16 where value < u16(4)
pub V: type = A: Pos | B: u32
pub Later: type = B: u32 | A: Pos
pub Opt[T]: type = Some: T | None
pub Box[T]: type = struct { v: T }
pub Rec: type = struct { p: Slot, q: Slot }
pub Raw: type = struct { p: u16, q: u16 }

TABLE: [4]u8 = [4]u8{ 1, 2, 3, 4 }
pub at: (i: Slot): u8 = TABLE[i]
pub rec: (): Rec = Rec { p: Slot(1), q: Slot(2) }
pub raw: (): Raw = Raw { p: 1, q: 2 }
`
	const header = "package main\n\nlib := import(\"example.com/hello/lib\")\n\n"
	for _, tc := range []struct{ name, main, code, message string }{
		{"sum", "main: (): i32 {\n  v: lib.V\n  0\n}\n",
			typechecker.CodeRefinementShape, "::A is outside the refinement"},
		{"generic sum", "main: (): i32 {\n  o: lib.Opt[lib.Pos]\n  0\n}\n",
			typechecker.CodeRefinementShape, "::Some is outside the refinement"},
		{"record template", "main: (): i32 {\n  b: lib.Box[lib.Pos]\n  0\n}\n",
			typechecker.CodeRefinementShape, ".v is outside the refinement"},
		{"scalar view", "main: (): i32 {\n  recs: [1]lib.Rec = [lib.rec()]\n  true ? {\n    sp: [*]lib.Rec = span(&recs)\n    s: [*]u16 = span_as[u16](sp)\n    s[0] = 999\n  }\n  i32(lib.at(recs[0].p))\n}\n",
			typechecker.CodeRefinementStorage, "span_as[u16]: field p of"},
		{"atomic cell", "main: (): i32 {\n  cell: Atomic[lib.Slot]\n  0\n}\n",
			typechecker.CodeRefinementStorage, "an atomic cell holds a fixed-width integer"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root := writeModule(t, map[string]string{"oak.mod": helloManifest, "lib/lib.oak": lib, "main.oak": header + tc.main})
			rejected := expectModuleError(t, root, "", tc.code)
			if !strings.Contains(rejected.Error(), tc.message) {
				t.Fatalf("no %q among:\n%v", tc.message, rejected)
			}
		})
	}
	// The sound neighbors: a later variant's refined payload, a predicate
	// zero satisfies, and a scalar view of unrefined fields.
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "lib/lib.oak": lib, "main.oak": header + `main: (): i32 {
  later: lib.Later
  some: lib.Opt[lib.Slot]
  box: lib.Box[lib.Slot]
  raws: [1]lib.Raw = [lib.raw()]
  flat: []u16 = view_as[u16](view(&raws))
  a: i32 = later ? | .B(n) => 30 | .A(p) => 50
  b: i32 = some ? | .Some(s) => i32(lib.at(s)) | .None => 50
  // 30 + 1 + 1 + 3 + 7 = 42
  a + b + i32(lib.at(box.v)) + i32(flat[0]) + i32(flat[1]) + 7
}
`})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v), want 42", code, abnormal)
	}
}
