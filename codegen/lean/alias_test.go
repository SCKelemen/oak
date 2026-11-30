package lean

import (
	"strings"
	"testing"
)

// A writable window bound by subslice, by a span variable, or with its type
// inferred aliases its owner exactly as a slice window does: the
// extraction records its start and writes it back after every statement
// that rebinds it (docs/spec/95-extraction.md section 3a). Before this,
// only `owner[a:b]` and `span(&owner)` under an explicit annotation were
// windows; every other form was an untracked copy whose stores were lost.
func TestExtractionSubsliceWindowsWriteBack(t *testing.T) {
	out, err := extract(t, `
fill: (s: [*]u8, v: u8): () {
  s[0] = v
}
by_subslice: (dst: [*]u8, x: u8): u32 {
  part: [*]u8 = subslice(dst, u32(1), u32(2))
  fill(part, x)
  u32(part[0])
}
by_variable: (dst: [*]u8, x: u8): u32 {
  other: [*]u8 = dst
  other[0] = x
  u32(other[0])
}
inferred: (dst: [*]u8, x: u8): u32 {
  part := subslice(dst, u32(1), u32(2))
  part[0] = x
  tail := dst[4:6]
  tail[1] = x
  u32(dst[1])
}
`)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"let part_lo : Nat := (1 : UInt32).toNat",
		"let (r1, part) ← fill part x fuel\n  let dst := ((dst.extract 0 part_lo) ++ part ++ (dst.extract (part_lo + part.size) dst.size))",
		"let other : Array UInt8 := dst\n  let other := other.setIfInBounds 0 x\n  let dst := other",
		"let part := part.setIfInBounds 0 x\n  let dst := ((dst.extract 0 part_lo) ++ part ++ (dst.extract (part_lo + part.size) dst.size))",
		"let tail_lo : Nat := 4",
		"let tail := tail.setIfInBounds 1 x\n  let dst := ((dst.extract 0 tail_lo) ++ tail ++ (dst.extract (tail_lo + tail.size) dst.size))",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("window write-back lacks %q in:\n%s", want, out)
		}
	}
}

// A window of a window reaches its parent before the parent is copied
// outward. The write-backs used to be emitted in scope order, owner first,
// so the outer owner received the parent's value from before the store.
func TestExtractionNestedWindowOrder(t *testing.T) {
	out, err := extract(t, `
nested: (x: u8): u8 {
  local: [8]u8
  true ? { parent: [*]u8 = span(&local)
    left: [*]u8 = parent[0:4]
    left[2] = x }
  local[2]
}
`)
	if err != nil {
		t.Fatal(err)
	}
	inner := strings.Index(out, "let parent := ((parent.extract 0 left_lo) ++ left")
	outer := strings.Index(out, "let local_ := parent")
	if inner < 0 || outer < 0 || inner > outer {
		t.Fatalf("the parent must be written back before its owner (inner at %d, outer at %d) in:\n%s", inner, outer, out)
	}
}

// A call that writes outside statement position: in a loop condition the
// written span is a write of the loop, and in a result expression the
// window is written back before the function returns its owner.
func TestExtractionWritesOutsideStatements(t *testing.T) {
	out, err := extract(t, `
step: (s: [*]u8, v: u8): Bool {
  s[0] = s[0] + u8(1)
  s[0] < v
}
bump: (s: [*]u8, v: u8): u32 {
  s[0] = v
  u32(s[0])
}
in_condition: (dst: [*]u8): u32 {
  n: u32 = 0
  while step(dst, u8(15)) {
    n = n + u32(1)
  }
  n
}
in_result: (dst: [*]u8, x: u8): u32 {
  part: [*]u8 = dst[2:4]
  bump(part, x)
}
`)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"def in_condition.loop1 (dst : Array UInt8) (n : UInt32) : Nat → Option (Array UInt8 × UInt32)",
		"let (dst, n) ← in_condition.loop1 dst n fuel",
		"let (r1, part) ← bump part x fuel\n  let dst := ((dst.extract 0 part_lo) ++ part ++ (dst.extract (part_lo + part.size) dst.size))\n  pure (r1, dst)",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("extraction lacks %q in:\n%s", want, out)
		}
	}
}

// Every writable borrow whose owner the extraction cannot name is refused
// with the function and the binding in the message; none is extracted as
// a copy (docs/spec/95-extraction.md section 3a).
func TestExtractionRefusesUntrackedAliases(t *testing.T) {
	const prelude = `
Holder[R]: type = struct { data: Span[u8, R], n: u32 }
Carrier: type = Full: [*]u8 | Empty
hold[R]: (data: Span[u8, R]): Holder[R] = Holder { data: data, n: u32(0) }
pick: (s: [*]u8): [*]u8 = subslice(s, u32(1), u32(2))
carry: (s: [*]u8): Carrier = .Full(s)
fill: (s: [*]u8, v: u8): () { s[0] = v }
next: (s: [*]u8): u32 {
  s[0] = s[0] + u8(1)
  u32(s[0])
}
`
	cases := []struct{ name, source, want string }{
		{"returned span", `
f: (dst: [*]u8, x: u8): () {
  p: [*]u8 = pick(dst)
  p[0] = x
}`, "lean: f: span p = pick(dst) is outside the extracted subset: its owner is not tracked"},
		{"chosen span", `
f: (dst: [*]u8, x: u8): () {
  p: [*]u8 = x > u8(5) ? { subslice(dst, u32(0), u32(2)) } | { subslice(dst, u32(4), u32(2)) }
  p[0] = x
}`, "lean: f: span p = "},
		{"window of a field", `
f[R]: (h: Holder[R], x: u8): () {
  w: [*]u8 = subslice(h.data, u32(1), u32(2))
  w[0] = x
}`, "is outside the extracted subset: its owner is not tracked"},
		{"local record holding a span", `
f: (dst: [*]u8, x: u8): () {
  h: Holder = hold(dst)
  h.data[0] = x
}`, "lean: f: local h holds a writable span in a record, which is outside the extracted subset"},
		{"window as an argument", `
f: (dst: [*]u8, x: u8): () {
  fill(subslice(dst, u32(1), u32(2)), x)
}`, "lean: f: writable argument subslice(dst, u32(1), u32(2)) to fill is outside the extracted subset: it must name its owner"},
		{"field as an argument", `
f[R]: (h: Holder[R], x: u8): () {
  fill(h.data, x)
}`, "to fill is outside the extracted subset: it must name its owner"},
		{"span payload pattern", `
f: (dst: [*]u8, x: u8): () {
  carry(dst) ?
    | .Full(p) => { p[0] = x }
    | .Empty => { }
}`, "binds a writable span, which is outside the extracted subset"},
		{"window start that calls", `
f: (dst: [*]u8, x: u8): () {
  local: [4]u8
  part: [*]u8 = subslice(dst, next(span(&local)), u32(2))
  part[0] = x
}`, "lean: f: window part starts at next(span((&local))), which calls a function; this is outside the extracted subset"},
		{"window start name taken", `
f: (dst: [*]u8, x: u8): u32 {
  part_lo: u32 = u32(4)
  part: [*]u8 = subslice(dst, u32(1), u32(2))
  part[0] = x
  part_lo
}`, "lean: f: window part needs the name part_lo for its start"},
	}
	for _, tc := range cases {
		out, err := extract(t, prelude+tc.source)
		if err == nil {
			t.Errorf("%s: extracted a shape with an untracked alias:\n%s", tc.name, out)
			continue
		}
		if !strings.Contains(err.Error(), tc.want) {
			t.Errorf("%s: error %q lacks %q", tc.name, err.Error(), tc.want)
		}
	}
}

// A function that builds and returns a record holding a span, and one that
// takes such a record as a parameter, stay inside the subset: the record
// is a value there, and the caller of the second rebinds it.
func TestExtractionSpanRecordsAsParametersAndResults(t *testing.T) {
	out, err := extract(t, `
Holder[R]: type = struct { data: Span[u8, R], n: u32 }
hold[R]: (data: Span[u8, R]): Holder[R] = Holder { data: data, n: u32(0) }
poke[R]: (h: Holder[R], v: u8): () { h.data[1] = v }
relay[R]: (h: Holder[R], v: u8): u32 {
  poke(h, v)
  u32(h.data[1])
}
`)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"def hold (data : Array UInt8) (fuel : Nat) : Option (Holder × Array UInt8) := do",
		"def poke (h : Holder) (v : UInt8) (fuel : Nat) : Option (Unit × Holder) := do",
		"let (r1, h) ← poke h v fuel",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("extraction lacks %q in:\n%s", want, out)
		}
	}
}

// Names: a source name Lean cannot read is escaped, two names that would
// render alike are refused, and the names the translation generates avoid
// the function's own (docs/spec/95-extraction.md section 4a).
func TestExtractionNames(t *testing.T) {
	for name, want := range map[string]string{
		"plain":         "plain",
		"end":           "end_",
		"_private":      "_private",
		"0clos_lit_0":   "oak_name__0clos_ulit_u0",
		"0clos_1_2_run": "oak_name__0clos_u1_u2_urun",
		"a.b":           "oak_name__a_db",
		"naïve":         "oak_name__na_x0000efve",
	} {
		if got := ident(name); got != want {
			t.Errorf("ident(%q) = %q, want %q", name, got, want)
		}
		if again := ident(ident(name)); again != ident(name) {
			t.Errorf("ident is not idempotent on %q: %q", name, again)
		}
	}

	if out, err := extract(t, `
end: (x: u32): u32 = x + u32(1)
end_: (x: u32): u32 = x + u32(2)
both: (x: u32): u32 = end(x) + end_(x)
`); err == nil || !strings.Contains(err.Error(), "both render as the Lean name end_") {
		t.Errorf("two functions rendering alike: got %v\n%s", err, out)
	}
	if out, err := extract(t, `
locals: (x: u32): u32 {
  end: u32 = x + u32(1)
  end_: u32 = x + u32(2)
  end + end_
}
`); err == nil || !strings.Contains(err.Error(), "lean: locals: the names end and end_ both render as the Lean identifier end_") {
		t.Errorf("two locals rendering alike: got %v\n%s", err, out)
	}

	// A local named like a hoisted result keeps its value: the call binds
	// the next free name.
	out, err := extract(t, `
twice: (x: u32): u32 = x * u32(2)
temps: (x: u32): u32 {
  r1: u32 = u32(5)
  y: u32 = twice(x)
  r1 + y
}
`)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"let r1 : UInt32 := (5 : UInt32)", "let r2 ← twice x fuel", "let y : UInt32 := r2", "pure (r1 + y)"} {
		if !strings.Contains(out, want) {
			t.Fatalf("temps lacks %q in:\n%s", want, out)
		}
	}
}

// A direct window is admitted only when it has a single named owner and
// the call has no other explicit or implicit borrowed state.
func TestExtractionDirectWindowBoundary(t *testing.T) {
	const prelude = `
global: u32 = 0
clear: (dst: [*]u32): () { dst[0] = 0 }
step: (dst: [*]u32): u32 { dst[0] = 1; dst[0] }
next: (): u32 { global = global + u32(1); global }
touch: (dst: [*]u32): () { dst[0] = global; global = 1 }
`
	for _, tc := range []struct{ name, source, want string }{
		{"computed owner", `clear(subslice(subslice(dst, u32(0), u32(2)), u32(0), u32(1)))`, "it must name its owner"},
		{"bracket slice", `clear(dst[0:1])`, "it must name its owner"},
		{"package state", `touch(subslice(dst, u32(0), u32(1)))`, "it must name its owner"},
		{"nested argument", `value: u32 = step(subslice(dst, u32(0), u32(1)))`, "it must name its owner"},
		{"effectful start", `clear(subslice(dst, next(), u32(1)))`, "bound that needs a do binding"},
		{"effectful count", `clear(subslice(dst, u32(0), next()))`, "bound that needs a do binding"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := extract(t, prelude+"\nrun: (dst: [*]u32): () { "+tc.source+" }")
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("got %v, want refusal containing %q", err, tc.want)
			}
		})
	}
}
