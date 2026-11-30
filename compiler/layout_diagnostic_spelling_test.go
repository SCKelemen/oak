package compiler

import (
	"errors"
	"strings"
	"testing"
)

// The layout stages know an instance of a generic record or sum by the
// symbol of its specialization, which is the name of the emitted type, and
// their diagnostics printed it: "size_of[Opt_u8]()" for a claim the source
// wrote over Opt[u8], "tagged union Opt_string has no layout", "the packed
// record Wire_u32", and a help line that told the reader to write
// `local: [2]Box_u32`. A message spells an instance as the application the
// source writes (docs/spec/15-diagnostics.md section 4), from the checker's
// record of the instantiation (typechecker.SourceSpelling): in the title,
// in the model's reasons, and in each note and help line. The symbols
// themselves, and the emitted C, are what they were
// (TestLayoutBuiltinsAskAboutEveryPlacedType holds the typedefs).
//
// A layout builtin in a template is one call at one position for every
// instantiation, so a refusal says which instantiation it is about, as a
// failed claim does: "size_of[string]() in size[string] has no value".
func TestLayoutDiagnosticsSpellAnInstanceAsTheSourceWritesIt(t *testing.T) {
	const viewNote = "  = note: a view or span is a pointer to its elements, and every access through it is an aligned one, here and in each function it is passed to (docs/spec/50-borrowing.md section 2a)"
	for _, tt := range []struct {
		name, src, phase string
		want             []string // every line of the rejection after the first
	}{
		{
			name:  "claim over an instance of a generic sum",
			phase: "static_assert",
			src: `Opt[T]: type = Some: T | None
static_assert(size_of[Opt[u8]]() == u32(9))
main: (): i32 = 0
`,
			want: []string{
				"error[OAK-R0302]: 2:34: static_assert failed: size_of[Opt[u8]]() == u32(9) is false: the left side is 8 and the right side is 9",
				"  = note: Oak's layout model (docs/spec/40-records.md section 6b): size_of[Opt[u8]]() is 8",
			},
		},
		{
			name:  "claims over nested instances, arrays of them, a field and a refinement",
			phase: "static_assert",
			src: `Opt[T]: type = Some: T | None
Box[T]: type = struct { v: T }
IrqId[N: u32]: type = u16 where value < N
static_assert(size_of[[4]Opt[Box[u8]]]() == u32(9))
static_assert(align_of[[]Opt[u8]]() == u32(9))
static_assert(offset_of[Box[Opt[u8]]](v) == u32(9))
static_assert(size_of[[3]IrqId[4]]() == u32(9))
main: (): i32 = 0
`,
			want: []string{
				"error[OAK-R0302]: 4:42: static_assert failed: size_of[[4]Opt[Box[u8]]]() == u32(9) is false: the left side is 32 and the right side is 9",
				"  = note: Oak's layout model (docs/spec/40-records.md section 6b): size_of[[4]Opt[Box[u8]]]() is 32",
				"error[OAK-R0302]: 5:37: static_assert failed: align_of[[]Opt[u8]]() == u32(9) is false: the left side is 8 and the right side is 9",
				"  = note: Oak's layout model (docs/spec/40-records.md section 6b): align_of[[]Opt[u8]]() is 8",
				"error[OAK-R0302]: 6:42: static_assert failed: offset_of[Box[Opt[u8]]](v) == u32(9) is false: the left side is 0 and the right side is 9",
				"  = note: Oak's layout model (docs/spec/40-records.md section 6b): offset_of[Box[Opt[u8]]](v) is 0",
				"error[OAK-R0302]: 7:38: static_assert failed: size_of[[3]IrqId[4]]() == u32(9) is false: the left side is 6 and the right side is 9",
				"  = note: Oak's layout model (docs/spec/40-records.md section 6b): size_of[[3]IrqId[4]]() is 6",
			},
		},
		{
			name:  "builtin over an instance the model cannot place",
			phase: "static_assert",
			src: `Opt[T]: type = Some: T | None
main: (): i32 = i32_bits_u32(size_of[Opt[string]]())
`,
			want: []string{
				"error[OAK-R0303]: 2:50: size_of[Opt[string]]() has no value in Oak's layout model: tagged union Opt[string] has no layout: variant Some: the type string has no established placement",
			},
		},
		{
			name:  "the model's reasons, through a record, an array and an instance of an instance",
			phase: "static_assert",
			src: `Opt[T]: type = Some: T | None
Box[T]: type = struct { v: T }
Deep[T]: type = struct { a: u8, b: [2]Opt[T] }
Rec: type = struct { a: u8, b: Opt[string] }
a: (): u32 = size_of[Opt[Box[string]]]()
b: (): u32 = size_of[[4]Box[Opt[string]]]()
c: (): u32 = size_of[Deep[string]]()
d: (): u32 = size_of[Rec]()
e: (): u32 = size_of[[4294967295]Opt[u64]]()
main: (): i32 = i32_bits_u32(a() + b() + c() + d() + e())
`,
			want: []string{
				"error[OAK-R0303]: 5:39: size_of[Opt[Box[string]]]() has no value in Oak's layout model: tagged union Opt[Box[string]] has no layout: variant Some: record Box[string] has no layout: field v: the type string has no established placement",
				"error[OAK-R0303]: 6:42: size_of[[4]Box[Opt[string]]]() has no value in Oak's layout model: record Box[Opt[string]] has no layout: field v: tagged union Opt[string] has no layout: variant Some: the type string has no established placement",
				"error[OAK-R0303]: 7:35: size_of[Deep[string]]() has no value in Oak's layout model: record Deep[string] has no layout: field b: tagged union Opt[string] has no layout: variant Some: the type string has no established placement",
				"error[OAK-R0303]: 8:26: size_of[Rec]() has no value in Oak's layout model: record Rec has no layout: field b: tagged union Opt[string] has no layout: variant Some: the type string has no established placement",
				"error[OAK-R0303]: 9:43: size_of[[4294967295]Opt[u64]]() has no value in Oak's layout model: the array [4294967295]Opt[u64] is larger than a u32 can count",
			},
		},
		{
			name:  "builtin in a generic function names the instantiation",
			phase: "static_assert",
			src: `Box[T]: type = struct { v: T }
size[T]: (x: T): u32 = size_of[T]()
boxed[T]: (x: T): u32 = size_of[Box[T]]()
main: (): i32 = i32_bits_u32(size("hello") + boxed("hello") + size(u8(1)) + boxed(u8(1)))
`,
			want: []string{
				"error[OAK-R0303]: 2:34: size_of[string]() in size[string] has no value in Oak's layout model: the type string has no established placement",
				"error[OAK-R0303]: 3:40: size_of[Box[string]]() in boxed[string] has no value in Oak's layout model: record Box[string] has no layout: field v: the type string has no established placement",
			},
		},
		{
			name:  "claim in a generic function at an instance",
			phase: "static_assert",
			src: `Opt[T]: type = Some: T | None
Box[T]: type = struct { v: T }
f[T]: (x: T): u32 {
  static_assert(size_of[Box[T]]() == u32(8))
  size_of[Box[T]]()
}
main: (): i32 {
  o: Opt[u8] = .Some(u8(1))
  i32_bits_u32(f(o) + f(u16(1)))
}
`,
			want: []string{
				"error[OAK-R0302]: 4:35: static_assert in f[u16] failed: size_of[Box[u16]]() == u32(8) is false: the left side is 2 and the right side is 8",
				"  = note: Oak's layout model (docs/spec/40-records.md section 6b): size_of[Box[u16]]() is 2",
			},
		},
		{
			name:  "claim in a generic function, false at an instance",
			phase: "static_assert",
			src: `Opt[T]: type = Some: T | None
Box[T]: type = struct { v: T }
f[T]: (x: T): u32 {
  static_assert(size_of[Box[T]]() == u32(2))
  size_of[Box[T]]()
}
main: (): i32 {
  o: Opt[u8] = .Some(u8(1))
  i32_bits_u32(f(o) + f(u16(1)))
}
`,
			want: []string{
				"error[OAK-R0302]: 4:35: static_assert in f[Opt[u8]] failed: size_of[Box[Opt[u8]]]() == u32(2) is false: the left side is 8 and the right side is 2",
				"  = note: Oak's layout model (docs/spec/40-records.md section 6b): size_of[Box[Opt[u8]]]() is 8",
			},
		},
		{
			name:  "view of an array inside an instance of a packed record",
			phase: "layout",
			src: `Wire[T]: type = struct(packed) { tag: u8, words: [2]T }
total: (v: []u32): u32 = v[0] + v[1]
main: (): i32 {
  w: Wire[u32]
  w.tag = u8(1)
  w.words = [u32(1), u32(2)]
  i32_bits_u32(total(view(&w.words)))
}
`,
			want: []string{
				"error[OAK-R0304]: 7:29: cannot take a view of w.words: the packed record Wire[u32] aligns it to 1 byte, and its u32 elements need 4-byte alignment",
				"  = note: Wire[u32] places its fields back to back: words is at offset 1, and Wire[u32] itself is aligned to 1 byte (docs/spec/40-records.md section 6a)",
				viewNote,
				"  = help: copy the field into a local and borrow the local (`local: [2]u32 = w.words`); or declare Wire[u32] without packed",
			},
		},
		{
			name:  "span of an array of instances inside an instance of a packed record",
			phase: "layout",
			src: `Box[T]: type = struct { v: T }
Wire[T]: type = struct(packed) { tag: u8, words: [2]T }
Outer[T]: type = struct { inner: Wire[T] }
bump: (v: [*]Box[u32]): () { v[0].v = u32(7) }
main: (): i32 {
  o: Outer[Box[u32]]
  o.inner.tag = u8(1)
  bump(span(&o.inner.words))
  i32_bits_u32(o.inner.words[0].v)
}
`,
			want: []string{
				"error[OAK-R0304]: 8:21: cannot take a span of o.inner.words: the packed record Wire[Box[u32]] aligns it to 1 byte, and its Box[u32] elements need 4-byte alignment",
				"  = note: Wire[Box[u32]] places its fields back to back: words is at offset 1, and Wire[Box[u32]] itself is aligned to 1 byte (docs/spec/40-records.md section 6a)",
				viewNote,
				"  = help: copy the field into a local, take the span of the local and assign it back (`local: [2]Box[u32] = o.inner.words`, then `o.inner.words = local`); or declare Wire[Box[u32]] without packed",
			},
		},
		{
			name:  "view inside an instance of a packed record the model cannot place",
			phase: "layout",
			src: `Wire[T]: type = struct(packed) { name: string, words: [2]T }
total: (v: []u32): u32 = v[0] + v[1]
main: (): i32 {
  w: Wire[u32]
  w.words = [u32(1), u32(2)]
  i32_bits_u32(total(view(&w.words)))
}
`,
			want: []string{
				"error[OAK-R0304]: 6:29: cannot take a view of w.words: it is inside the packed record Wire[u32], and the layout model cannot show it aligned for its elements: record Wire[u32] has no layout: field name: the type string has no established placement",
				viewNote,
				"  = help: copy the field into a local and borrow the local (`local: [2]u32 = w.words`); or declare Wire[u32] without packed",
			},
		},
		{
			// The instance's symbol is the reserved one here, which every
			// renderer decodes (modules.DemangleText): the two routes to the
			// source's spelling agree.
			name:  "instance whose customary symbol a declaration holds",
			phase: "static_assert",
			src: `Opt[T]: type = Some: T | None
Opt_u8: type = struct { a: u8 }
Opt_string: type = struct { a: u8 }
static_assert(size_of[Opt[u8]]() == u32(9))
static_assert(size_of[Opt_u8]() == u32(9))
main: (): i32 = i32_bits_u32(size_of[Opt[string]]())
`,
			want: []string{
				"error[OAK-R0302]: 4:34: static_assert failed: size_of[Opt[u8]]() == u32(9) is false: the left side is 8 and the right side is 9",
				"  = note: Oak's layout model (docs/spec/40-records.md section 6b): size_of[Opt[u8]]() is 8",
				"error[OAK-R0302]: 5:33: static_assert failed: size_of[Opt_u8]() == u32(9) is false: the left side is 1 and the right side is 9",
				"  = note: Oak's layout model (docs/spec/40-records.md section 6b): size_of[Opt_u8]() is 1",
				"error[OAK-R0303]: 6:50: size_of[Opt[string]]() has no value in Oak's layout model: tagged union Opt[string] has no layout: variant Some: the type string has no established placement",
			},
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			for emitter, emit := range map[string]func(Compilation) error{
				"Check": func(comp Compilation) error { _, err := comp.Check().Get(); return err },
				"EmitC": func(comp Compilation) error { _, err := comp.EmitC().Get(); return err },
			} {
				err := emit(New().WithSource("spelling.oak", tt.src))
				var rejected *DiagnosticError
				if !errors.As(err, &rejected) || rejected.Phase != tt.phase {
					t.Fatalf("%s: want a rejection in the %s stage, got %T: %v", emitter, tt.phase, err, err)
				}
				want := tt.phase + " failed:\n" + strings.Join(tt.want, "\n")
				if got := rejected.Error(); got != want {
					t.Errorf("%s rejects with:\n%s\nwant:\n%s", emitter, got, want)
				}
			}
		})
	}
}
