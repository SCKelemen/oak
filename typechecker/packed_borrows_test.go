package typechecker

import (
	"fmt"
	"strings"
	"testing"
)

// checkedPackedBorrows checks a program and returns what the checker
// recorded for the layout model (docs/spec/50-borrowing.md section 2a).
func checkedPackedBorrows(t *testing.T, input string) []PackedBorrow {
	t.Helper()
	tc := setupTypeChecker(input)
	tc.CheckProgram(parseProgram(input))
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("unexpected type errors: %v", errors)
	}
	return tc.PackedBorrows()
}

// spellPackedBorrow renders one record as `form array: Record.field [n] ...`.
func spellPackedBorrow(borrow PackedBorrow) string {
	var path []string
	for _, step := range borrow.Path {
		if step.Elements != 0 {
			path = append(path, fmt.Sprintf("[%d]", step.Elements))
			continue
		}
		path = append(path, step.Record+"."+step.Field)
	}
	return fmt.Sprintf("%s %s: %s", borrow.Form, borrow.Array, strings.Join(path, " "))
}

// A borrow whose place goes through a packed record is recorded with the
// path from the outermost such record down to the borrowed array, whatever
// lies above it: a binding, an element of an owned array, or an element of
// a span, where the walk ends because a span's base is aligned for its
// elements.
func TestPackedBorrowsRecordThePathBelowThePackedRecord(t *testing.T) {
	const helpers = `
take: (v: []u64): u32 = len(v)
put: (s: [*]u64): u32 = len(s)
`
	for _, c := range []struct {
		name, src string
		want      []string
	}{
		{"field of a binding", `
P: type = struct(packed) { tag: u8, words: [4]u64 }
main: (): i32 {
  p: P
  i32_bits_u32(put(span(&p.words)) + take(view(&p.words)) + take(p.words[0:2]))
}`, []string{"span [4]u64: P.words", "view [4]u64: P.words", "slice [4]u64: P.words"}},
		{"element of an owned array", `
P: type = struct(packed) { tag: u8, words: [4]u64 }
main: (): i32 {
  ps: [3]P
  k: u32 = 1
  i32_bits_u32(take(view(&ps[k].words)))
}`, []string{"view [4]u64: P.words"}},
		{"element of a span", `
P: type = struct(packed) { tag: u8, words: [4]u64 }
each: (ps: [*]P, k: u32): u32 = put(span(&ps[k].words))
main: (): i32 = 0`, []string{"span [4]u64: P.words"}},
		{"packed record under a natural one", `
P: type = struct(packed) { tag: u8, words: [4]u64 }
N: type = struct { n: u32, p: P }
each: (ns: []N, k: u32): u32 = take(view(&ns[k].p.words))
main: (): i32 = 0`, []string{"view [4]u64: P.words"}},
		{"natural record under a packed one", `
Leaf: type = struct { n: u32, words: [4]u64 }
P: type = struct(packed) { tag: u8, leaf: Leaf }
each: (ps: []P, k: u32): u32 = take(view(&ps[k].leaf.words))
main: (): i32 = 0`, []string{"view [4]u64: P.leaf Leaf.words"}},
		{"packed record under a packed one starts at the outer", `
Inner: type = struct(packed, align: 8) { words: [4]u64 }
Outer: type = struct(packed) { tag: u8, inner: Inner }
each: (os: []Outer, k: u32): u32 = take(view(&os[k].inner.words))
main: (): i32 = 0`, []string{"view [4]u64: Outer.inner Inner.words"}},
		{"instance of a packed template", `
Slot[T]: type = struct(packed) { tag: u8, items: [4]T }
main: (): i32 {
  s: Slot[u64]
  i32_bits_u32(take(view(&s.items)))
}`, []string{"view [4]u64: Slot_u64.items"}},
	} {
		t.Run(c.name, func(t *testing.T) {
			var got []string
			for _, borrow := range checkedPackedBorrows(t, helpers+c.src) {
				got = append(got, spellPackedBorrow(borrow))
			}
			if strings.Join(got, "\n") != strings.Join(c.want, "\n") {
				t.Fatalf("recorded:\n%s\nwant:\n%s", strings.Join(got, "\n"), strings.Join(c.want, "\n"))
			}
		})
	}
}

// Nothing is recorded where no packed record lies on the place: a natural
// record places every field at its own alignment, so the borrow needs no
// decision and no layout.
func TestPackedBorrowsIgnoreNaturalRecords(t *testing.T) {
	const src = `
take: (v: []u64): u32 = len(v)
N: type = struct { tag: u8, words: [4]u64 }
A: type = struct(align: 64) { words: [4]u64 }
each: (ns: []N, k: u32): u32 = take(view(&ns[k].words))
main: (): i32 {
  n: N
  a: A
  local: [4]u64
  i32_bits_u32(take(view(&n.words)) + take(n.words[1:3]) + take(view(&a.words)) + take(view(&local)) + take(local[0:2]))
}`
	if recorded := checkedPackedBorrows(t, src); len(recorded) != 0 {
		t.Fatalf("recorded %d borrows, want none: %v", len(recorded), recorded)
	}
}
