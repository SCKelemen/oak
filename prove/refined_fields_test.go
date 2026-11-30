package prove

import (
	"strings"
	"testing"
)

// A theorem over a record or sum-type parameter with a field of a
// refinement type is about the values its type admits (docs/spec/20-types.md
// section 12), as one over a refined parameter is: the bit level resolves
// the field to its base and takes its predicate as a hypothesis on the
// parameter's leaves (asm/verify.go refinementHypothesis). A payload's
// predicate holds only under its variant's tag, so an empty refinement on
// one variant's payload does not make a theorem vacuous for the others.
// Before, such a parameter was refused (reverify item 5: ring_ref).
func TestRefinedFieldsAreHypotheses(t *testing.T) {
	model := check(t, `
Head: type = u32 where value < u32(8)
Never: type = u8 where value < u8(0)
Cursor: type = struct { at: Head, n: u32 }
Slot: type = | Full: Head | Empty
Mixed: type = | Bad: Never | Fine: u32
Wrapper: type = struct { inner: Cursor, extra: u8 }

cursor_in_range: theorem (c: Cursor) { c.at < u32(8) }
nested_in_range: theorem (w: Wrapper) { w.inner.at <= u32(7) }
payload_in_range: theorem (s: Slot) { s ? | .Full(h) => h < u32(8) | .Empty => true }
cursor_small: theorem (c: Cursor) { c.at < u32(4) }
payload_small: theorem (s: Slot) { s ? | .Full(h) => h < u32(4) | .Empty => true }
mixed_fine: theorem (m: Mixed, x: u32) { m ? | .Fine(v) => v == x | .Bad(n) => true }
main: (): i32 = 0
`)
	results, err := Theorems(model, 0)
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]struct {
		status Status
		detail string
	}{
		"cursor_in_range":  {Decided, ""},
		"nested_in_range":  {Decided, ""},
		"payload_in_range": {Decided, ""},
		"cursor_small":     {Refuted, "c.at=7"},
		"payload_small":    {Refuted, "s.Full=7"},
		// Not vacuous: Mixed.Bad's payload type is empty, Mixed.Fine is not.
		"mixed_fine": {Refuted, "counterexample"},
	}
	if len(results) != len(want) {
		t.Fatalf("%d results for %d theorems", len(results), len(want))
	}
	for _, r := range results {
		w := want[r.Name]
		if r.Status != w.status || !strings.Contains(r.Detail, w.detail) {
			t.Errorf("%s is %s (%s), want %s with %q", r.Name, r.Status, r.Detail, w.status, w.detail)
		}
	}
}
