package prove

import (
	"strings"
	"testing"
)

// An equality between records, arrays, or sum types is decided at the bit
// level as their structural equality (asm/verify.go aggregateEqual, the
// contract of prove/solver/lower.oak agg_eq): the statements below were
// open before ("the aggregate l in scalar position", "a comparison with
// no parameter operand"), and each false one is refuted at an assignment
// that makes it false. The true laws are spec/oak/aggregate_equality.oak.
func TestAggregateEqualityIsDecidedAtTheBitLevel(t *testing.T) {
	model := check(t, `
B: type = struct { v: u8 }
Sample: type = struct { v: f64, n: u8 }
Slot: type = | Full: u32 | Empty
Ordering: type = Less | Equal | Greater

bsub: (a: B, b: B): B = B { v: a.v - b.v }
sample: (v: f64): Sample = Sample { v: v, n: u8(1) }
slot: (k: u32, full: Bool): Slot = full ? .Full(k) | .Empty
order: (a: u32, b: u32): Ordering = a < b ? .Less | (a == b ? .Equal | .Greater)

subtraction_associates: theorem (a: B, b: B, c: B) {
  l: B = bsub(bsub(a, b), c)
  r: B = bsub(a, bsub(b, c))
  l == r
}
subtraction_commutes: theorem (a: B, b: B) { bsub(a, b) != bsub(b, a) || a == b || a.v - b.v == b.v - a.v }
full_ignores_payload: theorem (j: u32, k: u32) { slot(j, true) == slot(k, true) }
full_is_empty: theorem (j: u32) { slot(j, true) == slot(j, false) }
never_equal: theorem (a: u32, b: u32) { order(a, b) != .Equal }
order_compares: theorem (a: u32, b: u32) {
  c: Ordering = order(a, b)
  (c == .Equal) == (a == b)
}
nan_reflexive: theorem (v: f64) { sample(v) == sample(v) }
nan_irreflexive: theorem (v: f64) { (sample(v) != sample(v)) == is_nan(v) }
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
		"subtraction_associates": {Refuted, "counterexample"},
		"subtraction_commutes":   {Decided, ""},
		"full_ignores_payload":   {Refuted, "counterexample"},
		"full_is_empty":          {Refuted, "counterexample"},
		"never_equal":            {Refuted, "counterexample"},
		"order_compares":         {Decided, ""},
		"nan_reflexive":          {Refuted, "NaN"},
		"nan_irreflexive":        {Decided, ""},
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
