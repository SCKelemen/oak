package prove

import (
	"strings"
	"testing"
)

func TestFiniteRefinementEvidence(t *testing.T) {
	const source = `
Empty: type = u8 where value < u8(0)
Pair: type = struct { flag: Bool, impossible: Empty }
WideFirst: type = struct { word: u32, impossible: Empty }
WideLast: type = struct { impossible: Empty, word: u32 }
Choice: type = Ordinary | Impossible: Pair
Partial: type = u8 where u8(1) / value == u8(1)
Positive: type = u16 where value > u16(0)
empty: theorem (x: Empty) = false
empty_product: theorem (x: Pair) = false
empty_before_wide: theorem (e: Empty, x: u32) = false
empty_after_wide: theorem (x: u32, e: Empty) = false
empty_after_cap: theorem (x: u8, e: Empty) = false
empty_field_after_wide: theorem (x: WideFirst) = false
empty_field_before_wide: theorem (x: WideLast) = false
inhabited_sum: theorem (x: Choice) = x ? | .Ordinary => true | .Impossible(_) => false
partial: theorem (x: Partial) = x == u8(1)
guarded_block: theorem (x: Positive) { assert(x != u16(0)); true }
main: (): i32 = 0
`
	model := check(t, source)
	results, err := Theorems(model, 16)
	if err != nil {
		t.Fatal(err)
	}
	for _, r := range results {
		switch r.Name {
		case "empty", "empty_product", "empty_before_wide", "empty_after_wide", "empty_after_cap", "empty_field_after_wide", "empty_field_before_wide":
			if r.Status != Decided || r.Detail != "all 0 cases" {
				t.Errorf("%s: %+v", r.Name, r)
			}
		case "inhabited_sum":
			if r.Status != Decided || r.Detail != "all 1 cases" {
				t.Errorf("%s: %+v", r.Name, r)
			}
		case "partial":
			if r.Status != Open || !strings.Contains(r.Detail, "Partial at 0") {
				t.Errorf("%s: %+v", r.Name, r)
			}
		case "guarded_block":
			if r.Status != Decided {
				t.Errorf("%s: %+v", r.Name, r)
			}
		}
	}
	if _, reason, err := CNFFor(model, "partial"); err != nil || reason == "" {
		t.Fatalf("partial membership treated as a Boolean CNF hypothesis: %q %v", reason, err)
	}
	for _, name := range []string{"empty", "empty_before_wide", "empty_after_wide", "empty_after_cap", "empty_field_after_wide", "empty_field_before_wide"} {
		if r, ok := GoEnumeration(model, name, 16); !ok || r.Detail != "all 0 cases" {
			t.Fatalf("finite cross-check %s: %+v, %v", name, r, ok)
		}
	}
}
