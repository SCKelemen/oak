package prove

import (
	"strings"
	"testing"
)

func TestFiniteRefinementEvidence(t *testing.T) {
	const source = `
Empty: type = u8 where value < u8(0)
Pair: type = struct { flag: Bool, impossible: Empty }
Choice: type = Ordinary | Impossible: Pair
Partial: type = u8 where u8(1) / value == u8(1)
Positive: type = u16 where value > u16(0)
empty: theorem (x: Empty) = false
empty_product: theorem (x: Pair) = false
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
		case "empty", "empty_product":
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
	if r, ok := GoEnumeration(model, "empty", 16); !ok || r.Detail != "all 0 cases" {
		t.Fatalf("finite cross-check: %+v, %v", r, ok)
	}
}
