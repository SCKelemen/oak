package prove

import (
	"strings"
	"testing"
)

// A refinement's members are decided by the interpreter (finiteDomains),
// whose NaN for an operation is one choice of the many the language allows
// (docs/spec/20-types.md section 11.3.3). A predicate that reads which NaN
// an operation yielded has no single set of members: on an implementation
// whose 0/0 is negative, Neg below is every u8 and Pos is empty, and on one
// whose 0/0 is positive the other way round. Enumerating the members the
// interpreter computed decided `theorem (p: Neg) { false }` over an empty
// domain. A predicate that makes a NaN without reading which one, or that
// reads a pattern the program wrote, still has one set of members.
func TestRefinementReadingANaNIsNotEnumerated(t *testing.T) {
	model := check(t, `
Neg: type = u8 where (u64_bits_f64(f64(0.0) / f64(0.0)) >> u64(63)) == u64(1)
Pos: type = u8 where (u64_bits_f64(f64(0.0) / f64(0.0)) >> u64(63)) == u64(0)
Late: type = u8 where value > u8(200) || (u64_bits_f64(f64(0.0) / f64(0.0)) >> u64(63)) == u64(0)
NumberWins: type = u8 where min_num(f64(0.0) / f64(0.0), f64(1.0)) == f64(1.0)
Small: type = u8 where is_nan(f64(0.0) / f64(0.0)) && value < u8(10)
Written: type = u8 where (u64_bits_f64(f64_bits_u64(u64(0xFFF8000000000000))) >> u64(63)) == u64(1) && value < u8(4)

neg_false: theorem (p: Neg) { false }
pos_false: theorem (p: Pos) { false }
late_false: theorem (p: Late) { p > u8(200) }
number_wins_false: theorem (p: NumberWins) { false }
small_bound: theorem (p: Small) { p < u8(10) }
written_bound: theorem (p: Written) { p < u8(4) }
main: (): i32 = 0
`)
	results, err := Theorems(model, 0)
	if err != nil {
		t.Fatal(err)
	}
	reads := map[string]string{
		"neg_false":         "Neg",
		"pos_false":         "Pos",
		"late_false":        "Late",
		"number_wins_false": "NumberWins",
	}
	exact := map[string]bool{"small_bound": true, "written_bound": true}
	if len(results) != len(reads)+len(exact) {
		t.Fatalf("%d results for %d theorems", len(results), len(reads)+len(exact))
	}
	for _, r := range results {
		if refinement, read := reads[r.Name]; read {
			if r.Status == Decided {
				t.Errorf("%s is decided (%s), but %s's members depend on which NaN 0/0 is", r.Name, r.Detail, refinement)
			}
			if r.Status == Open && !strings.Contains(r.Detail, "refinement "+refinement+" at ") {
				t.Errorf("%s is open, and the detail does not name the refinement that reads the NaN: %s", r.Name, r.Detail)
			}
			continue
		}
		if r.Status != Decided {
			t.Errorf("%s is %s, want decided: its refinement reads no operation's NaN: %s", r.Name, r.Status, r.Detail)
		}
	}
}
