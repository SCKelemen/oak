package prove

import (
	"strings"
	"testing"
)

// A quantifier body that may trap (docs/spec/10-syntax.md section 3e,
// docs/spec/125-verification.md section 2): the enumeration stops at the
// deciding assignment, so a trap past it never runs and one before it is
// the quantifier's trap. The bit level summarizes the quantifier by its
// term, the body over every assignment, only once it proves that no
// assignment traps under the body's own guards; otherwise the theorem is
// open there. The parameters are arrays of u32, past the exhaustive
// rung's domain, so these rows are the bit level's.
func TestQuantifierBodyTraps(t *testing.T) {
	src := `
sorted4: (a: [4]u32): Bool = forall (i: u8, j: u8) { !(i < j && j < u8(4)) || a[u32(i)] <= a[u32(j)] }

first_is_min: theorem (a: [4]u32) { !sorted4(a) || forall (k: u8) { k >= u8(4) || a[0] <= a[u32(k)] } }

guarded: theorem (a: [4]u32) { forall (i: u8) { i >= u8(4) || (a[u32(i)] | u32(1)) >= a[u32(i)] } }

guarded_exists: theorem (a: [4]u32) { exists (i: u8) { i < u8(4) && a[u32(i)] == a[u32(0)] } }

nested: theorem (a: [4]u32) { forall (i: u8) { i >= u8(4) || forall (j: u8) { j >= u8(4) || (a[u32(i)] | a[u32(j)]) >= a[u32(j)] } } }

inner_guard: theorem (a: [4]u32) { forall (i: u8) { !exists (j: u8) { j == i && j < u8(4) } || a[u32(i)] == a[u32(i)] } }

guarded_false: theorem (a: [4]u32) { forall (i: u8) { i >= u8(4) || a[u32(i)] < u32(7) } }

unguarded: theorem (a: [4]u32) { forall (i: u8) { a[u32(i)] == a[u32(i)] } }

past_deciding: theorem (a: [4]u32) { exists (i: u8) { i == u8(0) || a[u32(i)] == u32(0) } }

main: (): i32 = 0
`
	results, err := Theorems(check(t, src), 0)
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]Status{
		"first_is_min": Decided, "guarded": Decided, "guarded_exists": Decided, "nested": Decided, "inner_guard": Decided,
		"guarded_false": Refuted,
		// A trap is possible at some binder value. In unguarded the
		// enumeration reaches it, in past_deciding the first value
		// decides before any read: telling the two apart is the ordered
		// enumeration's, so both stay open at the bit level.
		"unguarded": Open, "past_deciding": Open,
	}
	if len(results) != len(want) {
		t.Fatalf("got %d results, want %d: %+v", len(results), len(want), results)
	}
	for _, r := range results {
		if r.Status != want[r.Name] {
			t.Errorf("%s: status %s (%s), want %s", r.Name, r.Status, r.Detail, want[r.Name])
			continue
		}
		switch r.Status {
		case Decided:
			if !strings.Contains(r.Detail, "bit level") {
				t.Errorf("%s: detail %q, want the bit level's", r.Name, r.Detail)
			}
		case Refuted:
			if !strings.HasPrefix(r.Detail, "counterexample ") || strings.Contains(r.Detail, "@q") || strings.Contains(r.Detail, "traps") {
				t.Errorf("%s: detail %q, want a counterexample over the parameters", r.Name, r.Detail)
			}
		case Open:
			if !strings.Contains(r.Detail, "a quantifier body may trap before or after its deciding assignment") {
				t.Errorf("%s: detail %q, want the possible trap named", r.Name, r.Detail)
			}
		}
	}
}
