package prove

import (
	"strings"
	"testing"
)

// A lookup into a constant table at the bit level (docs/spec/125-verification.md
// section 3): a top-level array of fixed-width integers with a literal
// initializer that no statement writes is read by value, in a theorem and
// in a callee, the element at a data-dependent index the elements merged
// under the index with the bounds check as a trap obligation. Before, each
// theorem here was open with `an index into T (not a span parameter)`. A
// table some statement writes is no constant and stays out, and so does
// one past compiler.proofTableElements.
func TestConstantTableLookups(t *testing.T) {
	src := `
T: [8]u32 = [8]u32{ 1, 2, 3, 4, 5, 6, 7, 8 }
S: [4]i8 = [4]i8{ -1, 2, -3, 4 }
M: [2]u32 = [2]u32{ 1, 2 }
Z: [4097]u32

pick: (i: u32, sh: u32): u32 = {
  assert(i < u32(8))
  T[i] << sh
}

reset: (): u32 = {
  M[0] = u32(0)
  M[1]
}

pick_total: theorem (i: u32, sh: u32) {
  i >= u32(8) || sh >= u32(32) || pick(i, sh) == pick(i, sh)
}

pick_total_wrong: theorem (i: u32, sh: u32) {
  i >= u32(8) || pick(i, sh) == pick(i, sh)
}

increasing: theorem (i: u32) {
  i >= u32(7) || T[i] < T[i + u32(1)]
}

successor: theorem (i: u32) {
  i >= u32(8) || T[i] == i + u32(1)
}

above_one: theorem (i: u32) {
  i >= u32(8) || T[i] > u32(1)
}

unguarded: theorem (i: u32) {
  T[i] >= u32(1)
}

signed_elements: theorem (i: u32) {
  i >= u32(4) || (i32(S[i]) < i32(0)) == ((i & u32(1)) == u32(0))
}

written_table: theorem (i: u32) {
  i >= u32(2) || M[i] >= u32(1)
}

past_bound: theorem (i: u32) {
  i >= u32(4097) || Z[i] == u32(0)
}

main: (): i32 = 0
`
	results, err := Theorems(check(t, src), 0)
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]Status{
		"pick_total": Decided, "increasing": Decided, "successor": Decided, "signed_elements": Decided,
		"pick_total_wrong": Refuted, "above_one": Refuted, "unguarded": Refuted,
		"written_table": Open,
		// Past compiler.proofTableElements a table is not read by value.
		"past_bound": Open,
	}
	counterexamples := map[string]string{
		"pick_total_wrong": "sh=32", "above_one": "i=0", "unguarded": "i=8",
	}
	if len(results) != len(want) {
		t.Fatalf("got %d results, want %d: %+v", len(results), len(want), results)
	}
	for _, r := range results {
		if r.Status != want[r.Name] {
			t.Errorf("%s: status %s (%s), want %s", r.Name, r.Status, r.Detail, want[r.Name])
			continue
		}
		if needle, named := counterexamples[r.Name]; named && !strings.Contains(r.Detail, needle) {
			t.Errorf("%s: %q, want the counterexample %s", r.Name, r.Detail, needle)
		}
		if r.Name == "written_table" && !strings.Contains(r.Detail, "an index into M") {
			t.Errorf("written_table: %q, want the refusal to name the index into M", r.Detail)
		}
		if r.Name == "past_bound" && !strings.Contains(r.Detail, "an index into Z") {
			t.Errorf("past_bound: %q, want the refusal to name the index into Z", r.Detail)
		}
	}
}
