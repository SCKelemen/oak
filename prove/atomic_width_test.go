package prove

import (
	"strings"
	"testing"
)

// A theorem about an atomic cell is judged on the cell the compiled program
// has: one machine cell of the carrier, whose read-modify-write wraps at the
// carrier width (docs/spec/65-machine-memory.md sections 1, 4 and 8). The
// interpreter's cell once held an unreduced int64, so the exhaustive rung
// refuted a theorem the program satisfies (one_unit_left: 16 + (2^32 - 8) is
// 8 in a u32 cell, it held 2^32 + 8) and decided one the program violates
// (never_zero: 250 + 6 is 0 in a u8 cell, it held 256).
func TestAtomicCellTheoremsWrapAtCarrierWidth(t *testing.T) {
	src := `
EIGHT: u32 = 8

Lane: type = struct {
  pad: u32
  hits: Atomic[u8]
}

drop: (cells: [*]Atomic[u32]): u32 {
  atomic_fetch_add_relaxed(cells[0], u32(0) - EIGHT)
}

units: (cells: [*]Atomic[u32]): u32 {
  atomic_load_relaxed(cells[0]) >> u32(3)
}

one_unit_left: theorem () {
  cells: [1]Atomic[u32]
  atomic_store_relaxed(cells[0], u32(16))
  prior: u32 = drop(span(&cells))
  units(span(&cells)) == u32(1)
}

fetch_add_is_the_carrier_sum: theorem (start: u8, delta: u8) {
  cell: Atomic[u8]
  atomic_store_relaxed(cell, start)
  prior: u8 = atomic_fetch_add_acq_rel(cell, delta)
  prior == start && atomic_load_acquire(cell) == start + delta
}

signed_fetch_add_is_the_carrier_sum: theorem (start: i8, delta: i8) {
  lanes: [2]Atomic[i8]
  atomic_store_release(lanes[1], start)
  prior: i8 = atomic_fetch_add_seq_cst(lanes[1], delta)
  prior == start && atomic_load_seq_cst(lanes[1]) == start + delta
}

field_cell_wraps: theorem (delta: u8) {
  lanes: [1]Lane
  atomic_store_relaxed(lanes[0].hits, u8(250))
  prior: u8 = atomic_fetch_add_relaxed(lanes[0].hits, delta)
  swapped: u8 = atomic_exchange_relaxed(lanes[0].hits, prior)
  swapped == u8(250) + delta && atomic_compare_exchange_relaxed_relaxed(lanes[0].hits, u8(250), delta) == u8(250)
}

never_zero: theorem (delta: u8) {
  cell: Atomic[u8]
  atomic_store_relaxed(cell, u8(250))
  prior: u8 = atomic_fetch_add_relaxed(cell, delta)
  atomic_load_relaxed(cell) != u8(0)
}

main: (): i32 = 0
`
	results, err := Theorems(check(t, src), 0)
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]struct {
		status Status
		detail string
	}{
		"one_unit_left":                       {Decided, "all 1 cases"},
		"fetch_add_is_the_carrier_sum":        {Decided, "all 65536 cases"},
		"signed_fetch_add_is_the_carrier_sum": {Decided, "all 65536 cases"},
		"field_cell_wraps":                    {Decided, "all 256 cases"},
		"never_zero":                          {Refuted, "delta = 6"},
	}
	if len(results) != len(want) {
		t.Fatalf("got %d results, want %d: %+v", len(results), len(want), results)
	}
	for _, r := range results {
		expected, known := want[r.Name]
		if !known {
			t.Errorf("unexpected theorem %s", r.Name)
			continue
		}
		if r.Status != expected.status || !strings.Contains(r.Detail, expected.detail) {
			t.Errorf("%s: %s (%s), want %s (%s)", r.Name, r.Status, r.Detail, expected.status, expected.detail)
		}
	}
}
