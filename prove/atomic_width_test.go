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

// A theorem may declare atomic storage of no elements: an array of no
// records that hold cells, of no cells, of no arrays of cells, of no
// instances of a generic record, and records whose arrays are empty. The
// interpreter once indexed the first element of an array of records
// unconditionally, so `recs: [0]Rec` stopped `oak prove` with a Go panic
// (index out of range) instead of a verdict.
func TestZeroLengthAtomicStorageTheorems(t *testing.T) {
	src := `
Rec: type = struct {
  pad: u32
  hits: Atomic[u8]
}

Lanes: type = struct {
  lanes: [0]Atomic[u8]
}

Mixed: type = struct {
  hits: Atomic[u8]
  lanes: [0]Atomic[u8]
  pad: [0]u8
}

Empty: type = struct {
  pad: [0]u8
}

Box[T]: type = struct {
  item: T
  hits: Atomic[u8]
}

empty_ok: theorem () {
  recs: [0]Rec
  true
}

no_records: theorem () {
  recs: [0]Rec
  len(span(&recs)) == u32(0)
}

no_cells: theorem () {
  cells: [0]Atomic[u8]
  len(span(&cells)) == u32(0)
}

no_cells_in_a_record: theorem () {
  one: Lanes
  none: [0]Lanes
  two: [2]Lanes
  len(span(&none)) == u32(0) && len(span(&two)) == u32(2)
}

cell_beside_empty_arrays: theorem (v: u8) {
  mixed: Mixed
  none: [0]Mixed
  atomic_store_relaxed(mixed.hits, v)
  atomic_load_relaxed(mixed.hits) == v && len(span(&none)) == u32(0)
}

no_generic_records: theorem () {
  boxes: [0]Box[u32]
  len(span(&boxes)) == u32(0)
}

empty_record: theorem () {
  one: Empty
  none: [0]Empty
  two: [2]Empty
  len(span(&none)) == u32(0) && len(span(&two)) == u32(2)
}

zero_outer_dimension: theorem () {
  grid: [0][2]Atomic[u8]
  both: [0][0]Atomic[u8]
  len(span(&grid)) == u32(0) && len(span(&both)) == u32(0)
}

zero_inner_dimension: theorem () {
  grid: [2][0]Atomic[u8]
  plain: [2][0]u8
  len(span(&grid)) == u32(2) && len(span(&plain)) == u32(2)
}

main: (): i32 = 0
`
	results, err := Theorems(check(t, src), 0)
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]string{
		"empty_ok":                 "all 1 cases",
		"no_records":               "all 1 cases",
		"no_cells":                 "all 1 cases",
		"no_cells_in_a_record":     "all 1 cases",
		"cell_beside_empty_arrays": "all 256 cases",
		"no_generic_records":       "all 1 cases",
		"empty_record":             "all 1 cases",
		"zero_outer_dimension":     "all 1 cases",
		"zero_inner_dimension":     "all 1 cases",
	}
	if len(results) != len(want) {
		t.Fatalf("got %d results, want %d: %+v", len(results), len(want), results)
	}
	for _, r := range results {
		detail, known := want[r.Name]
		if !known {
			t.Errorf("unexpected theorem %s", r.Name)
			continue
		}
		if r.Status != Decided || r.Detail != detail {
			t.Errorf("%s: %s (%s), want decided (%s)", r.Name, r.Status, r.Detail, detail)
		}
	}
}
