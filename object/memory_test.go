package object

import (
	"fmt"
	"math"
	"sync"
	"testing"
)

// carrierInteger is the Go integer type of the same width and signedness as
// an atomic carrier. Go's own fixed-width arithmetic is the model the cell is
// held to: the conversion int64(T(v)) keeps the low bits of v and extends
// them by T's signedness (a uint64 keeps its bit pattern), which is the
// Integer form of a T, and T's + wraps mod 2^N.
type carrierInteger interface {
	int8 | int16 | int32 | int64 | uint8 | uint16 | uint32 | uint64
}

// carrierProbes are operands at and across every wrap point of an N-bit
// carrier, for both signs, together with values no carrier of that width
// holds: the cell must fold those too.
func carrierProbes(bits uint) []int64 {
	probes := []int64{0, 1, 2, 7, 8, 16, -1, -2, -8, math.MaxInt64, math.MinInt64, math.MaxInt64 - 1, math.MinInt64 + 1}
	half := int64(1) << (bits - 1) // 2^(N-1): one past the signed maximum
	for _, edge := range []int64{half, -half} {
		for delta := int64(-2); delta <= 2; delta++ {
			probes = append(probes, edge+delta)
		}
	}
	if bits < 64 {
		top := int64(1) << bits // 2^N: one past the unsigned maximum
		for _, edge := range []int64{top, -top, top + half, 3 * top} {
			for delta := int64(-9); delta <= 9; delta++ {
				probes = append(probes, edge+delta)
			}
		}
	}
	return probes
}

// checkCarrier drives one cell of carrier T through every operation with
// every pair of probes and compares each result with Go's arithmetic on T.
func checkCarrier[T carrierInteger](t *testing.T, bits uint, signed bool) {
	t.Helper()
	fold := func(v int64) int64 { return int64(T(v)) }
	probes := carrierProbes(bits)
	if bits == 8 {
		// The narrowest carriers are checked on every pair of their values.
		for v := int64(-128); v <= 255; v++ {
			probes = append(probes, v)
		}
	}
	for _, start := range probes {
		for _, operand := range probes {
			cell := NewAtomicCell(bits, signed)
			if got := cell.Load(); got != 0 {
				t.Fatalf("a new cell holds %d, want 0", got)
			}

			cell.Store(start)
			if got, want := cell.Load(), fold(start); got != want {
				t.Fatalf("store %d: the cell holds %d, want %d", start, got, want)
			}

			if got, want := cell.FetchAdd(operand), fold(start); got != want {
				t.Fatalf("fetch-add %d to %d: returned %d, want the prior value %d", operand, start, got, want)
			}
			sum := int64(T(start) + T(operand))
			if got := cell.Load(); got != sum {
				t.Fatalf("fetch-add %d to %d: the cell holds %d, want %d", operand, start, got, sum)
			}

			if got := cell.Exchange(operand); got != sum {
				t.Fatalf("exchange %d: returned %d, want the prior value %d", operand, got, sum)
			}
			if got, want := cell.Load(), fold(operand); got != want {
				t.Fatalf("exchange %d: the cell holds %d, want %d", operand, got, want)
			}

			// The cell holds fold(operand). A compare-exchange expecting any
			// value that folds to it succeeds, as the comparison is between
			// carrier values; one expecting anything else observes the cell
			// and leaves it alone.
			if fold(start) != fold(operand) {
				if got, want := cell.CompareExchange(start, start), fold(operand); got != want {
					t.Fatalf("compare-exchange expecting %d of a cell holding %d: observed %d, want %d", start, want, got, want)
				}
				if got, want := cell.Load(), fold(operand); got != want {
					t.Fatalf("failed compare-exchange expecting %d: the cell holds %d, want it unchanged at %d", start, got, want)
				}
			}
			if got, want := cell.CompareExchange(operand, start), fold(operand); got != want {
				t.Fatalf("compare-exchange expecting %d of a cell holding %d: observed %d, want %d", operand, want, got, want)
			}
			if got, want := cell.Load(), fold(start); got != want {
				t.Fatalf("compare-exchange %d -> %d: the cell holds %d, want %d", operand, start, got, want)
			}
		}
	}
}

// Every value that enters a cell is folded into its carrier, so a cell never
// holds — and a load, an exchange, a fetch-add and a compare-exchange never
// return — a value outside the carrier, and a fetch-add wraps where the
// carrier wraps (docs/spec/65-machine-memory.md sections 1, 4 and 8).
func TestAtomicCellHoldsCarrierValues(t *testing.T) {
	t.Run("u8", func(t *testing.T) { checkCarrier[uint8](t, 8, false) })
	t.Run("u16", func(t *testing.T) { checkCarrier[uint16](t, 16, false) })
	t.Run("u32", func(t *testing.T) { checkCarrier[uint32](t, 32, false) })
	t.Run("u64", func(t *testing.T) { checkCarrier[uint64](t, 64, false) })
	t.Run("i8", func(t *testing.T) { checkCarrier[int8](t, 8, true) })
	t.Run("i16", func(t *testing.T) { checkCarrier[int16](t, 16, true) })
	t.Run("i32", func(t *testing.T) { checkCarrier[int32](t, 32, true) })
	t.Run("i64", func(t *testing.T) { checkCarrier[int64](t, 64, true) })
}

// The reported case: a u32 cell holding 16, given 2^32 - 8, holds 8 — not
// 2^32 + 8, which is what an int64 holds.
func TestAtomicCellFetchAddWrapsU32(t *testing.T) {
	cell := NewAtomicCell(32, false)
	cell.Store(16)
	if prior := cell.FetchAdd(1<<32 - 8); prior != 16 {
		t.Fatalf("fetch-add returned %d, want the prior value 16", prior)
	}
	if got := cell.Load(); got != 8 {
		t.Fatalf("the cell holds %d, want 8", got)
	}
}

// A cell reports the carrier it was created with. A width that is not a
// carrier's is taken as the widest, and the zero cell is an Atomic[u64], so
// no cell is without a carrier.
func TestAtomicCellInspectNamesCarrier(t *testing.T) {
	for _, c := range []struct {
		bits   uint
		signed bool
		store  int64
		want   string
	}{
		{8, false, 260, "Atomic[u8](4)"},
		{16, false, -1, "Atomic[u16](65535)"},
		{32, false, 1<<32 + 8, "Atomic[u32](8)"},
		{64, false, 9, "Atomic[u64](9)"},
		{8, true, 255, "Atomic[i8](-1)"},
		{16, true, 1 << 15, "Atomic[i16](-32768)"},
		{32, true, 1<<31 - 1, "Atomic[i32](2147483647)"},
		{64, true, math.MinInt64, "Atomic[i64](-9223372036854775808)"},
		{0, false, -1, "Atomic[u64](-1)"},
		{65, true, math.MaxInt64, "Atomic[i64](9223372036854775807)"},
	} {
		cell := NewAtomicCell(c.bits, c.signed)
		cell.Store(c.store)
		if got := cell.Inspect(); got != c.want {
			t.Errorf("NewAtomicCell(%d, %v) after storing %d: %s, want %s", c.bits, c.signed, c.store, got, c.want)
		}
	}
	var zero AtomicCell
	zero.Store(-1)
	if got := zero.FetchAdd(1); got != -1 || zero.Load() != 0 || zero.Inspect() != "Atomic[u64](0)" {
		t.Errorf("the zero cell: fetch-add returned %d and left %s, want -1 and Atomic[u64](0)", got, zero.Inspect())
	}
	if got := (*AtomicCell)(nil).Inspect(); got != "Atomic[?](nil)" {
		t.Errorf("a nil cell inspects as %s", got)
	}
}

// The fold must not cost the operations their atomicity: a fetch-add and a
// compare-exchange loop from several goroutines lose no update, and the sum
// still wraps at the carrier width.
func TestAtomicCellOperationsStayAtomic(t *testing.T) {
	const workers, rounds = 8, 5000
	for _, c := range []struct {
		bits   uint
		signed bool
	}{{8, false}, {8, true}, {16, false}, {32, true}, {64, false}} {
		t.Run(fmt.Sprintf("%d-bit signed=%v", c.bits, c.signed), func(t *testing.T) {
			added, exchanged := NewAtomicCell(c.bits, c.signed), NewAtomicCell(c.bits, c.signed)
			var wg sync.WaitGroup
			for w := 0; w < workers; w++ {
				wg.Add(1)
				go func() {
					defer wg.Done()
					for i := 0; i < rounds; i++ {
						added.FetchAdd(3)
						for {
							seen := exchanged.Load()
							if exchanged.CompareExchange(seen, seen+3) == seen {
								break
							}
						}
					}
				}()
			}
			wg.Wait()
			want := NewAtomicCell(c.bits, c.signed)
			want.Store(3 * workers * rounds)
			if added.Load() != want.Load() {
				t.Errorf("fetch-add: the cell holds %d, want %d", added.Load(), want.Load())
			}
			if exchanged.Load() != want.Load() {
				t.Errorf("compare-exchange loop: the cell holds %d, want %d", exchanged.Load(), want.Load())
			}
		})
	}
}
