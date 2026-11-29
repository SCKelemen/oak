package object

import (
	"fmt"
	"sync/atomic"
)

const ATOMIC_CELL_OBJ ObjectType = "ATOMIC_CELL"

// AtomicCell is evaluator-only storage identity for Atomic[T]: one machine
// cell of the carrier T (docs/spec/65-machine-memory.md sections 1 and 8).
//
// The cell records its carrier's width and signedness and holds only carrier
// values. Every value that enters it — a store, an exchange, the operands of
// a compare-exchange, the sum of a fetch-add — is folded into the carrier
// first (carrierValue), so a loaded or returned value is always the Integer
// form of a T, and a read-modify-write wraps at the carrier width exactly as
// the compiled cell does (`_Atomic(T)` under `atomic_fetch_add_explicit`;
// section 4 of the chapter). The interpreter represents every Oak integer as
// int64, so without the fold a u32 cell holding 16 that is given 2^32 - 8
// would hold 2^32 + 8 where the compiled program holds 8.
//
// There is no secondary heap object per operation: loads/stores/RMW mutate
// this one cell in place.
type AtomicCell struct {
	// bits is the carrier's width: 8, 16, 32 or 64. Zero also means 64, so
	// the zero AtomicCell is a zero-initialized Atomic[u64].
	bits uint
	// signed is whether the carrier is i8/i16/i32/i64.
	signed bool
	// value is always a carrier value in Integer form: it is written only
	// through carrierValue.
	value atomic.Int64
}

// NewAtomicCell returns the zero-initialized cell of an Atomic[T] declaration
// whose carrier T is bits wide and signed or unsigned. A width outside 1..64
// is taken as 64, the widest carrier.
func NewAtomicCell(bits uint, signed bool) *AtomicCell {
	if bits == 0 || bits > 64 {
		bits = 64
	}
	return &AtomicCell{bits: bits, signed: signed}
}

// carrierValue folds v into the cell's carrier: the low bits of its
// two's-complement pattern, sign-extended for a signed carrier. That is the
// form Integer holds a fixed-width value in — the one the interpreter's
// operators produce when they wrap (docs/spec/20-types.md section 11.1) — so
// an unsigned 64-bit value at or above 2^63 stays its bit pattern.
func (a *AtomicCell) carrierValue(v int64) int64 {
	if a.bits == 0 || a.bits >= 64 {
		return v
	}
	shift := 64 - a.bits
	if a.signed {
		return v << shift >> shift
	}
	return int64(uint64(v) << shift >> shift)
}

// Carrier folds v into the cell's carrier, as every write does: a
// compare-exchange succeeds exactly when the observed value equals the
// expected value's carrier.
func (a *AtomicCell) Carrier(v int64) int64 { return a.carrierValue(v) }

// Load returns the cell's value, a carrier value.
func (a *AtomicCell) Load() int64 {
	return a.value.Load()
}

// Store writes value, folded into the carrier.
func (a *AtomicCell) Store(value int64) {
	a.value.Store(a.carrierValue(value))
}

// Exchange writes value, folded into the carrier, and returns the value the
// cell held before.
func (a *AtomicCell) Exchange(value int64) int64 {
	return a.value.Swap(a.carrierValue(value))
}

// FetchAdd adds delta to the cell in the carrier's width — the sum wraps mod
// 2^bits, in two's complement for a signed carrier, and never traps — and
// returns the value the cell held before. It is a compare-and-swap loop
// rather than one Int64.Add so that the cell never holds an unreduced sum.
func (a *AtomicCell) FetchAdd(delta int64) int64 {
	for {
		prior := a.value.Load()
		// Go's int64 addition wraps, and folding the wrapped sum gives the
		// same carrier value as folding delta first.
		if a.value.CompareAndSwap(prior, a.carrierValue(prior+delta)) {
			return prior
		}
	}
}

// FetchUpdate replaces the cell's value by next(prior), folded into the
// carrier, and returns the value the cell held before. It is the one loop
// under the fetch family beyond addition — subtract, and, or, xor
// (docs/spec/89-atomic.md) — so each wraps at the carrier width exactly as
// FetchAdd does.
func (a *AtomicCell) FetchUpdate(next func(prior int64) int64) int64 {
	for {
		prior := a.value.Load()
		if a.value.CompareAndSwap(prior, a.carrierValue(next(prior))) {
			return prior
		}
	}
}

// CompareExchange is Oak's strong compare-exchange (section 3 of the
// chapter): it compares the cell with expected as carrier values; when they
// are equal it writes desired, folded into the carrier. Either way it returns
// the value it observed, which equals the folded expected exactly when the
// exchange happened.
func (a *AtomicCell) CompareExchange(expected, desired int64) int64 {
	expected, desired = a.carrierValue(expected), a.carrierValue(desired)
	for {
		observed := a.value.Load()
		if observed != expected {
			return observed
		}
		// A concurrent writer between the load and the swap is observed on
		// the next turn: a strong compare-exchange never fails spuriously.
		if a.value.CompareAndSwap(expected, desired) {
			return observed
		}
	}
}

func (a *AtomicCell) Type() ObjectType { return ATOMIC_CELL_OBJ }
func (a *AtomicCell) Inspect() string {
	if a == nil {
		return "Atomic[?](nil)"
	}
	bits, sign := a.bits, 'u'
	if bits == 0 {
		bits = 64
	}
	if a.signed {
		sign = 'i'
	}
	return fmt.Sprintf("Atomic[%c%d](%d)", sign, bits, a.value.Load())
}
