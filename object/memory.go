package object

import (
	"fmt"
	"sync/atomic"
)

const ATOMIC_CELL_OBJ ObjectType = "ATOMIC_CELL"

// AtomicCell is evaluator-only storage identity for Atomic[T]. The interpreter
// currently represents every Oak integer as int64, so the reference evaluator
// stores that carrier while the native backend preserves the exact fixed width.
// There is no secondary heap object per operation: loads/stores/RMW mutate this
// one cell in place.
//
// Bits and Signed are the carrier's width and signedness. A read-modify-write
// computes in int64 and then wraps to the carrier (Wrap), as the fixed-width
// cell of every backend does: an `Atomic[u8]` holding 255 holds 0 after a
// fetch-add of 1. Bits of zero means the carrier is unknown and nothing wraps.
type AtomicCell struct {
	Value  atomic.Int64
	Bits   uint8
	Signed bool
}

// Wrap reduces an int64 result to the cell's carrier: the low Bits bits,
// zero-extended for an unsigned carrier and sign-extended for a signed one.
// The 64-bit carriers are the int64 bit pattern itself.
func (a *AtomicCell) Wrap(value int64) int64 {
	if a == nil || a.Bits == 0 || a.Bits >= 64 {
		return value
	}
	shift := 64 - uint(a.Bits)
	if a.Signed {
		return value << shift >> shift
	}
	return int64(uint64(value) << shift >> shift)
}

func (a *AtomicCell) Type() ObjectType { return ATOMIC_CELL_OBJ }
func (a *AtomicCell) Inspect() string {
	if a == nil {
		return "Atomic[?](nil)"
	}
	return fmt.Sprintf("Atomic(%d)", a.Value.Load())
}
