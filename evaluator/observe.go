package evaluator

import (
	"bytes"
	"runtime"
	"strconv"
	"sync"
	"sync/atomic"

	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/token"
)

// MemoryObserver receives the shared-memory operations of one thread of an
// Oak program run under a systematic concurrency checker (package
// modelcheck; docs/notes/sanitizers-2026-11.md, "Systematic concurrency
// checker"). The evaluator stays sequential: the checker runs each thread
// body on its own goroutine and lets exactly one of them proceed at a
// time, deciding at every atomic operation which thread runs next.
type MemoryObserver interface {
	// BeforeAtomic is called before an atomic operation on cell (nil for
	// a fence) and may block: it is the checker's scheduling point.
	BeforeAtomic(cell *object.AtomicCell, spec semir.AtomicBuiltinSpec, pos token.Token)
	// AfterAtomic reports the operation's effect: whether it wrote the
	// cell (a compare-exchange writes only when it succeeds) and the
	// value it read or wrote.
	AfterAtomic(cell *object.AtomicCell, spec semir.AtomicBuiltinSpec, wrote bool, value int64, pos token.Token)
	// Element reports a plain read or write of element index of array.
	Element(array *object.Array, index int, write bool, pos token.Token)
	// Field reports a plain read or write of a record's field.
	Field(record *object.Record, field string, write bool, pos token.Token)
}

// observers maps a goroutine to the observer of the thread it runs. Only
// the goroutines a checker registers are observed; every other evaluation,
// in the same process or not, pays one atomic load per hook.
var (
	observers      sync.Map // uint64 goroutine id -> MemoryObserver
	observersCount atomic.Int32
)

// ObserveMemory makes observer receive the memory operations the calling
// goroutine evaluates, until the returned stop is called.
func ObserveMemory(observer MemoryObserver) (stop func()) {
	id := goroutineID()
	observers.Store(id, observer)
	observersCount.Add(1)
	return func() {
		observers.Delete(id)
		observersCount.Add(-1)
	}
}

func memoryObserver() MemoryObserver {
	if observersCount.Load() == 0 {
		return nil
	}
	if observer, ok := observers.Load(goroutineID()); ok {
		return observer.(MemoryObserver)
	}
	return nil
}

// goroutineID reads the running goroutine's number from its stack header
// ("goroutine 7 [running]:"): the runtime offers no other handle, and the
// cost is paid only while a checker observes some goroutine.
func goroutineID() uint64 {
	var buf [64]byte
	n := runtime.Stack(buf[:], false)
	header := bytes.TrimPrefix(buf[:n], []byte("goroutine "))
	if end := bytes.IndexByte(header, ' '); end > 0 {
		if id, err := strconv.ParseUint(string(header[:end]), 10, 64); err == nil {
			return id
		}
	}
	return 0
}
