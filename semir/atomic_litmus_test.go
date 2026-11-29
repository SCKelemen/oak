package semir

import "testing"

// The order contract of stdlib/atomic.oak as executions of the language's
// memory model (docs/spec/89-atomic.md section 5). The fetch family —
// fetch_add, fetch_sub, fetch_and, fetch_or, fetch_xor — and exchange are
// one event class, the atomic read-modify-write, so the model has no new
// operation to learn; what the package adds is a claim about which events
// its compositions perform:
//
//   - `fetch_max_*_acq_rel` and `_seq_cst` complete a compare-exchange on
//     every call, so every call is a read-modify-write: it publishes what
//     its thread did before it and acquires what the cell's writers
//     published, whether or not the value changes;
//   - `fetch_max_*_relaxed` returns after one relaxed load when the cell
//     already holds the result: that call is a read, and publishes nothing;
//   - a relaxed fetch (a flag set with fetch_or_relaxed) between a release
//     store and an acquire load stays inside the store's release sequence,
//     so the acquire still synchronizes with the store.
//
// Locations: 1 a payload written before publication, 2 the cell.

// A thread writes a payload and raises the mark; a second thread's
// fetch-max does not raise it. Under `_acq_rel` the second call is still a
// read-modify-write reading the first, so the payload is published to it.
func fetchMaxPublication(order MemoryOrder, secondWrites bool) MemoryExecution {
	second := MemoryEvent{Thread: 1, Sequence: 0, Location: 2, Access: MemoryAccessRead, Atomic: true, Order: order, HasReadsFrom: true, ReadsFrom: 1}
	if secondWrites {
		second.Access, second.HasModification, second.Modification = MemoryAccessReadWrite, true, 1
	}
	x := MemoryExecution{Events: []MemoryEvent{
		{Thread: 0, Sequence: 0, Location: 1, Access: MemoryAccessWrite},
		{Thread: 0, Sequence: 1, Location: 2, Access: MemoryAccessReadWrite, Atomic: true, Order: order, HasModification: true, Modification: 0},
		second,
		{Thread: 1, Sequence: 1, Location: 1, Access: MemoryAccessRead},
	}}
	if releaseLike(order) && acquireLike(order) {
		x.Synchronizes = []MemorySyncEdge{{From: 1, To: 2, Kind: MemorySyncReleaseAcquire}}
	}
	return x
}

func TestAtomicLitmusFetchMaxAlwaysWritingFormsPublish(t *testing.T) {
	for _, order := range []MemoryOrder{MemoryOrderAcqRel, MemoryOrderSeqCst} {
		ringHB(t, "fetch_max "+string(order), fetchMaxPublication(order, true), 0, 3)
	}
}

// The relaxed form's second call is the early return: one relaxed load.
// Nothing orders the payload write before the payload read.
func TestAtomicLitmusFetchMaxRelaxedPublishesNothing(t *testing.T) {
	ringRaces(t, "fetch_max relaxed, no write", fetchMaxPublication(MemoryOrderRelaxed, false), 0, 3)
	// Nor does a relaxed call that does write: relaxed synchronizes nothing.
	ringRaces(t, "fetch_max relaxed, write", fetchMaxPublication(MemoryOrderRelaxed, true), 0, 3)
}

// A release store publishes a payload; another thread sets a flag in the
// same cell with a relaxed fetch (fetch_or_relaxed, or any of the family);
// the reader's acquire load observes the fetch's value. The fetch is a
// member of the store's release sequence, so the load synchronizes with the
// store and the payload read is ordered after the payload write.
func fetchInReleaseSequence(fetchIsRMW bool) MemoryExecution {
	middle := MemoryEvent{Thread: 2, Sequence: 0, Location: 2, Access: MemoryAccessReadWrite, Atomic: true, Order: MemoryOrderRelaxed, HasReadsFrom: true, ReadsFrom: 1, HasModification: true, Modification: 1}
	x := MemoryExecution{Synchronizes: []MemorySyncEdge{{From: 1, To: 3, Kind: MemorySyncReleaseSequenceAcquire}}}
	if !fetchIsRMW {
		// The same value written by an ordinary relaxed store instead: a
		// store ends the release sequence.
		middle.Access, middle.HasReadsFrom, middle.ReadsFrom = MemoryAccessWrite, false, 0
	}
	x.Events = []MemoryEvent{
		{Thread: 0, Sequence: 0, Location: 1, Access: MemoryAccessWrite},
		{Thread: 0, Sequence: 1, Location: 2, Access: MemoryAccessWrite, Atomic: true, Order: MemoryOrderRelease, HasModification: true, Modification: 0},
		middle,
		{Thread: 1, Sequence: 0, Location: 2, Access: MemoryAccessRead, Atomic: true, Order: MemoryOrderAcquire, HasReadsFrom: true, ReadsFrom: 2},
		{Thread: 1, Sequence: 1, Location: 1, Access: MemoryAccessRead},
	}
	return x
}

func TestAtomicLitmusRelaxedFetchStaysInTheReleaseSequence(t *testing.T) {
	ringHB(t, "release store, relaxed fetch, acquire load", fetchInReleaseSequence(true), 0, 4)
}

// The negative that keeps the check honest: replace the fetch by a plain
// store of the same value and the claimed synchronization is rejected — a
// load-then-store is not a substitute for the fetch builtin.
func TestAtomicLitmusStoreBreaksTheReleaseSequence(t *testing.T) {
	if err := fetchInReleaseSequence(false).Validate(); err == nil {
		t.Fatal("a release-sequence edge across an ordinary store was accepted")
	}
}
