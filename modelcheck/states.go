package modelcheck

import (
	"encoding/binary"
	"hash/maphash"
	"slices"

	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/token"
)

// The exploration revisits states. A preemption-bounded search runs the
// same partial order of a program's operations many times over, in every
// order of its independent operations that the bounds allow (Coons,
// Musuvathi and McKinley, "Bounded partial-order reduction", OOPSLA 2013,
// https://doi.org/10.1145/2509136.2509556), and two orders of independent
// operations reach the same state, from which the same executions follow.
// Sleep sets, the usual reduction, prune an order only because a
// reordering of it was explored, and the reordering may need more
// preemptions than the bound allows: combined with the bound they lose
// executions within it. So the explorer prunes by state instead. At each
// scheduling point an execution has not replayed, it fingerprints the
// explorer's state, and it stops where an earlier execution reached the
// same state, with the same thread last running, having used no more of
// either bound: every execution that can follow within the bounds left
// follows from that earlier visit, which the search explores whole, in
// the round it was reached and, for the executions with more stale reads,
// in the rounds its deferred subtrees run.
//
// The fingerprint covers what the rest of an execution depends on. A
// thread's body is deterministic (the replay depends on it): what it does
// next is a function of what its operations have returned, so a thread is
// its history, every operation with its position, and for an atomic
// operation the value it returned or wrote, the store it read (reads-from)
// and the store it follows in modification order, each store named by its
// writer's thread and sequence number. The histories fix every cell's
// modification order and every load's store; with the order in which the
// seq_cst operations ran, which the global seq_cst view follows, they fix
// every view. Plain memory is fixed by them for an execution without a
// data race, and an execution that reached a state through a race reported
// it the first time that state was reached, ending the search. Beside the
// histories, the fingerprint takes what depends on timing: each thread's
// spinning state and the marks it decides by, the thread that ran last
// (what a switch costs), and the livelock count.

// stateCache is the states the exploration has reached at a scheduling
// point and, for each, the least bounds used up on the way.
type stateCache struct {
	seeds  [2]maphash.Seed
	states map[[2]uint64]frontier
}

// maxCachedStates bounds the cache's memory: past it a state not seen yet
// is explored but not recorded, which prunes less and never more.
const maxCachedStates = 1 << 21

// frontier holds the visits to one state that no other visit to it
// covers.
type frontier struct {
	n      uint8
	visits [6]visit
}

// visit is how an execution reached a state: the preemptions and stale
// reads it had used up, and free, the thread it may continue without a
// preemption (the one that ran last, while it can run on), or -1 when
// every thread is free (the one that ran last cannot run on).
//
// Which thread is free changes the cost of the next decision only, and by
// one preemption at most: after it, the thread that ran last is the one
// chosen, whichever visit it was. So a visit covers another, everything
// that can follow the other within the bounds following it too, when it
// used up no more stale reads, and no more preemptions where it frees the
// same thread or every thread, or at least one fewer where it frees
// another.
type visit struct{ preemptions, stale, free int32 }

// covers reports whether everything that can follow w within the bounds
// can follow v.
func (v visit) covers(w visit) bool {
	extra := int32(0)
	if v.free >= 0 && v.free != w.free {
		extra = 1
	}
	return v.stale <= w.stale && v.preemptions+extra <= w.preemptions
}

func newStateCache() *stateCache {
	return &stateCache{
		seeds:  [2]maphash.Seed{maphash.MakeSeed(), maphash.MakeSeed()},
		states: map[[2]uint64]frontier{},
	}
}

// explored reports whether an earlier visit to state covers this one,
// which has used up preemptions and stale reads and frees thread free
// (visit), and otherwise records this visit.
func (c *stateCache) explored(state [2]uint64, preemptions, stale, free int) bool {
	at := visit{preemptions: int32(preemptions), stale: int32(stale), free: int32(free)}
	f, seen := c.states[state]
	for _, v := range f.visits[:f.n] {
		if v.covers(at) {
			return true
		}
	}
	if !seen && len(c.states) >= maxCachedStates {
		return false
	}
	// Keep the visits the new one does not make redundant: those it covers
	// whatever visit comes next, freeing what they free or every thread.
	kept := f.visits[:0]
	for _, v := range f.visits[:f.n] {
		if !((at.free < 0 || at.free == v.free) && at.preemptions <= v.preemptions && at.stale <= v.stale) {
			kept = append(kept, v)
		}
	}
	if len(kept) < len(f.visits) {
		kept = append(kept, at)
	}
	f.n = uint8(len(kept))
	c.states[state] = f
	return false
}

// history is a thread's history, hashed as it grows: two independent
// 64-bit hashes, so that two different states share a fingerprint with
// probability about 2^-128 per pair.
type history [2]maphash.Hash

func (h *history) init(seeds [2]maphash.Seed) {
	h[0].SetSeed(seeds[0])
	h[1].SetSeed(seeds[1])
}

func (h *history) write(b []byte) {
	h[0].Write(b)
	h[1].Write(b)
}

// noteEvent appends one operation to the history of the thread that made
// it: its kind, name, memory order and position (the source text it was
// written at, and the specialization it ran in); for an atomic operation
// the value, the store it read and the store it follows in modification
// order (storeName, or noName for none).
func (x *execution) noteEvent(t *thread, kind byte, operation string, order semir.MemoryOrder, pos token.Token, value int64, readsFrom, follows [2]int64) {
	if x.cache == nil {
		return
	}
	b := x.scratch[:0]
	b = append(b, kind)
	b = binary.LittleEndian.AppendUint32(b, uint32(len(order)))
	b = append(b, order...)
	b = binary.LittleEndian.AppendUint32(b, uint32(len(operation)))
	b = append(b, operation...)
	b = binary.LittleEndian.AppendUint32(b, uint32(len(pos.SemanticContext)))
	b = append(b, pos.SemanticContext...)
	b = binary.LittleEndian.AppendUint64(b, uint64(pos.ByteStart))
	b = binary.LittleEndian.AppendUint32(b, uint32(pos.Line))
	b = binary.LittleEndian.AppendUint32(b, uint32(pos.Column))
	b = binary.LittleEndian.AppendUint64(b, uint64(value))
	for _, n := range [...]int64{readsFrom[0], readsFrom[1], follows[0], follows[1]} {
		b = binary.LittleEndian.AppendUint64(b, uint64(n))
	}
	t.history.write(b)
	if order == semir.MemoryOrderSeqCst {
		// The seq_cst operations' order, which the global view follows.
		b = binary.LittleEndian.AppendUint64(b[:0], uint64(t.index))
		b = binary.LittleEndian.AppendUint64(b, uint64(t.sequence))
		x.seqCst.write(b)
	}
	x.scratch = b
}

// noName stands for no store: an operation that reads none or follows
// none.
var noName = [2]int64{-1, -1}

// storeName names a cell's store index by its writer's thread and sequence
// number, which do not depend on the order the threads ran in; the initial
// value is (-1, 0).
func (x *execution) storeName(state *cellState, index int) [2]int64 {
	event := state.stores[index].event
	if event < 0 {
		return [2]int64{-1, 0}
	}
	return [2]int64{int64(x.records[event].Thread), int64(x.records[event].Sequence)}
}

// fingerprint is the state of the execution at a scheduling point where
// spinSteps steps have passed with every runnable thread spinning. The
// thread that ran last is not part of it: it is the visit's (visit.free).
func (x *execution) fingerprint(spinSteps int) [2]uint64 {
	var h history
	h.init(x.cache.seeds)
	b := x.scratch[:0]
	b = binary.LittleEndian.AppendUint64(b, uint64(spinSteps))
	for _, t := range x.threads {
		flags := byte(0)
		for i, set := range [...]bool{t.started, t.finished, t.spinning} {
			if set {
				flags |= 1 << i
			}
		}
		b = append(b, flags)
		b = binary.LittleEndian.AppendUint64(b, uint64(t.repeats))
		b = binary.LittleEndian.AppendUint64(b, t.history[0].Sum64())
		b = binary.LittleEndian.AppendUint64(b, t.history[1].Sum64())
		// The marks a spin is decided by, in the order they were set.
		marks := make([]readMark, 0, len(t.reads))
		for _, mark := range t.reads {
			marks = append(marks, mark)
		}
		slices.SortFunc(marks, func(a, b readMark) int { return int(a.sequence) - int(b.sequence) })
		b = binary.LittleEndian.AppendUint64(b, uint64(len(marks)))
		for _, mark := range marks {
			b = binary.LittleEndian.AppendUint32(b, mark.sequence)
			b = binary.LittleEndian.AppendUint64(b, uint64(mark.value))
			b = binary.LittleEndian.AppendUint64(b, uint64(mark.writes))
		}
	}
	b = binary.LittleEndian.AppendUint64(b, x.seqCst[0].Sum64())
	b = binary.LittleEndian.AppendUint64(b, x.seqCst[1].Sum64())
	h.write(b)
	x.scratch = b
	return [2]uint64{h[0].Sum64(), h[1].Sum64()}
}
