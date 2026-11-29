package main

import (
	"encoding/binary"
	"math/bits"
	"slices"
	"sort"
)

// Go twin of the causal delta anti-entropy workload (bridge_crdt.c,
// crdt/sync_ship_*): the layer of stdlib/crdt_sync.oak written the
// straightforward way over the slice-based dot store of crdt.go. The log is
// a slice of (sequence number, key, dot) slots, one record per change; a
// message is the records from the acknowledged counter on, as many as fit;
// the receiver validates the bytes, applies each record in place with a
// binary search and logs it again for its own neighbors. The bytes are the
// ones of docs/spec/106-crdt.md section 15.2, so the checksum, which covers
// the byte count, agrees with Oak's only if every message does.

const crdtSyncLive = uint64(1) << 63

type crdtSyncSlot struct{ seq, key, dot uint64 }

type crdtSyncLog struct {
	next  uint64
	slots []crdtSyncSlot
}

// record numbers one change: the new entry, if any, then the removed ones.
func (l *crdtSyncLog) record(hasLive bool, live crdtDotted, dead []crdtDotted) {
	if !hasLive && len(dead) == 0 {
		return
	}
	if hasLive {
		l.slots = append(l.slots, crdtSyncSlot{l.next | crdtSyncLive, live.key, live.dot})
	}
	for _, e := range dead {
		l.slots = append(l.slots, crdtSyncSlot{l.next, e.key, e.dot})
	}
	l.next++
}

func crdtUvarintLen(v uint64) int { return (bits.Len64(v|1) + 6) / 7 }

func crdtSyncRecordEnd(slots []crdtSyncSlot, from int) int {
	end := from + 1
	for end < len(slots) && slots[end].seq&^crdtSyncLive == slots[from].seq&^crdtSyncLive {
		end++
	}
	return end
}

func crdtSyncRecordHead(record []crdtSyncSlot) uint64 {
	if record[0].seq&crdtSyncLive != 0 {
		return uint64(len(record)-1)*2 + 1
	}
	return uint64(len(record)) * 2
}

// crdtSyncSend writes the deltas message for a neighbor at `acked` and
// returns its length, or 0 when not even one record fits.
func crdtSyncSend(dst []byte, l *crdtSyncLog, acked uint64) int {
	from := sort.Search(len(l.slots), func(i int) bool { return l.slots[i].seq&^crdtSyncLive >= acked })
	used := 2 + crdtUvarintLen(acked) + crdtUvarintLen(l.next)
	end, records := from, uint64(0)
	for end < len(l.slots) {
		stop := crdtSyncRecordEnd(l.slots, end)
		size := crdtUvarintLen(crdtSyncRecordHead(l.slots[end:stop]))
		for _, s := range l.slots[end:stop] {
			size += crdtUvarintLen(s.key) + crdtUvarintLen(s.dot>>48) + crdtUvarintLen(s.dot&crdtSeqMask)
		}
		if used+size > len(dst) {
			break
		}
		used += size
		end = stop
		records++
	}
	if records == 0 {
		return 0
	}
	b := append(dst[:0], 1, 10)
	b = binary.AppendUvarint(b, acked)
	b = binary.AppendUvarint(b, acked+records)
	for i := from; i < end; {
		stop := crdtSyncRecordEnd(l.slots, i)
		b = binary.AppendUvarint(b, crdtSyncRecordHead(l.slots[i:stop]))
		for _, s := range l.slots[i:stop] {
			b = binary.AppendUvarint(b, s.key)
			b = binary.AppendUvarint(b, s.dot>>48)
			b = binary.AppendUvarint(b, s.dot&crdtSeqMask)
		}
		i = stop
	}
	return len(b)
}

// crdtSyncReader reads canonical LEB128 integers; a truncated or
// non-minimal one sets bad.
type crdtSyncReader struct {
	src []byte
	at  int
	bad bool
}

func (r *crdtSyncReader) uv() uint64 {
	if r.bad || r.at >= len(r.src) {
		r.bad = true
		return 0
	}
	if b := r.src[r.at]; b < 128 {
		r.at++
		return uint64(b)
	}
	v, n := binary.Uvarint(r.src[r.at:])
	if n <= 0 || r.src[r.at+n-1] == 0 {
		r.bad = true
		return 0
	}
	r.at += n
	return v
}

func (r *crdtSyncReader) entry() crdtDotted {
	key, actor, seq := r.uv(), r.uv(), r.uv()
	if actor >= crdtActors || seq == 0 || seq > crdtSeqMask {
		r.bad = true
	}
	return crdtDotted{key, crdtDot(actor, seq)}
}

// crdtSyncReceive is sync_receive for a deltas message: validate the whole
// message, refuse one that starts after `seen`, then apply and log the
// records from `seen` on. It returns the store, the new `seen`, whether the
// message was refused, and false on a malformed message or a record that
// does not fit.
func crdtSyncReceive(store []crdtDotted, vv []uint64, peer *crdtSyncLog, seen uint64, src []byte, dead []crdtDotted) ([]crdtDotted, uint64, bool, bool) {
	if len(src) < 2 || src[0] != 1 || src[1] != 10 {
		return store, seen, false, false
	}
	r := crdtSyncReader{src: src, at: 2}
	lo, hi := r.uv(), r.uv()
	if r.bad || lo >= hi {
		return store, seen, false, false
	}
	body := r.at
	for n := lo; n < hi && !r.bad; n++ {
		head := r.uv()
		if head == 0 {
			r.bad = true
		}
		if head&1 != 0 {
			r.entry()
		}
		var below crdtDotted
		for j := uint64(0); j < head>>1 && !r.bad; j++ {
			e := r.entry()
			if j != 0 && !crdtLess(below, e) {
				r.bad = true
			}
			below = e
		}
	}
	if r.bad || r.at != len(src) {
		return store, seen, false, false
	}
	if lo > seen {
		return store, seen, true, true
	}
	r.at = body
	for n := lo; n < hi; n++ {
		head := r.uv()
		hasLive := head&1 != 0
		var live crdtDotted
		if hasLive {
			live = r.entry()
		}
		dead = dead[:0]
		for j := uint64(0); j < head>>1; j++ {
			dead = append(dead, r.entry())
		}
		if n < seen {
			continue
		}
		// The record's dots are in the vector, or its new entry extends it.
		fresh := false
		if hasLive {
			actor, seq := live.dot>>48, live.dot&crdtSeqMask
			if seq > vv[actor]+1 {
				return store, seen, false, false
			}
			fresh = seq > vv[actor]
		}
		changed := false
		for _, e := range dead {
			if e.dot&crdtSeqMask > vv[e.dot>>48] {
				return store, seen, false, false
			}
			if at, found := slices.BinarySearchFunc(store, e, crdtCompare); found {
				store = slices.Delete(store, at, at+1)
				changed = true
			}
		}
		if fresh {
			at, _ := slices.BinarySearchFunc(store, live, crdtCompare)
			store = slices.Insert(store, at, live)
			vv[live.dot>>48] = live.dot & crdtSeqMask
			changed = true
		}
		if changed {
			peer.record(hasLive, live, dead)
		}
		seen++
	}
	return store, seen, false, true
}

func crdtSyncAckEncode(dst []byte, seen uint64, refused bool) int {
	b := binary.AppendUvarint(append(dst[:0], 1, 12), seen)
	if refused {
		b = append(b, 1)
	} else {
		b = append(b, 0)
	}
	return len(b)
}

func crdtSyncAck(next, acked uint64, src []byte) (uint64, bool) {
	if len(src) < 2 || src[0] != 1 || src[1] != 12 {
		return acked, false
	}
	r := crdtSyncReader{src: src, at: 2}
	n := r.uv()
	if r.bad || r.at+1 != len(src) || src[r.at] > 1 || n > next {
		return acked, false
	}
	if src[r.at] == 1 {
		return n, true
	}
	return max(acked, n), true
}

// crdtShipSetup records the delta workload's mutations in a log, as
// bench_sync_record does.
func crdtShipSetup(s *crdtSet, capacity int) {
	a := append(make([]crdtDotted, 0, capacity), s.base...)
	vv := slices.Clone(s.baseVV)
	slots := s.deltaM*(crdtActors+1) + 1
	s.shipLog = crdtSyncLog{slots: make([]crdtSyncSlot, 0, slots)}
	var gone []crdtDotted
	for _, op := range s.deltaOps {
		gone = gone[:0]
		if op&1 != 0 {
			var live crdtDotted
			a, live = crdtAdd(a, vv, 0, op>>1, &gone)
			s.shipLog.record(true, live, gone)
		} else {
			a = crdtRemove(a, op>>1, &gone)
			s.shipLog.record(false, crdtDotted{}, gone)
		}
	}
	s.shipB = make([]crdtDotted, 0, capacity)
	s.shipPeer = make([]crdtSyncSlot, 0, slots)
	s.shipDead = make([]crdtDotted, 0, crdtActors)
	crdtShipRun(s)
}

// crdtShipRun ships the whole log to a replica that holds the base, in
// messages of at most 1400 bytes, as bench_sync_ship does.
func crdtShipRun(s *crdtSet) uint64 {
	b := append(s.shipB[:0], s.base...)
	vv := slices.Clone(s.baseVV)
	peer := crdtSyncLog{slots: s.shipPeer[:0]}
	var packet [1400]byte
	var reply [16]byte
	acked, seen, sent, messages := uint64(0), uint64(0), uint64(0), uint64(0)
	for acked < s.shipLog.next {
		n := crdtSyncSend(packet[:], &s.shipLog, acked)
		if n == 0 {
			return 0
		}
		sent += uint64(n)
		messages++
		var refused, ok bool
		b, seen, refused, ok = crdtSyncReceive(b, vv, &peer, seen, packet[:n], s.shipDead)
		if !ok {
			return 0
		}
		m := crdtSyncAckEncode(reply[:], seen, refused)
		if acked, ok = crdtSyncAck(s.shipLog.next, acked, reply[:m]); !ok {
			return 0
		}
	}
	s.shipBytes = sent
	return crdtFnvWords(crdtSetChecksum(b, vv), []uint64{sent, messages, peer.next, uint64(len(peer.slots))})
}
