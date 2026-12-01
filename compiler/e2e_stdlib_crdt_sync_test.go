package compiler

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"math/rand"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// The causal delta anti-entropy layer (stdlib/crdt_sync.oak) against a Go
// model written from docs/spec/106-crdt.md section 15. The model keeps a
// state as a set of entries and a version vector, joins by definition, and
// keeps the log as a list of records; it shares no code with the package.
// One Oak driver per trace executes local mutations, sends, deliveries
// (late, twice, out of order, to another replica than the addressee),
// acknowledgements, garbage collection, crashes and forged messages, and
// after every operation folds the result code, the message bytes and the
// replica's whole protocol state (entries, vector, log, counters) into a
// hash that must equal the model's. The driver runs compiled and
// interpreted.
//
// The model also checks what the layer is for, at every step of the traces
// that contain no forged message: the context is a vector, and a store
// holds at most one entry per actor per element or key, so a store sized
// to that bound never reports Full.
//
// The remove-wins traces add section 15.11: stability reports, the matrix
// and rwset_forget_delta. There the model also compares, after every
// operation and at every replica, what the set reads with the history of
// adds and removes (checkReads), which is how a forgetting that changed a
// read would show; TestE2EStdlibCrdtSyncForgetGuards shows that it does.
//
// Every trace runs with echoes (section 15.12): what a replica numbers
// while it receives from a neighbor is not sent back to that neighbor. The
// model keeps the echo per neighbor and writes and reads the echo message;
// the replicas of the traces without forged messages must still be equal at
// quiescence. TestE2EStdlibCrdtSyncRelay counts what that saves on a line
// of replicas, and TestE2EStdlibCrdtSyncEchoGuards shows that the two
// guards of an echo are each needed.

const (
	crdtSyncSeqMax = 1<<63 - 1
	crdtSyncLive   = 1 << 63
)

type crdtSyncConfig struct {
	replicas, capacity, logCap, wire, scratch int
	// kind: 0 add-wins set, 1 map of registers, 2 map of counters, 3
	// remove-wins set with stability reports and forgetting (15.11).
	kind int
	// calm: no crashes, no sends from another counter than the acknowledged
	// one, no short buffers and no message delivered to another replica
	// than its addressee, so that intervals, not full states, carry the
	// traffic.
	calm bool
	// noEcho: no replica keeps an echo, which is the layer as it was before
	// section 15.12; TestE2EStdlibCrdtSyncRelay compares the two.
	noEcho bool
}

type crdtSyncRec struct {
	seq  uint64
	live *crdtEntry
	dead []crdtEntry
}

func (r crdtSyncRec) slots() int {
	if r.live != nil {
		return len(r.dead) + 1
	}
	return len(r.dead)
}

type crdtSyncReplica struct {
	entries     map[crdtEntry]bool
	vv          []uint64
	next, base  uint64
	recs        []crdtSyncRec
	acked, seen []uint64
	// elo, ehi: the echo per neighbor (15.12): this replica's changes
	// elo[j] .. ehi[j] - 1 are what replica j sent it.
	elo, ehi []uint64
	// matrix: row k is the latest vector reported by replica k (15.11).
	matrix []uint64
}

// crdtSyncEvent is one add or remove of a remove-wins set as the history
// knows it: its dot, and the vector of its author just before it (what the
// event observed).
type crdtSyncEvent struct {
	elem uint64
	add  bool
	dot  uint64
	past []uint64
}

type crdtSyncModel struct {
	cfg  crdtSyncConfig
	reps []*crdtSyncReplica
	msgs [][]byte
	acks [][]byte
	// reports are the stability reports written so far; hist is every add
	// and remove of a remove-wins trace.
	reports [][]byte
	hist    []crdtSyncEvent
	inj     []byte
	ops     []crdtOp
	expect  []uint64
	lines   []string
	forged  bool
	// Counters that show a trace exercised what it claims.
	fulls, intervals, refusals, cuts, drops, stale, partial int
	// forgets: calls that removed entries; blocked: calls on an absent
	// element that holds entries, refused because one is not stable.
	// during: the forgets made before the trace went quiet. blockedRows:
	// refused because a member's row does not cover an entry; blockedOwn:
	// refused only because a member reported events this replica lacks.
	forgets, forgotten, blocked, during, blockedRows, blockedOwn int
	// unsound, for TestE2EStdlibCrdtSyncForgetGuards only: the model with
	// one guard of 15.11 removed (1: a member's own word may be ahead of
	// this replica's vector; 2: one row may fail to cover the dot; 3: the
	// forgetting is not logged). The history check must then fail.
	unsound int
	// echoes: echo messages written; echoed: the changes they stand for;
	// echoRefused, echoStale, echoStray: echo messages refused because they
	// start after `seen`, received again, and delivered to another replica
	// than their addressee; echoStates: echo messages written where the log
	// no longer reached back, in place of a full state; upto: intervals
	// that stop at an echo; wireBytes: the bytes of every message written.
	// records: the records of every deltas message written.
	echoes, echoed, echoRefused, echoStale, echoStray, echoStates, upto, wireBytes, records int
	// unsoundEcho, for TestE2EStdlibCrdtSyncEchoGuards only: 1 an echo
	// message is taken by a replica it is not addressed to; 2 a replica
	// extends a neighbor's echo over changes it numbered in between.
	unsoundEcho int
}

// crdtSyncUnsound is what a failed check panics with when a guard has
// been removed on purpose.
type crdtSyncUnsound string

func (m *crdtSyncModel) fail(t *testing.T, format string, args ...any) {
	t.Helper()
	if m.unsound != 0 || m.unsoundEcho != 0 {
		panic(crdtSyncUnsound(fmt.Sprintf(format, args...)))
	}
	t.Fatalf(format, args...)
}

func newCrdtSyncModel(cfg crdtSyncConfig) *crdtSyncModel {
	m := &crdtSyncModel{cfg: cfg}
	for i := 0; i < cfg.replicas; i++ {
		m.reps = append(m.reps, &crdtSyncReplica{
			entries: map[crdtEntry]bool{},
			vv:      make([]uint64, cfg.replicas),
			acked:   make([]uint64, cfg.replicas),
			seen:    make([]uint64, cfg.replicas),
			elo:     make([]uint64, cfg.replicas),
			ehi:     make([]uint64, cfg.replicas),
			matrix:  make([]uint64, cfg.replicas*cfg.replicas),
		})
	}
	return m
}

func crdtEntryLess(a, b crdtEntry) bool { return a.key < b.key || (a.key == b.key && a.dot < b.dot) }

func (p *crdtSyncReplica) sorted() []crdtEntry {
	list := make([]crdtEntry, 0, len(p.entries))
	for e := range p.entries {
		list = append(list, e)
	}
	sort.Slice(list, func(i, j int) bool { return crdtEntryLess(list[i], list[j]) })
	return list
}

func (p *crdtSyncReplica) slots() int {
	n := 0
	for _, r := range p.recs {
		n += r.slots()
	}
	return n
}

func (p *crdtSyncReplica) covers(dot uint64) bool {
	actor := dot >> 48
	return actor < uint64(len(p.vv)) && dot&crdtDotSeqMax <= p.vv[actor]
}

// record is section 15.3: the delta gets the number `next`; a full log
// drops its oldest records, a delta larger than the log empties it.
func (m *crdtSyncModel) record(p *crdtSyncReplica, live *crdtEntry, dead []crdtEntry) {
	rec := crdtSyncRec{seq: p.next, live: live, dead: dead}
	if rec.slots() == 0 {
		return
	}
	if rec.slots() > m.cfg.logCap {
		if len(p.recs) != 0 {
			m.drops++
		}
		p.recs = nil
		p.next++
		p.base = p.next
		return
	}
	for p.slots()+rec.slots() > m.cfg.logCap {
		p.recs = p.recs[1:]
		m.drops++
	}
	p.recs = append(p.recs, rec)
	p.base = p.recs[0].seq
	p.next++
}

// mutate applies one local mutation as actor r and logs its delta.
func (m *crdtSyncModel) mutate(r int, op, x, y uint64) (code, q1, q2 uint64) {
	p := m.reps[r]
	var removed []crdtEntry
	var live *crdtEntry
	withKey := func(match func(crdtEntry) bool) []crdtEntry {
		var list []crdtEntry
		for _, e := range p.sorted() {
			if match(e) {
				list = append(list, e)
			}
		}
		return list
	}
	k := x >> 32
	event := true
	key := x
	switch op {
	case 0:
		removed = withKey(func(e crdtEntry) bool { return e.key == x })
	case 1:
		removed = withKey(func(e crdtEntry) bool { return e.key == x })
		event = false
	case 2:
		removed = withKey(func(e crdtEntry) bool { return e.key>>32 == k })
	case 3:
		removed = withKey(func(e crdtEntry) bool { return e.key>>32 == k })
		event = false
	case 4:
		total := x & crdtMapLow
		for _, e := range withKey(func(e crdtEntry) bool { return e.key>>32 == k }) {
			if e.dot>>48 == uint64(r) {
				removed = []crdtEntry{e}
				total += e.key & crdtMapLow
				break
			}
		}
		if p.vv[r] >= crdtDotSeqMax || total > crdtMapLow {
			return crdtOverflow, 0, 0
		}
		key = k<<32 | total
	case 11, 12:
		// A remove-wins event replaces the element's entries of both
		// polarities; the add key is 2x + 1, the remove key 2x.
		removed = withKey(func(e crdtEntry) bool { return e.key>>1 == x })
		key = x<<1 | (12 - op)
	}
	if event {
		if p.vv[r] >= crdtDotSeqMax {
			return crdtOverflow, 0, 0
		}
		if len(removed) == 0 && len(p.entries) == m.cfg.capacity {
			return crdtFull, 0, 0
		}
		p.vv[r]++
		live = &crdtEntry{key, crdtDot(r, p.vv[r])}
		q1 = 1
	}
	for _, e := range removed {
		delete(p.entries, e)
	}
	if live != nil {
		p.entries[*live] = true
	}
	m.record(p, live, removed)
	return crdtOk, q1, uint64(len(removed))
}

// stable is section 15.11: every row of the matrix covers the dot, and no
// row's own word is ahead of this replica's vector.
func (m *crdtSyncModel) stable(p *crdtSyncReplica, dot uint64) bool {
	rows, own := m.unstable(p, dot)
	switch m.unsound {
	case 1:
		return rows == 0
	case 2:
		return rows <= 1 && own == 0
	}
	return rows == 0 && own == 0
}

// unstable counts the rows that do not cover the dot and the rows whose
// own word is ahead of this replica's vector. A dot that is none, or of an
// actor outside the vector, is covered by no row.
func (m *crdtSyncModel) unstable(p *crdtSyncReplica, dot uint64) (rows, own int) {
	n := uint64(len(p.vv))
	actor, seq := dot>>48, dot&crdtDotSeqMax
	if actor >= n || seq == 0 {
		return int(n), 0
	}
	for k := uint64(0); k < n; k++ {
		if p.matrix[k*n+actor] < seq {
			rows++
		}
		if p.matrix[k*n+k] > p.vv[k] {
			own++
		}
	}
	return rows, own
}

// forget removes the entries of an absent element when a remove entry is
// among them and all are stable, and logs the delta.
func (m *crdtSyncModel) forget(r int, elem uint64) (code, q1, q2 uint64) {
	p := m.reps[r]
	var held []crdtEntry
	ok := false
	for _, e := range p.sorted() {
		if e.key>>1 == elem {
			held = append(held, e)
			if e.key&1 == 0 {
				ok = true
			}
		}
	}
	rows, own := 0, 0
	for _, e := range held {
		r, o := m.unstable(p, e.dot)
		rows, own = rows+r, own+o
	}
	for _, e := range held {
		if !m.stable(p, e.dot) {
			if ok {
				m.blocked++
				if rows != 0 {
					m.blockedRows++
				} else if own != 0 {
					m.blockedOwn++
				}
			}
			return crdtOk, 0, 0
		}
	}
	if !ok {
		return crdtOk, 0, 0
	}
	for _, e := range held {
		delete(p.entries, e)
	}
	if m.unsound != 3 {
		m.record(p, nil, held)
	}
	m.forgets++
	m.forgotten += len(held)
	return crdtOk, 0, uint64(len(held))
}

// report is the message of 15.11: 01 0F actor n word[0] .. word[n-1].
func (m *crdtSyncModel) report(r int) []byte {
	p := m.reps[r]
	b := []byte{1, 15}
	b = binary.AppendUvarint(b, uint64(r))
	b = binary.AppendUvarint(b, uint64(len(p.vv)))
	for _, w := range p.vv {
		b = binary.AppendUvarint(b, w)
	}
	return b
}

// note reads a report the model wrote and raises its actor's row.
func (m *crdtSyncModel) note(r int, b []byte) (code, q1 uint64) {
	p := m.reps[r]
	rd := &crdtWireReader{b: b, at: 2}
	actor := rd.uv()
	n := rd.uv()
	words := make([]uint64, 0, len(p.vv))
	for i := uint64(0); !rd.bad && i < n; i++ {
		words = append(words, rd.uv())
	}
	if len(b) < 2 || b[0] != 1 || b[1] != 15 || rd.bad || rd.at != len(b) || n != uint64(len(p.vv)) || actor >= n {
		return crdtInvalid, 0
	}
	for i, w := range words {
		if at := int(actor)*len(p.vv) + i; w > p.matrix[at] {
			p.matrix[at] = w
		}
	}
	return crdtOk, actor
}

// contains is rwset_contains: an add entry and no remove entry.
func (p *crdtSyncReplica) contains(elem uint64) bool {
	return p.entries != nil && p.polarities(elem) == 2
}

// polarities: bit 0 when the element holds a remove entry, bit 1 an add.
func (p *crdtSyncReplica) polarities(elem uint64) int {
	bits := 0
	for e := range p.entries {
		if e.key>>1 == elem {
			bits |= 1 << (e.key & 1)
		}
	}
	return bits
}

// checkReads compares what every replica reads with the history of adds
// and removes, which knows nothing of entries, messages or forgetting. A
// replica has seen the events its vector covers; of those on one element,
// the ones no later one observed survive; the element is present when an
// add survives and no remove does (ASB18 section 7, figure 16).
func (m *crdtSyncModel) checkReads(t *testing.T, name string, keys int) {
	t.Helper()
	for r, p := range m.reps {
		survive := map[uint64]int{}
		for i, ev := range m.hist {
			if !p.covers(ev.dot) {
				continue
			}
			observed := false
			for j, later := range m.hist {
				if i != j && later.elem == ev.elem && p.covers(later.dot) && ev.dot&crdtDotSeqMax <= later.past[ev.dot>>48] {
					observed = true
					break
				}
			}
			if !observed {
				if ev.add {
					survive[ev.elem] |= 2
				} else {
					survive[ev.elem] |= 1
				}
			}
		}
		for elem := uint64(1); elem <= uint64(keys); elem++ {
			if got, want := p.contains(elem), survive[elem] == 2; got != want {
				m.fail(t, "%s: operation %d (%s): replica %d reads element %d as present=%v, the history says %v", name, len(m.ops)-1, crdtSyncDescribe(m.ops[len(m.ops)-1]), r, elem, got, want)
			}
		}
	}
}

func crdtSyncPutEntry(b []byte, e crdtEntry) []byte {
	b = binary.AppendUvarint(b, e.key)
	b = binary.AppendUvarint(b, e.dot>>48)
	return binary.AppendUvarint(b, e.dot&crdtDotSeqMax)
}

func crdtSyncPutRec(b []byte, r crdtSyncRec) []byte {
	head := uint64(2 * len(r.dead))
	if r.live != nil {
		head++
	}
	b = binary.AppendUvarint(b, head)
	if r.live != nil {
		b = crdtSyncPutEntry(b, *r.live)
	}
	for _, e := range r.dead {
		b = crdtSyncPutEntry(b, e)
	}
	return b
}

func crdtSyncEncodeDeltas(lo uint64, recs []crdtSyncRec) []byte {
	b := binary.AppendUvarint([]byte{1, 10}, lo)
	b = binary.AppendUvarint(b, lo+uint64(len(recs)))
	for _, r := range recs {
		b = crdtSyncPutRec(b, r)
	}
	return b
}

func (m *crdtSyncModel) stateBytes(p *crdtSyncReplica) []byte {
	entries := p.sorted()
	st := crdtCodecState{kind: crdtCodecDots, n: m.cfg.replicas, m: len(entries)}
	st.words = append(st.words, p.vv...)
	for _, e := range entries {
		st.words = append(st.words, e.key, e.dot)
	}
	return append(binary.AppendUvarint([]byte{1, 11}, p.next), crdtCodecEncode(st)...)
}

func crdtSyncEncodeAck(n uint64, refused bool) []byte {
	b := binary.AppendUvarint([]byte{1, 12}, n)
	if refused {
		return append(b, 1)
	}
	return append(b, 0)
}

func crdtSyncEncodeEcho(kind byte, to int, lo, hi uint64) []byte {
	b := binary.AppendUvarint([]byte{1, kind}, uint64(to))
	return binary.AppendUvarint(binary.AppendUvarint(b, lo), hi)
}

// send is sections 15.4 and 15.12. With `from` inside the echo of `peer`
// (and the echo this log's): the echo message for the rest of it. Otherwise
// nothing when the neighbor has everything; the full state when the log
// starts after `from`; or the records from `from` on, up to the echo when
// `from` is below it, as many as fit after a header sized for where the
// interval could end.
func (m *crdtSyncModel) send(r, peer int, from uint64, limit int) (code, hi, full uint64, wire []byte) {
	p := m.reps[r]
	lo, end := p.elo[peer], p.ehi[peer]
	if lo <= from && from < end && end <= p.next {
		wire = crdtSyncEncodeEcho(16, peer, from, end)
		if len(wire) > limit {
			return crdtFull, 0, 0, nil
		}
		m.echoes++
		m.echoed += int(end - from)
		if from < p.base {
			m.echoStates++
		}
		m.wireBytes += len(wire)
		return crdtOk, end, 0, wire
	}
	upto := p.next
	if p.base <= from && from < lo && lo < end && end <= p.next {
		upto = lo
		m.upto++
	}
	if from >= upto {
		return crdtOk, p.next, 0, nil
	}
	if from < p.base {
		wire = m.stateBytes(p)
		if len(wire) > limit {
			return crdtFull, 0, 0, nil
		}
		m.fulls++
		m.wireBytes += len(wire)
		return crdtOk, p.next, 1, wire
	}
	used := 2 + len(binary.AppendUvarint(nil, from)) + len(binary.AppendUvarint(nil, upto))
	var recs []crdtSyncRec
	for _, rec := range p.recs {
		if rec.seq < from {
			continue
		}
		if rec.seq >= upto {
			break
		}
		size := len(crdtSyncPutRec(nil, rec))
		if used+size > limit {
			break
		}
		used += size
		recs = append(recs, rec)
	}
	if len(recs) == 0 {
		return crdtFull, 0, 0, nil
	}
	if from+uint64(len(recs)) < upto {
		m.partial++
	}
	m.intervals++
	m.records += len(recs)
	wire = crdtSyncEncodeDeltas(from, recs)
	m.wireBytes += len(wire)
	return crdtOk, from + uint64(len(recs)), 0, wire
}

type crdtSyncWire struct {
	state  bool
	lo, hi uint64
	recs   []crdtSyncRec
	st     crdtCodecState
}

// crdtSyncParse accepts exactly the deltas and state messages an encoder
// writes: it reads what the bytes spell, applies the rules of section 15.2,
// and requires the re-encoding to be the input.
func crdtSyncParse(b []byte) (crdtSyncWire, bool) {
	var w crdtSyncWire
	if len(b) < 2 || b[0] != 1 {
		return w, false
	}
	rd := &crdtWireReader{b: b, at: 2}
	switch b[1] {
	case 10:
		w.lo, w.hi = rd.uv(), rd.uv()
		if rd.bad || w.lo >= w.hi || w.hi > crdtSyncSeqMax {
			return w, false
		}
		for n := w.lo; n < w.hi; n++ {
			if rd.at >= len(b) {
				return w, false
			}
			head := rd.uv()
			if rd.bad || head == 0 || head>>1 > uint64(len(b)) {
				return w, false
			}
			rec := crdtSyncRec{seq: n}
			for j := uint64(0); j < head>>1+head&1; j++ {
				key, actor, seq := rd.uv(), rd.uv(), rd.uv()
				if rd.bad || actor >= 65536 || seq == 0 || seq > crdtDotSeqMax {
					return w, false
				}
				e := crdtEntry{key, actor<<48 | seq}
				if head&1 == 1 && j == 0 {
					rec.live = &e
					continue
				}
				if len(rec.dead) != 0 && !crdtEntryLess(rec.dead[len(rec.dead)-1], e) {
					return w, false
				}
				rec.dead = append(rec.dead, e)
			}
			w.recs = append(w.recs, rec)
		}
		return w, rd.at == len(b) && bytes.Equal(crdtSyncEncodeDeltas(w.lo, w.recs), b)
	case 11:
		w.state = true
		w.hi = rd.uv()
		if rd.bad || w.hi == 0 || w.hi > crdtSyncSeqMax {
			return w, false
		}
		st, ok := crdtCodecDecode(crdtCodecDots, b[rd.at:])
		w.st = st
		return w, ok && st.c == 0
	}
	return w, false
}

// fits is section 15.5: the record's dots are in the vector, or its new
// entry extends the vector by one, and a new entry has a slot.
func (m *crdtSyncModel) fits(p *crdtSyncReplica, rec crdtSyncRec) bool {
	fresh := false
	if rec.live != nil {
		actor, seq := rec.live.dot>>48, rec.live.dot&crdtDotSeqMax
		if seq > p.vv[actor] && seq-p.vv[actor] != 1 {
			return false
		}
		fresh = seq > p.vv[actor]
	}
	frees := false
	for _, e := range rec.dead {
		if !p.covers(e.dot) {
			return false
		}
		frees = frees || p.entries[e]
	}
	return !fresh || len(p.entries) < m.cfg.capacity || frees
}

// receiveEcho is section 15.12: an echo message addressed to this replica
// raises `seen` to its end, unless it starts after `seen`.
func (m *crdtSyncModel) receiveEcho(r, from int, b []byte) (code uint64, refused bool) {
	p := m.reps[r]
	rd := &crdtWireReader{b: b, at: 2}
	to, lo, hi := rd.uv(), rd.uv(), rd.uv()
	if rd.bad || rd.at != len(b) || lo >= hi || hi > crdtSyncSeqMax || to > 1<<32-1 || !bytes.Equal(crdtSyncEncodeEcho(16, int(to), lo, hi), b) {
		return crdtInvalid, false
	}
	if to != uint64(r) {
		m.echoStray++
		if m.unsoundEcho != 1 {
			return crdtInvalid, false
		}
	}
	if lo > p.seen[from] {
		m.echoRefused++
		return crdtOk, true
	}
	if hi > p.seen[from] {
		p.seen[from] = hi
	} else {
		m.echoStale++
	}
	return crdtOk, false
}

// receive is sections 15.5 and 15.12: an echo message, or a deltas or
// state message, after which what this replica numbered is the sender's
// echo.
func (m *crdtSyncModel) receive(r, from int, b []byte) (code uint64, refused bool) {
	if len(b) >= 2 && b[0] == 1 && b[1] == 16 {
		return m.receiveEcho(r, from, b)
	}
	p := m.reps[r]
	before := p.next
	code, refused = m.receiveChanges(r, from, b)
	if code == crdtOk && p.next != before && !m.cfg.noEcho {
		// The run this receive numbered extends the sender's echo when it
		// starts where the echo ends, and replaces it otherwise.
		if !(p.elo[from] < p.ehi[from] && (p.ehi[from] == before || m.unsoundEcho == 2)) {
			p.elo[from] = before
		}
		p.ehi[from] = p.next
	}
	return code, refused
}

// receiveChanges is section 15.5.
func (m *crdtSyncModel) receiveChanges(r, from int, b []byte) (code uint64, refused bool) {
	p := m.reps[r]
	w, ok := crdtSyncParse(b)
	if !ok {
		return crdtInvalid, false
	}
	for _, rec := range w.recs {
		entries := rec.dead
		if rec.live != nil {
			entries = append([]crdtEntry{*rec.live}, entries...)
		}
		for _, e := range entries {
			if e.dot>>48 >= uint64(m.cfg.replicas) {
				return crdtActorOutOfRange, false
			}
		}
	}
	seen := p.seen[from]
	if w.lo > seen {
		m.refusals++
		return crdtOk, true
	}
	if w.hi <= seen {
		m.stale++
		return crdtOk, false
	}
	if w.state {
		if w.st.n != m.cfg.replicas {
			return crdtShapeMismatch, false
		}
		if w.st.m > m.cfg.scratch {
			return crdtFull, false
		}
		other := map[crdtEntry]bool{}
		for i := 0; i < w.st.m; i++ {
			rec := w.st.record(i, 2)
			other[crdtEntry{rec[0], rec[1]}] = true
		}
		otherVV := w.st.vv()
		otherCovers := func(dot uint64) bool { return dot&crdtDotSeqMax <= otherVV[dot>>48] }
		// The join by definition, for two vector contexts.
		joined := map[crdtEntry]bool{}
		for e := range p.entries {
			if other[e] || !otherCovers(e.dot) {
				joined[e] = true
			}
		}
		for e := range other {
			if p.entries[e] || !p.covers(e.dot) {
				joined[e] = true
			}
		}
		if len(joined) > m.cfg.capacity {
			return crdtFull, false
		}
		changed := len(joined) != len(p.entries)
		for e := range joined {
			changed = changed || !p.entries[e]
		}
		for i, v := range otherVV {
			if v > p.vv[i] {
				p.vv[i] = v
				changed = true
			}
		}
		p.entries = joined
		p.seen[from] = w.hi
		if changed {
			// Numbered, not logged: the log is cut.
			if len(p.recs) != 0 {
				m.cuts++
			}
			p.recs = nil
			p.next++
			p.base = p.next
		}
		return crdtOk, false
	}
	first := true
	for _, rec := range w.recs[seen-w.lo:] {
		if !m.fits(p, rec) {
			if first {
				return crdtFull, false
			}
			break
		}
		first = false
		changed := false
		for _, e := range rec.dead {
			if p.entries[e] {
				delete(p.entries, e)
				changed = true
			}
		}
		if rec.live != nil && !p.covers(rec.live.dot) {
			p.entries[*rec.live] = true
			p.vv[rec.live.dot>>48] = rec.live.dot & crdtDotSeqMax
			changed = true
		}
		if changed {
			m.record(p, rec.live, rec.dead)
		}
		p.seen[from]++
	}
	return crdtOk, false
}

func (m *crdtSyncModel) ack(r, peer int, b []byte) (code, acked, refused uint64) {
	p := m.reps[r]
	if len(b) < 2 || b[0] != 1 || b[1] != 12 {
		return crdtInvalid, 0, 0
	}
	rd := &crdtWireReader{b: b, at: 2}
	n := rd.uv()
	if rd.bad || rd.at+1 != len(b) || b[rd.at] > 1 || n > p.next {
		return crdtInvalid, 0, 0
	}
	if b[rd.at] == 1 || n > p.acked[peer] {
		p.acked[peer] = n
	}
	return crdtOk, p.acked[peer], uint64(b[rd.at])
}

func (m *crdtSyncModel) collect(r int) {
	p := m.reps[r]
	low := p.next
	for j, a := range p.acked {
		if j != r && a < low {
			low = a
		}
	}
	if low <= p.base {
		return
	}
	for len(p.recs) != 0 && p.recs[0].seq < low {
		p.recs = p.recs[1:]
	}
	p.base = low
}

func crdtSyncFold(h, w uint64) uint64 { return (h ^ w) * 1099511628211 }

// words is the replica's protocol state as the driver folds it.
func (m *crdtSyncModel) words(r int, code, q1, q2 uint64) []uint64 {
	p := m.reps[r]
	entries := p.sorted()
	words := []uint64{code, q1, q2, uint64(len(entries))}
	for _, e := range entries {
		words = append(words, e.key, e.dot)
	}
	words = append(words, p.vv...)
	words = append(words, p.next, p.base, uint64(p.slots()))
	for _, rec := range p.recs {
		if rec.live != nil {
			words = append(words, rec.seq|crdtSyncLive, rec.live.key, rec.live.dot)
		}
		for _, e := range rec.dead {
			words = append(words, rec.seq, e.key, e.dot)
		}
	}
	words = append(words, p.acked...)
	words = append(words, p.seen...)
	words = append(words, p.elo...)
	words = append(words, p.ehi...)
	return append(words, p.matrix...)
}

// The operations of a trace, as the driver decodes them:
//
//	0..4  a local mutation at r: add x, remove x, put x, remove key x >> 32,
//	      counter increment x
//	5     send from r to peer x & 255 into (x >> 8) bytes, from counter y
//	      (all ones: the acknowledged counter); the message gets the next id
//	6     r receives message x, sent by replica y; the acknowledgement gets
//	      the next id
//	7     r reads acknowledgement x as coming from peer y
//	8     garbage collection at r
//	9     crash of r (the log, the acknowledged counters and the echoes
//	      go); x = 1 loses `seen` too
//	10    r receives the forged bytes inj[x >> 16 : (x >> 16) + (x & 65535)]
//	      as coming from replica y
//	11,12 a remove-wins add or remove of element x at r
//	13    r forgets element x (rwset_forget_delta, then sync_record)
//	14    r writes its stability report; the report gets the next id
//	15    r reads report x
const crdtSyncAcked = ^uint64(0)

func (m *crdtSyncModel) push(o crdtOp) {
	r := int(o.r)
	p := m.reps[r]
	h := uint64(14695981039346656037)
	var code, q1, q2 uint64
	switch o.op {
	case 0, 1, 2, 3, 4:
		code, q1, q2 = m.mutate(r, o.op, o.x, o.y)
	case 11, 12:
		past := append([]uint64(nil), p.vv...)
		code, q1, q2 = m.mutate(r, o.op, o.x, o.y)
		if code == crdtOk {
			m.hist = append(m.hist, crdtSyncEvent{o.x, o.op == 11, crdtDot(r, p.vv[r]), past})
		}
	case 13:
		code, q1, q2 = m.forget(r, o.x)
	case 14:
		wire := m.report(r)
		for _, b := range wire {
			h = crdtSyncFold(h, uint64(b))
		}
		h = crdtSyncFold(h, uint64(len(wire)))
		m.reports = append(m.reports, wire)
	case 15:
		code, q1 = m.note(r, m.reports[o.x])
	case 5:
		from := o.y
		if from == crdtSyncAcked {
			from = p.acked[o.x&255]
		}
		var wire []byte
		code, q1, q2, wire = m.send(r, int(o.x&255), from, int(o.x>>8))
		if code != crdtOk {
			q1 = 1 // the driver reports that the buffer was left untouched
		}
		for _, b := range wire {
			h = crdtSyncFold(h, uint64(b))
		}
		h = crdtSyncFold(h, uint64(len(wire)))
		m.msgs = append(m.msgs, wire)
	case 6, 10:
		var wire []byte
		if o.op == 6 {
			wire = m.msgs[o.x]
		} else {
			wire = m.inj[o.x>>16 : o.x>>16+o.x&65535]
		}
		var refused bool
		code, refused = m.receive(r, int(o.y), wire)
		if code == crdtOk {
			ack := crdtSyncEncodeAck(p.seen[o.y], refused)
			for _, b := range ack {
				h = crdtSyncFold(h, uint64(b))
			}
			h = crdtSyncFold(h, uint64(len(ack)))
			m.acks = append(m.acks, ack)
			if refused {
				q1 = 1
			}
			q2 = p.seen[o.y]
		}
	case 7:
		code, q1, q2 = m.ack(r, int(o.y), m.acks[o.x])
	case 8:
		m.collect(r)
	case 9:
		p.recs = nil
		p.base = p.next
		for j := range p.acked {
			p.acked[j] = 0
			p.elo[j], p.ehi[j] = 0, 0
			if o.x == 1 {
				p.seen[j] = 0
			}
		}
		if o.x == 1 {
			// The matrix is volatile: lost with the rest.
			for j := range p.matrix {
				p.matrix[j] = 0
			}
		}
	}
	words := m.words(r, code, q1, q2)
	for _, w := range words {
		h = crdtSyncFold(h, w)
	}
	m.ops = append(m.ops, o)
	m.expect = append(m.expect, h)
	m.lines = append(m.lines, crdtLine(words))
}

// group is the element or key an entry belongs to: the bound is one entry
// per actor per group.
func (m *crdtSyncModel) group(key uint64) uint64 {
	switch m.cfg.kind {
	case 0:
		return key
	case 3:
		return key >> 1
	}
	return key >> 32
}

// checkBound: at most one entry per actor per element or key, at every
// replica. The vector context holds by construction of the model's state;
// that the Oak state agrees is the hash comparison.
func (m *crdtSyncModel) checkBound(t *testing.T, name string) {
	t.Helper()
	for r, p := range m.reps {
		held := map[[2]uint64]int{}
		for e := range p.entries {
			held[[2]uint64{e.dot >> 48, m.group(e.key)}]++
		}
		for k, n := range held {
			if n > 1 {
				m.fail(t, "%s: operation %d: replica %d holds %d entries of actor %d for %d", name, len(m.ops)-1, r, n, k[0], k[1])
			}
		}
	}
}

func crdtSyncDescribe(o crdtOp) string {
	names := []string{"add", "remove", "put", "remove key", "counter inc", "send", "receive", "ack", "collect", "crash", "receive forged", "remove-wins add", "remove-wins remove", "forget", "report", "read report"}
	return fmt.Sprintf("%s r=%d x=%d y=%d", names[o.op], o.r, o.x, o.y)
}

// crdtSyncTrace generates a trace and runs the model alongside. `forge`
// adds forged messages (mutations of real ones); the bound is asserted only
// without them.
func crdtSyncTrace(t *testing.T, name string, random *rand.Rand, cfg crdtSyncConfig, length, keys int, forge bool) *crdtSyncModel {
	t.Helper()
	return crdtSyncTraceOf(t, name, random, newCrdtSyncModel(cfg), length, keys, forge)
}

func crdtSyncTraceOf(t *testing.T, name string, random *rand.Rand, m *crdtSyncModel, length, keys int, forge bool) *crdtSyncModel {
	t.Helper()
	cfg := m.cfg
	m.forged = forge
	n := cfg.replicas
	replica := func() int { return random.Intn(n) }
	other := func(r int) int { return (r + 1 + random.Intn(n-1)) % n }
	msgFrom := []int{}
	msgTo := []int{}
	strays := 0
	ackFrom := []int{}
	ackTo := []int{}
	push := func(o crdtOp) {
		before := len(m.acks)
		m.push(o)
		if o.op == 5 {
			msgFrom = append(msgFrom, int(o.r))
			msgTo = append(msgTo, int(o.x&255))
			// An echo message is true of its addressee only: every other
			// one also reaches a replica that is neither end of it, which
			// must refuse it.
			if id := len(m.msgs) - 1; !cfg.calm && len(m.msgs[id]) > 1 && m.msgs[id][1] == 16 {
				if strays++; strays%2 == 1 {
					stray := 0
					for stray == msgTo[id] || stray == msgFrom[id] {
						stray++
					}
					m.push(crdtOp{6, uint64(stray), uint64(id), o.r})
				}
			}
		}
		if len(m.acks) != before {
			ackFrom = append(ackFrom, int(o.r))
			ackTo = append(ackTo, int(o.y))
		}
		if !forge {
			m.checkBound(t, name)
			if cfg.kind == 3 {
				m.checkReads(t, name, keys)
			}
		}
	}
	mutation := func(r int) crdtOp {
		key := uint64(random.Intn(keys)) + 1
		switch cfg.kind {
		case 3:
			return crdtOp{11 + uint64(random.Intn(2)), uint64(r), key, 0}
		case 0:
			return crdtOp{uint64(random.Intn(5) / 3), uint64(r), key, 0}
		case 1:
			if random.Intn(3) == 0 {
				return crdtOp{3, uint64(r), key << 32, 0}
			}
			return crdtOp{2, uint64(r), key<<32 | uint64(random.Intn(4)), 0}
		}
		if random.Intn(3) == 0 {
			return crdtOp{3, uint64(r), key << 32, 0}
		}
		return crdtOp{4, uint64(r), key<<32 | uint64(random.Intn(3)), 0}
	}
	// latest: the id of each replica's last report, or -1.
	latest := make([]int, n)
	for i := range latest {
		latest[i] = -1
	}
	recent := func(count int) int {
		if count > 6 && random.Intn(4) != 0 {
			return count - 1 - random.Intn(6)
		}
		return random.Intn(count)
	}
	// quiesce: every pair exchanges until every replica has acknowledged
	// everything.
	quiesce := func() {
		for round := 0; round < 64; round++ {
			quiet := true
			for i := 0; i < n; i++ {
				for j := 0; j < n; j++ {
					if i == j || m.reps[i].acked[j] >= m.reps[i].next {
						continue
					}
					quiet = false
					push(crdtOp{5, uint64(i), uint64(cfg.wire)<<8 | uint64(j), crdtSyncAcked})
					before := len(m.acks)
					push(crdtOp{6, uint64(j), uint64(len(m.msgs) - 1), uint64(i)})
					if len(m.acks) != before {
						push(crdtOp{7, uint64(i), uint64(len(m.acks) - 1), uint64(j)})
					}
				}
			}
			if quiet {
				break
			}
		}
	}
	// exchange: one message from i to j from the acknowledged counter, and
	// its acknowledgement.
	exchange := func(i, j int) {
		push(crdtOp{5, uint64(i), uint64(cfg.wire)<<8 | uint64(j), crdtSyncAcked})
		before := len(m.acks)
		push(crdtOp{6, uint64(j), uint64(len(m.msgs) - 1), uint64(i)})
		if len(m.acks) != before {
			push(crdtOp{7, uint64(i), uint64(len(m.acks) - 1), uint64(j)})
		}
	}
	// ambush: with the replicas level, r removes elem. Either (own) member
	// k adds elem without having seen the remove, then every member sees
	// the remove and reports: every row covers it, but k's report counts
	// an add r lacks. Or member k is the one replica the remove does not
	// reach, and its row is an old one. Either way r reads the reports and
	// may not forget; then k's add reaches r, where the remove still wins.
	ambush := func(r, k int, elem uint64, own bool) {
		quiesce()
		if own {
			push(crdtOp{11, uint64(k), elem, 0})
		}
		push(crdtOp{12, uint64(r), elem, 0})
		if m.reps[r].polarities(elem)&1 == 0 {
			return // the store was full
		}
		for j := 0; j < n; j++ {
			if j != r && (own || j != k) {
				exchange(r, j)
			}
		}
		for j := 0; j < n; j++ {
			if own || j != k {
				latest[j] = len(m.reports)
				push(crdtOp{14, uint64(j), 0, 0})
			}
		}
		for _, id := range latest {
			if id >= 0 {
				push(crdtOp{15, uint64(r), uint64(id), 0})
			}
		}
		before := m.forgets
		push(crdtOp{13, uint64(r), elem, 0})
		if !own {
			push(crdtOp{11, uint64(k), elem, 0})
		}
		exchange(k, r)
		if m.forgets != before {
			m.fail(t, "%s: operation %d: replica %d forgot element %d while member %d could still add it unseen", name, len(m.ops)-1, r, elem, k)
		}
	}
	for len(m.ops) < length {
		r := replica()
		if cfg.kind == 3 {
			// Reports are written, read late, twice and out of order, by
			// any replica; elements are forgotten at any time.
			if q := random.Intn(100); q < 32 {
				switch {
				case q < 8:
					latest[r] = len(m.reports)
					push(crdtOp{14, uint64(r), 0, 0})
				case q < 14:
					if len(m.reports) != 0 {
						push(crdtOp{15, uint64(r), uint64(recent(len(m.reports))), 0})
					}
				case q < 19:
					// The latest report of every member that has one.
					for _, id := range latest {
						if id >= 0 {
							push(crdtOp{15, uint64(r), uint64(id), 0})
						}
					}
				case q < 21:
					// Every replica catches up with every other, every
					// member reports, and r reads the reports: what the
					// replicas hold now is stable at r, and stays so while
					// they go on changing.
					quiesce()
					for k := 0; k < n; k++ {
						latest[k] = len(m.reports)
						push(crdtOp{14, uint64(k), 0, 0})
					}
					for _, id := range latest {
						push(crdtOp{15, uint64(r), uint64(id), 0})
					}
				case q < 23:
					// A remove at r that one member cannot be shown to
					// have seen, or that one member has answered with an
					// add r does not hold yet: r must not forget it.
					ambush(r, other(r), uint64(random.Intn(keys))+1, q == 21)
				default:
					// Mostly an element r holds a remove entry of.
					elem := uint64(random.Intn(keys)) + 1
					for try := 0; try < keys && random.Intn(4) != 0 && m.reps[r].polarities(elem)&1 == 0; try++ {
						elem = elem%uint64(keys) + 1
					}
					push(crdtOp{13, uint64(r), elem, 0})
				}
				continue
			}
		}
		switch p := random.Intn(100); {
		case p < 26:
			push(mutation(r))
		case p < 44:
			push(crdtOp{5, uint64(r), uint64(cfg.wire)<<8 | uint64(other(r)), crdtSyncAcked})
		case p < 48:
			// A send from a counter that is not the acknowledged one.
			from := uint64(random.Intn(int(m.reps[r].next) + 2))
			if cfg.calm {
				from = crdtSyncAcked
			}
			push(crdtOp{5, uint64(r), uint64(cfg.wire)<<8 | uint64(other(r)), from})
		case p < 51:
			// A short buffer: a prefix of the interval, or Full.
			room := 4 + random.Intn(24)
			if cfg.calm {
				room = cfg.wire
			}
			push(crdtOp{5, uint64(r), uint64(room)<<8 | uint64(other(r)), crdtSyncAcked})
		case p < 76:
			if len(m.msgs) != 0 {
				id := recent(len(m.msgs))
				to := msgTo[id]
				if !cfg.calm && random.Intn(12) == 0 {
					to = other(msgFrom[id])
				}
				push(crdtOp{6, uint64(to), uint64(id), uint64(msgFrom[id])})
			}
		case p < 90:
			if len(m.acks) != 0 {
				id := recent(len(m.acks))
				to := ackTo[id]
				if !cfg.calm && random.Intn(20) == 0 {
					to = other(ackFrom[id])
				}
				push(crdtOp{7, uint64(to), uint64(id), uint64(ackFrom[id])})
			}
		case p < 95:
			push(crdtOp{8, uint64(r), 0, 0})
		case p < 97:
			if cfg.calm {
				push(crdtOp{8, uint64(r), 0, 0})
			} else {
				push(crdtOp{9, uint64(r), uint64(random.Intn(2)), 0})
			}
		default:
			if forge && len(m.msgs) != 0 {
				id := recent(len(m.msgs))
				wire := crdtSyncMutate(random, m.msgs[id])
				at := len(m.inj)
				if at+len(wire) < 1<<16 && len(wire) < 1<<16 {
					m.inj = append(m.inj, wire...)
					push(crdtOp{10, uint64(msgTo[id]), uint64(at)<<16 | uint64(len(wire)), uint64(msgFrom[id])})
				}
			}
		}
	}
	equal := func() {
		for r := 1; r < n; r++ {
			a, b := m.reps[0], m.reps[r]
			if fmt.Sprint(a.sorted(), a.vv) != fmt.Sprint(b.sorted(), b.vv) {
				m.fail(t, "%s: replicas 0 and %d differ at quiescence:\n%v %v\n%v %v", name, r, a.sorted(), a.vv, b.sorted(), b.vv)
			}
		}
	}
	m.during = m.forgets
	quiesce()
	if !forge {
		equal()
	}
	if cfg.kind == 3 && !forge {
		// With every replica caught up, one round of reports makes every
		// entry stable everywhere. A replica that has read all the reports
		// but one forgets nothing; with the last one it forgets every
		// absent element, and the forgetting reaches the others as changes.
		first := len(m.reports)
		for k := 0; k < n; k++ {
			push(crdtOp{14, uint64(k), 0, 0})
		}
		who := random.Intn(n)
		for k := 0; k < n-1; k++ {
			push(crdtOp{15, uint64(who), uint64(first + k), 0})
		}
		held := 0
		for elem := uint64(1); elem <= uint64(keys); elem++ {
			if bits := m.reps[who].polarities(elem); bits&1 != 0 {
				held++
			}
		}
		before := m.forgets
		for elem := uint64(1); elem <= uint64(keys); elem++ {
			push(crdtOp{13, uint64(who), elem, 0})
		}
		early := m.forgets - before
		push(crdtOp{15, uint64(who), uint64(first + n - 1), 0})
		for elem := uint64(1); elem <= uint64(keys); elem++ {
			push(crdtOp{13, uint64(who), elem, 0})
		}
		if m.forgets-before != held {
			m.fail(t, "%s: replica %d holds %d removed elements and forgot %d with every report read (%d before the last)", name, who, held, m.forgets-before, early)
		}
		quiesce()
		equal()
		for r, p := range m.reps {
			for elem := uint64(1); elem <= uint64(keys); elem++ {
				if bits := p.polarities(elem); bits&1 != 0 {
					m.fail(t, "%s: replica %d still holds a remove entry of element %d after the forgetting reached it", name, r, elem)
				}
			}
		}
	}
	return m
}

// crdtSyncMutate changes a message: a flipped bit, a cut, an extension, a
// replaced byte, or one integer of the header raised.
func crdtSyncMutate(random *rand.Rand, wire []byte) []byte {
	out := append([]byte(nil), wire...)
	if len(out) == 0 {
		return []byte{1, 10}
	}
	switch random.Intn(6) {
	case 0:
		at := random.Intn(len(out))
		out[at] ^= 1 << random.Intn(8)
	case 1:
		out = out[:random.Intn(len(out))]
	case 2:
		out = append(out, byte(random.Intn(256)))
	case 3:
		out[random.Intn(len(out))] = byte(random.Intn(256))
	case 4:
		if len(out) > 2 {
			out[2+random.Intn(len(out)-2)]++
		}
	default:
		// The same message again: a duplicate through the forged path.
	}
	return out
}

const crdtSyncPreludeCompiled = `package main
import("crdt")
putchar: (ch: c.Int): c.Int = c.extern("putchar")

emit: (v: u64): () {
  shift: u64 = 64
  i: u32 = 0
  while i < 16 {
    shift = shift - 4
    d: u64 = (v >> shift) & 15
    ch: u64 = d < 10 ? d + 48 | d + 87
    _ = putchar(c.Int(i32_bits_u32(u32_trunc_u64(ch))))
    i = i + 1
  }
  _ = putchar(c.Int(32))
}

newline: (): () { _ = putchar(c.Int(10)) }

main: (): i32 {
  failed: u32 = run()
  failed != u32(0) ? {
    emit(u64(failed))
    newline()
  }
  failed == u32(0) ? i32(42) | i32(1)
}
`

const crdtSyncPreludeInterpreted = `package main
import("crdt")

emit: (v: u64): () { }

newline: (): () { }
`

const crdtSyncDriver = `
NONE: u64 = 18446744073709551615

err_code: (e: crdt.Error): u64 {
  e ?
    | .ShapeMismatch => u64(1)
    | .ActorOutOfRange => u64(2)
    | .Overflow => u64(3)
    | .Full => u64(4)
    | .Invalid => u64(5)
    | .Insufficient => u64(6)
}

flag: (b: Bool): u64 = b ? u64(1) | u64(0)

fold: (h: u64, w: u64): u64 = (h ^ w) * u64(1099511628211)

map_k: (x: u64): u32 = u32_trunc_u64(x >> u64(32))
map_low: (x: u64): u32 = u32_trunc_u64(x & u64(4294967295))

mutate: (op: u64, e: [*]crdt.Dotted, c: u32, vv: [*]u64, actor: u32, x: u64, dead: [*]crdt.Dotted): Result[crdt.Delta, crdt.Error] {
  op == u64(11) ? crdt.rwset_add_delta(e, c, vv, actor, x, dead) | (op == u64(12) ? crdt.rwset_remove_delta(e, c, vv, actor, x, dead) | (op == u64(0) ? crdt.awset_add_delta(e, c, vv, actor, x, dead) | (op == u64(1) ? crdt.awset_remove_delta(e, c, x, dead) | (op == u64(2) ? crdt.ormap_put_delta(e, c, vv, actor, map_k(x), map_low(x), dead) | (op == u64(3) ? crdt.ormap_remove_delta(e, c, map_k(x), dead) | crdt.ormap_counter_inc_delta(e, c, vv, actor, map_k(x), map_low(x), dead))))))
}

// word folds one word of the state and, when 'show' is set, prints it.
word: (show: Bool, h: u64, w: u64): u64 {
  show ? { emit(w) }
  fold(h, w)
}

// digest folds the operation's result and the replica's whole protocol
// state, in the order of the model's 'words'.
digest: (show: Bool, start: u64, code: u64, q1: u64, q2: u64, e: []crdt.Dotted, vv: []u64, log: crdt.SyncLog, s: []crdt.SyncSlot, ak: []u64, sn: []u64, el: []u64, eh: []u64, mx: []u64): u64 {
  h: u64 = word(show, word(show, word(show, word(show, start, code), q1), q2), u64(len(e)))
  i: u32 = 0
  while i < len(e) {
    h = word(show, word(show, h, e[i].key), e[i].dot)
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(vv) {
    h = word(show, h, vv[i])
    i = i + u32(1)
  }
  h = word(show, word(show, word(show, h, log.next), log.base), u64(log.slots))
  i = u32(0)
  while i < len(s) {
    h = word(show, word(show, word(show, h, s[i].seq), s[i].key), s[i].dot)
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(ak) {
    h = word(show, h, ak[i])
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(sn) {
    h = word(show, h, sn[i])
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(el) {
    h = word(show, h, el[i])
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(eh) {
    h = word(show, h, eh[i])
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(mx) {
    h = word(show, h, mx[i])
    i = i + u32(1)
  }
  h
}

zeros: (b: []u8): Bool {
  ok: Bool = true
  i: u32 = 0
  while ok && i < len(b) {
    ok = b[i] == u8(0)
    i = i + u32(1)
  }
  ok
}

run: (): u32 {
  ents: [$RCAP]crdt.Dotted
  cnt: [$R]u32
  vvs: [$RR]u64
  logs: [$RL]crdt.SyncSlot
  lnext: [$R]u64
  lbase: [$R]u64
  lslots: [$R]u32
  acked: [$RR]u64
  seen: [$RR]u64
  elo: [$RR]u64
  ehi: [$RR]u64
  msgs: [$MW]u8
  mlen: [$M]u32
  acks: [$AW]u8
  alen: [$A]u32
  mats: [$RRR]u64
  reps: [$PW]u8
  plen: [$P]u32
  nm: u32 = 0
  na: u32 = 0
  np: u32 = 0
  wdead: [$CAP]crdt.Dotted
  ge: [$G]crdt.Dotted
  gv: [$R]u64
  nb: [$R]u64
  trace: [$TLEN]u64 = [$TLEN]u64{ $TRACE }
  expect: [$NOPS]u64 = [$NOPS]u64{ $EXPECT }
  inj: [$NI]u8 = [$NI]u8{ $INJ }
  failed: u32 = 0
  t: u32 = 0
  while failed == u32(0) && t < u32($NOPS) {
    op: u64 = trace[t * u32(4)]
    r: u32 = u32_trunc_u64(trace[t * u32(4) + u32(1)])
    x: u64 = trace[t * u32(4) + u32(2)]
    y: u64 = trace[t * u32(4) + u32(3)]
    eb: u32 = r * u32($CAP)
    vb: u32 = r * u32($R)
    lb: u32 = r * u32($L)
    xb: u32 = r * u32($RR)
    c: u32 = cnt[r]
    log: crdt.SyncLog = crdt.SyncLog { next: lnext[r], base: lbase[r], slots: lslots[r] }
    code: u64 = 0
    q1: u64 = 0
    q2: u64 = 0
    h: u64 = u64(14695981039346656037)
    op <= u64(4) || (op >= u64(11) && op <= u64(13)) ? {
      res: Result[crdt.Delta, crdt.Error] = op == u64(13) ? crdt.rwset_forget_delta(span(&ents)[eb:eb + u32($CAP)], c, view(&vvs)[vb:vb + u32($R)], view(&mats)[xb:xb + u32($RR)], x, span(&wdead)) | mutate(op, span(&ents)[eb:eb + u32($CAP)], c, span(&vvs)[vb:vb + u32($R)], r, x, span(&wdead))
      res ?
        | .Err(e) => { code = err_code(e) }
        | .Ok(d) => {
          c = d.count
          q1 = flag(d.has_live)
          q2 = u64(d.dead)
          crdt.sync_record(span(&logs)[lb:lb + u32($L)], log, d, view(&wdead)) ?
            | .Err(e) => { code = err_code(e) + u64(100) }
            | .Ok(v) => { log = v }
        }
    }
    op == u64(5) ? {
      peer: u32 = u32_trunc_u64(x & u64(255))
      room: u32 = u32_trunc_u64(x >> u64(8))
      from: u64 = y == NONE ? acked[vb + peer] | y
      mb: u32 = nm * u32($W)
      crdt.sync_send(span(&msgs)[mb:mb + room], view(&logs)[lb:lb + log.slots], log, peer, from, crdt.SyncEcho { lo: elo[vb + peer], hi: ehi[vb + peer] }, view(&ents)[eb:eb + c], view(&vvs)[vb:vb + u32($R)]) ?
        | .Err(e) => {
          code = err_code(e)
          q1 = flag(zeros(view(&msgs)[mb:mb + u32($W)]))
        }
        | .Ok(sent) => {
          mlen[nm] = sent.bytes
          q1 = sent.hi
          q2 = flag(sent.full)
        }
      i: u32 = 0
      while i < mlen[nm] {
        h = fold(h, u64(u32(msgs[mb + i])))
        i = i + u32(1)
      }
      h = fold(h, u64(mlen[nm]))
      nm = nm + u32(1)
    }
    op == u64(6) || op == u64(10) ? {
      from: u32 = u32_trunc_u64(y)
      off: u32 = op == u64(6) ? u32_trunc_u64(x) * u32($W) | u32_trunc_u64(x >> u64(16))
      n: u32 = op == u64(6) ? mlen[u32_trunc_u64(x)] | u32_trunc_u64(x & u64(65535))
      res: Result[crdt.SyncReceipt, crdt.Error] = op == u64(6) ? crdt.sync_receive(span(&ents)[eb:eb + u32($CAP)], c, span(&vvs)[vb:vb + u32($R)], span(&logs)[lb:lb + u32($L)], log, r, seen[vb + from], view(&msgs)[off:off + n], span(&ge), span(&gv)) | crdt.sync_receive(span(&ents)[eb:eb + u32($CAP)], c, span(&vvs)[vb:vb + u32($R)], span(&logs)[lb:lb + u32($L)], log, r, seen[vb + from], view(&inj)[off:off + n], span(&ge), span(&gv))
      res ?
        | .Err(e) => { code = err_code(e) }
        | .Ok(got) => {
          c = got.count
          $ECHO ? {
            mine: crdt.SyncEcho = crdt.sync_echo(crdt.SyncEcho { lo: elo[vb + from], hi: ehi[vb + from] }, log, got.log)
            elo[vb + from] = mine.lo
            ehi[vb + from] = mine.hi
          }
          log = got.log
          seen[vb + from] = got.seen
          q1 = flag(got.refused)
          q2 = got.seen
          ab: u32 = na * u32(16)
          crdt.sync_ack_encode(span(&acks)[ab:ab + u32(16)], got.seen, got.refused) ?
            | .Err(e) => { code = err_code(e) + u64(100) }
            | .Ok(len_) => { alen[na] = len_ }
          i: u32 = 0
          while i < alen[na] {
            h = fold(h, u64(u32(acks[ab + i])))
            i = i + u32(1)
          }
          h = fold(h, u64(alen[na]))
          na = na + u32(1)
        }
    }
    op == u64(7) ? {
      peer: u32 = u32_trunc_u64(y)
      ab: u32 = u32_trunc_u64(x) * u32(16)
      crdt.sync_ack(log, acked[vb + peer], view(&acks)[ab:ab + alen[u32_trunc_u64(x)]]) ?
        | .Err(e) => { code = err_code(e) }
        | .Ok(v) => {
          acked[vb + peer] = v.acked
          q1 = v.acked
          q2 = flag(v.refused)
        }
    }
    op == u64(8) ? {
      k: u32 = 0
      j: u32 = 0
      while j < u32($R) {
        j != r ? {
          nb[k] = acked[vb + j]
          k = k + u32(1)
        }
        j = j + u32(1)
      }
      crdt.sync_collect(span(&logs)[lb:lb + u32($L)], log, view(&nb)[u32(0):k]) ?
        | .Err(e) => { code = err_code(e) }
        | .Ok(v) => { log = v }
    }
    op == u64(9) ? {
      log = crdt.sync_open(log.next)
      j: u32 = 0
      while j < u32($R) {
        acked[vb + j] = u64(0)
        elo[vb + j] = u64(0)
        ehi[vb + j] = u64(0)
        x == u64(1) ? { seen[vb + j] = u64(0) }
        j = j + u32(1)
      }
      j = u32(0)
      while x == u64(1) && j < u32($RR) {
        mats[xb + j] = u64(0)
        j = j + u32(1)
      }
    }
    op == u64(14) ? {
      pb: u32 = np * u32($PB)
      crdt.stable_encode(span(&reps)[pb:pb + u32($PB)], r, view(&vvs)[vb:vb + u32($R)]) ?
        | .Err(e) => { code = err_code(e) }
        | .Ok(len_) => { plen[np] = len_ }
      i: u32 = 0
      while i < plen[np] {
        h = fold(h, u64(u32(reps[pb + i])))
        i = i + u32(1)
      }
      h = fold(h, u64(plen[np]))
      np = np + u32(1)
    }
    op == u64(15) ? {
      pb: u32 = u32_trunc_u64(x) * u32($PB)
      crdt.stable_receive(span(&mats)[xb:xb + u32($RR)], view(&vvs)[vb:vb + u32($R)], view(&reps)[pb:pb + plen[u32_trunc_u64(x)]]) ?
        | .Err(e) => { code = err_code(e) }
        | .Ok(who) => { q1 = u64(who) }
    }
    cnt[r] = c
    lnext[r] = log.next
    lbase[r] = log.base
    lslots[r] = log.slots
    sum: u64 = digest(false, h, code, q1, q2, view(&ents)[eb:eb + c], view(&vvs)[vb:vb + u32($R)], log, view(&logs)[lb:lb + log.slots], view(&acked)[vb:vb + u32($R)], view(&seen)[vb:vb + u32($R)], view(&elo)[vb:vb + u32($R)], view(&ehi)[vb:vb + u32($R)], view(&mats)[xb:xb + u32($RR)])
    sum != expect[t] ? {
      shown: u64 = digest(true, h, code, q1, q2, view(&ents)[eb:eb + c], view(&vvs)[vb:vb + u32($R)], log, view(&logs)[lb:lb + log.slots], view(&acked)[vb:vb + u32($R)], view(&seen)[vb:vb + u32($R)], view(&elo)[vb:vb + u32($R)], view(&ehi)[vb:vb + u32($R)], view(&mats)[xb:xb + u32($RR)])
      newline()
      failed = t + u32(1)
    }
    t = t + u32(1)
  }
  failed
}
`

func crdtSyncProgram(prelude string, m *crdtSyncModel) string {
	cfg := m.cfg
	expect := make([]string, len(m.expect))
	for i, h := range m.expect {
		expect[i] = fmt.Sprint(h)
	}
	var inj []string
	for _, b := range m.inj {
		inj = append(inj, fmt.Sprint(b))
	}
	// One spare element or slot each, so that no array is empty.
	inj = append(inj, "0")
	messages, acks, reports := len(m.msgs)+1, len(m.acks)+1, len(m.reports)+1
	// A report is its header, the actor, the count and one integer of at
	// most ten bytes per replica.
	reportBytes := 4 + 10*cfg.replicas
	r := strings.NewReplacer(
		"$ECHO", fmt.Sprint(!cfg.noEcho),
		"$RCAP", fmt.Sprint(cfg.replicas*cfg.capacity),
		"$RRR", fmt.Sprint(cfg.replicas*cfg.replicas*cfg.replicas),
		"$PW", fmt.Sprint(reports*reportBytes),
		"$PB", fmt.Sprint(reportBytes),
		"$P", fmt.Sprint(reports),
		"$RR", fmt.Sprint(cfg.replicas*cfg.replicas),
		"$RL", fmt.Sprint(cfg.replicas*cfg.logCap),
		"$MW", fmt.Sprint(messages*cfg.wire),
		"$AW", fmt.Sprint(acks*16),
		"$CAP", fmt.Sprint(cfg.capacity),
		"$TLEN", fmt.Sprint(4*len(m.ops)),
		"$NOPS", fmt.Sprint(len(m.ops)),
		"$TRACE", crdtTraceLiteral(m.ops),
		"$EXPECT", strings.Join(expect, ", "),
		"$INJ", strings.Join(inj, ", "),
		"$NI", fmt.Sprint(len(inj)),
		"$M", fmt.Sprint(messages),
		"$A", fmt.Sprint(acks),
		"$G", fmt.Sprint(cfg.scratch),
		"$L", fmt.Sprint(cfg.logCap),
		"$W", fmt.Sprint(cfg.wire),
		"$R", fmt.Sprint(cfg.replicas),
	)
	return prelude + r.Replace(crdtSyncDriver)
}

func crdtSyncFail(t *testing.T, name string, m *crdtSyncModel, failed int, stdout string) {
	t.Helper()
	if failed < 1 || failed > len(m.ops) {
		t.Fatalf("%s: the driver reported operation %d of %d\n%s", name, failed, len(m.ops), tailLines(stdout, 3))
	}
	t.Fatalf("%s: operation %d (%s)\n got  %s\n want %s", name, failed-1, crdtSyncDescribe(m.ops[failed-1]), tailLines(stdout, 1), m.lines[failed-1])
}

func crdtSyncRunCompiled(t *testing.T, name string, m *crdtSyncModel) {
	t.Helper()
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/" + name + "\noak 0.1.0\n",
		"main.oak": crdtSyncProgram(crdtSyncPreludeCompiled, m),
	})
	stdout, code, abnormal := buildAndRunFrom(t, name, New().WithPackageDir(root))
	if abnormal || code != 42 {
		// The driver prints the state of the first operation whose digest
		// differs, then that operation's number.
		lines := strings.Split(strings.TrimRight(stdout, "\n"), "\n")
		var failed int
		if _, err := fmt.Sscanf(strings.TrimSpace(lines[len(lines)-1]), "%x", &failed); err != nil || len(lines) < 2 {
			t.Fatalf("%s: exit=(%d, abnormal=%v)\n%s", name, code, abnormal, tailLines(stdout, 3))
		}
		crdtSyncFail(t, name, m, failed, strings.Join(lines[:len(lines)-1], "\n"))
	}
}

func crdtSyncRunInterpreted(t *testing.T, name string, m *crdtSyncModel) {
	t.Helper()
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/" + name + "\noak 0.1.0\n",
		"main.oak": crdtSyncProgram(crdtSyncPreludeInterpreted, m),
	})
	model, err := New().WithPackageDir(root).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if result := evaluator.Eval(model.Tree.Root, env); result != nil {
		if e, isErr := result.(*object.Error); isErr {
			t.Fatalf("interpreter error evaluating program: %s", e.Message)
		}
	}
	call := parser.New(layout.New(scanner.New("run()"))).ParseProgram()
	result := evaluator.Eval(call, env)
	if e, isErr := result.(*object.Error); isErr {
		t.Fatalf("interpreter error in run(): %s", e.Message)
	}
	integer, ok := result.(*object.Integer)
	if !ok {
		t.Fatalf("interpreter returned %s", result.Inspect())
	}
	if integer.Value != 0 {
		crdtSyncFail(t, name, m, int(integer.Value), "")
	}
}

func TestE2EStdlibCrdtSync(t *testing.T) {
	type trace struct {
		name   string
		cfg    crdtSyncConfig
		length int
		keys   int
		forge  bool
	}
	// Without forged messages the stores are sized exactly to the bound:
	// keys * replicas entries.
	traces := []trace{
		{"awset3", crdtSyncConfig{replicas: 3, capacity: 9, logCap: 64, wire: 256, scratch: 9, kind: 0}, 500, 3, false},
		{"awset3_calm", crdtSyncConfig{replicas: 3, capacity: 9, logCap: 512, wire: 256, scratch: 9, kind: 0, calm: true}, 600, 3, false},
		{"register4_calm", crdtSyncConfig{replicas: 4, capacity: 12, logCap: 512, wire: 320, scratch: 12, kind: 1, calm: true}, 600, 3, false},
		{"awset4_smalllog", crdtSyncConfig{replicas: 4, capacity: 8, logCap: 5, wire: 256, scratch: 8, kind: 0}, 500, 2, false},
		{"awset5", crdtSyncConfig{replicas: 5, capacity: 10, logCap: 24, wire: 320, scratch: 10, kind: 0}, 600, 2, false},
		{"register3", crdtSyncConfig{replicas: 3, capacity: 9, logCap: 32, wire: 256, scratch: 9, kind: 1}, 500, 3, false},
		{"counter3", crdtSyncConfig{replicas: 3, capacity: 9, logCap: 12, wire: 256, scratch: 9, kind: 2}, 500, 3, false},
		{"awset3_forged", crdtSyncConfig{replicas: 3, capacity: 12, logCap: 16, wire: 256, scratch: 10, kind: 0}, 700, 3, true},
		{"register3_forged", crdtSyncConfig{replicas: 3, capacity: 12, logCap: 16, wire: 256, scratch: 12, kind: 1}, 700, 3, true},
		// Remove-wins sets with stability reports and forgetting (15.11).
		{"rwset3", crdtSyncConfig{replicas: 3, capacity: 9, logCap: 16, wire: 256, scratch: 9, kind: 3}, 900, 3, false},
		{"rwset3_calm", crdtSyncConfig{replicas: 3, capacity: 12, logCap: 512, wire: 256, scratch: 12, kind: 3, calm: true}, 800, 4, false},
		{"rwset4", crdtSyncConfig{replicas: 4, capacity: 8, logCap: 24, wire: 320, scratch: 8, kind: 3}, 1000, 2, false},
	}
	for i, tr := range traces {
		t.Run("compiled_"+tr.name, func(t *testing.T) {
			t.Parallel()
			m := crdtSyncTrace(t, tr.name, rand.New(rand.NewSource(int64(9500+i))), tr.cfg, tr.length, tr.keys, tr.forge)
			crdtSyncLog(t, m)
			crdtSyncRunCompiled(t, "crdt_sync_"+tr.name, m)
		})
		t.Run("interpreted_"+tr.name, func(t *testing.T) {
			t.Parallel()
			m := crdtSyncTrace(t, tr.name, rand.New(rand.NewSource(int64(9600+i))), tr.cfg, tr.length/8, tr.keys, tr.forge)
			crdtSyncRunInterpreted(t, "crdt_sync_"+tr.name+"_interpreted", m)
		})
	}
}

// crdtSyncLog reports what a trace exercised and requires the compiled
// traces to cover the protocol's branches.
func crdtSyncLog(t *testing.T, m *crdtSyncModel) {
	t.Helper()
	t.Logf("%d operations, %d messages (%d intervals, %d of them prefixes, %d full states), %d refused, %d duplicates, %d log cuts, %d records dropped by a full log",
		len(m.ops), len(m.msgs), m.intervals, m.partial, m.fulls, m.refusals, m.stale, m.cuts, m.drops)
	// The remove-wins traces bring the replicas level before a round of
	// reports, which leaves few gaps to refuse; the other traces cover
	// refusals.
	if m.intervals == 0 || m.stale == 0 || (!m.cfg.calm && (m.fulls == 0 || (m.refusals == 0 && m.cfg.kind != 3))) {
		t.Fatalf("the trace does not exercise intervals, full states, refusals and duplicates")
	}
	if m.echoes == 0 || (!m.cfg.calm && m.echoStray == 0) {
		t.Fatalf("the trace does not exercise echo messages, or none that reaches another replica than its addressee")
	}
	t.Logf("%d echo messages for %d changes (%d of them where the log no longer reached back), %d intervals stopped at an echo; %d echo messages refused, %d received again, %d delivered to another replica; %d bytes of messages",
		m.echoes, m.echoed, m.echoStates, m.upto, m.echoRefused, m.echoStale, m.echoStray, m.wireBytes)
	if m.cfg.kind == 3 {
		t.Logf("%d reports, %d calls forgot %d entries (%d of the calls while the replicas were still changing), %d calls were blocked by an entry that is not stable", len(m.reports), m.forgets, m.forgotten, m.during, m.blocked)
		t.Logf("%d of the blocked calls lacked a member's row, %d only held less than a member had reported", m.blockedRows, m.blockedOwn)
		if m.during == 0 || m.forgets == m.during || m.blockedRows == 0 || m.blockedOwn == 0 {
			t.Fatalf("the trace does not exercise forgetting and its refusal")
		}
	}
	if m.cfg.calm && m.intervals < 4*m.fulls {
		t.Fatalf("a calm trace is carried by full states: %d intervals, %d full states", m.intervals, m.fulls)
	}
}

// The guards of rwset_forget_delta are each needed: with one removed from
// the model, the history check of the same traces fails. This runs the
// model alone; it shows that the comparison in TestE2EStdlibCrdtSync would
// catch a forgetting that changes what a replica reads.
func TestE2EStdlibCrdtSyncForgetGuards(t *testing.T) {
	names := []string{"", "a member's own word ahead of this replica's vector", "a row that does not cover the dot", "forgetting without logging the delta"}
	for unsound := 1; unsound <= 3; unsound++ {
		t.Run(fmt.Sprint(unsound), func(t *testing.T) {
			caught := ""
			func() {
				defer func() {
					if r := recover(); r != nil {
						msg, ok := r.(crdtSyncUnsound)
						if !ok {
							panic(r)
						}
						caught = string(msg)
					}
				}()
				m := newCrdtSyncModel(crdtSyncConfig{replicas: 3, capacity: 12, logCap: 512, wire: 256, scratch: 12, kind: 3, calm: true})
				m.unsound = unsound
				crdtSyncTraceOf(t, "unsound", rand.New(rand.NewSource(int64(9700+unsound))), m, 800, 4, false)
			}()
			if caught == "" {
				t.Fatalf("allowing %s went unnoticed", names[unsound])
			}
			t.Logf("allowing %s: %s", names[unsound], caught)
		})
	}
}

// crdtSyncRelay is the traffic section 15.12 is for: a line of replicas,
// 0 - 1 - ... - n-1, each exchanging with its neighbors on the line only.
// In every round the two ends each add and remove elements, then every
// neighboring pair exchanges in both directions until both have
// acknowledged everything. Every change of an end crosses the line through
// the replicas between; without echoes each hop also returns it to the
// replica it came from.
func crdtSyncRelay(t *testing.T, cfg crdtSyncConfig, rounds, changes int) *crdtSyncModel {
	t.Helper()
	m := newCrdtSyncModel(cfg)
	n := cfg.replicas
	random := rand.New(rand.NewSource(9800))
	for round := 0; round < rounds; round++ {
		for _, r := range []int{0, n - 1} {
			for k := 0; k < changes; k++ {
				m.push(crdtOp{uint64(random.Intn(4) / 3), uint64(r), uint64(random.Intn(6)) + 1, 0})
			}
		}
		for quiet := false; !quiet; {
			quiet = true
			for i := 0; i < n; i++ {
				for _, j := range []int{i - 1, i + 1} {
					if j < 0 || j >= n || m.reps[i].acked[j] >= m.reps[i].next {
						continue
					}
					quiet = false
					m.push(crdtOp{5, uint64(i), uint64(cfg.wire)<<8 | uint64(j), crdtSyncAcked})
					before := len(m.acks)
					m.push(crdtOp{6, uint64(j), uint64(len(m.msgs) - 1), uint64(i)})
					if len(m.acks) == before {
						t.Fatalf("relay: replica %d did not take the message of replica %d", j, i)
					}
					m.push(crdtOp{7, uint64(i), uint64(len(m.acks) - 1), uint64(j)})
				}
			}
		}
		for r := 0; r < n; r++ {
			m.push(crdtOp{8, uint64(r), 0, 0})
		}
	}
	for r := 1; r < n; r++ {
		a, b := m.reps[0], m.reps[r]
		if fmt.Sprint(a.sorted(), a.vv) != fmt.Sprint(b.sorted(), b.vv) {
			t.Fatalf("relay: replicas 0 and %d differ:\n%v %v\n%v %v", r, a.sorted(), a.vv, b.sorted(), b.vv)
		}
	}
	return m
}

// What echoes save, as counts of the bytes and records the package writes
// (both runs are executed by the package, compiled, and must match the
// model byte for byte): the same changes at the two ends of a line of three
// and of five replicas, with echoes and without.
func TestE2EStdlibCrdtSyncRelay(t *testing.T) {
	for _, n := range []int{3, 5} {
		t.Run(fmt.Sprint(n), func(t *testing.T) {
			t.Parallel()
			cfg := crdtSyncConfig{replicas: n, capacity: 6 * n, logCap: 512, wire: 512, scratch: 6 * n, kind: 0, calm: true}
			with := crdtSyncRelay(t, cfg, 12, 6)
			cfg.noEcho = true
			without := crdtSyncRelay(t, cfg, 12, 6)
			for r := range with.reps {
				a, b := with.reps[r], without.reps[r]
				if fmt.Sprint(a.sorted(), a.vv) != fmt.Sprint(b.sorted(), b.vv) {
					t.Fatalf("replica %d ends differently with echoes:\n%v %v\n%v %v", r, a.sorted(), a.vv, b.sorted(), b.vv)
				}
			}
			t.Logf("line of %d, %d changes at the ends: %d bytes in %d messages carrying %d records with echoes (%d echo messages for %d changes); %d bytes in %d messages carrying %d records without",
				n, 2*12*6, with.wireBytes, len(with.msgs), with.records, with.echoes, with.echoed, without.wireBytes, len(without.msgs), without.records)
			if without.echoes != 0 || with.echoes == 0 || with.fulls != 0 || without.fulls != 0 {
				t.Fatalf("the relay does not run on intervals and echoes: %d and %d echo messages, %d and %d full states", with.echoes, without.echoes, with.fulls, without.fulls)
			}
			// Without echoes every record a middle replica relays returns
			// to its sender; with them none does, so the records sent are
			// those of the outward hops alone.
			if 2*with.records > without.records+2*12*6 || 3*with.wireBytes > 2*without.wireBytes {
				t.Fatalf("echoes saved too little: %d records and %d bytes with, %d and %d without", with.records, with.wireBytes, without.records, without.wireBytes)
			}
			crdtSyncRunCompiled(t, fmt.Sprintf("crdt_sync_relay%d", n), with)
			crdtSyncRunCompiled(t, fmt.Sprintf("crdt_sync_relay%d_plain", n), without)
		})
	}
}

// crdtSyncExchange: one message from i to j from the acknowledged counter,
// and its acknowledgement when j answers.
func (m *crdtSyncModel) exchange(i, j int) {
	m.push(crdtOp{5, uint64(i), uint64(m.cfg.wire)<<8 | uint64(j), crdtSyncAcked})
	before := len(m.acks)
	m.push(crdtOp{6, uint64(j), uint64(len(m.msgs) - 1), uint64(i)})
	if len(m.acks) != before {
		m.push(crdtOp{7, uint64(i), uint64(len(m.acks) - 1), uint64(j)})
	}
}

// settle: the neighbors on the line 0 - 1 - 2 exchange until every counter
// is acknowledged; it reports whether the three replicas are then equal.
func (m *crdtSyncModel) settle() bool {
	for quiet := false; !quiet; {
		quiet = true
		for _, pair := range [][2]int{{0, 1}, {1, 0}, {1, 2}, {2, 1}} {
			if p := m.reps[pair[0]]; p.acked[pair[1]] < p.next {
				quiet = false
				m.exchange(pair[0], pair[1])
			}
		}
	}
	a := m.reps[0]
	for _, b := range m.reps[1:] {
		if fmt.Sprint(a.sorted(), a.vv) != fmt.Sprint(b.sorted(), b.vv) {
			return false
		}
	}
	return true
}

// The two guards of an echo are each needed. On the line 0 - 1 - 2, where
// replica 1 relays, the model with one guard removed leaves a replica
// without a change for good, and the model as specified does not; the same
// two histories run compiled against the package.
//
//  1. An echo message is taken by a replica it is not addressed to:
//     replica 1's echo to replica 0, "my change 0 is yours", reaches
//     replica 2, which then acknowledges a change it never held.
//  2. A replica extends a neighbor's echo over changes it numbered in
//     between: replica 1 numbers a change of replica 0, one of replica 2
//     and another of replica 0, and tells replica 0 that all three are
//     its own.
func TestE2EStdlibCrdtSyncEchoGuards(t *testing.T) {
	cfg := crdtSyncConfig{replicas: 3, capacity: 9, logCap: 64, wire: 256, scratch: 9, kind: 0, calm: true}
	histories := []func(m *crdtSyncModel){
		nil,
		func(m *crdtSyncModel) {
			m.push(crdtOp{0, 0, 7, 0})
			m.exchange(0, 1)
			m.push(crdtOp{5, 1, uint64(cfg.wire) << 8, crdtSyncAcked})
			echo := len(m.msgs) - 1
			if len(m.msgs[echo]) < 2 || m.msgs[echo][1] != 16 {
				t.Fatalf("replica 1 answered replica 0 with % x, want an echo message", m.msgs[echo])
			}
			before := len(m.acks)
			m.push(crdtOp{6, 2, uint64(echo), 1})
			if len(m.acks) != before {
				m.push(crdtOp{7, 1, uint64(len(m.acks) - 1), 2})
			}
		},
		func(m *crdtSyncModel) {
			m.push(crdtOp{0, 0, 7, 0})
			m.exchange(0, 1)
			m.push(crdtOp{0, 2, 8, 0})
			m.exchange(2, 1)
			m.push(crdtOp{0, 0, 9, 0})
			m.exchange(0, 1)
		},
	}
	names := []string{"", "an echo message taken by a replica it is not addressed to", "an echo extended over changes numbered in between"}
	for unsound := 1; unsound <= 2; unsound++ {
		t.Run(fmt.Sprint(unsound), func(t *testing.T) {
			t.Parallel()
			broken := newCrdtSyncModel(cfg)
			broken.unsoundEcho = unsound
			histories[unsound](broken)
			if broken.settle() {
				t.Fatalf("allowing %s went unnoticed: the replicas agree", names[unsound])
			}
			sound := newCrdtSyncModel(cfg)
			histories[unsound](sound)
			if !sound.settle() {
				t.Fatalf("the replicas differ without the fault: %v %v %v", sound.reps[0].sorted(), sound.reps[1].sorted(), sound.reps[2].sorted())
			}
			t.Logf("allowing %s: replicas hold %d, %d and %d entries; as specified, %d each", names[unsound], len(broken.reps[0].entries), len(broken.reps[1].entries), len(broken.reps[2].entries), len(sound.reps[0].entries))
			crdtSyncRunCompiled(t, fmt.Sprintf("crdt_sync_echo_guard%d", unsound), sound)
		})
	}
}
