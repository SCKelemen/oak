package compiler

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"math/rand"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// Sequences under causal delta anti-entropy (the `seq_sync_*` functions of
// stdlib/crdt_sync.oak) against a Go model written from
// docs/spec/106-crdt.md section 15.10. The model keeps a sequence as a set
// of nodes (the Fugue model of e2e_stdlib_crdt_seq_test.go) with a vector,
// joins by definition, and keeps the log as a list of operations; it shares
// no code with the package. One Oak driver per trace executes local inserts
// and deletes, sends, deliveries (late, twice, out of order, to another
// replica than the addressee), acknowledgements, garbage collection,
// crashes and forged messages, and after every operation folds the result
// code, the message bytes and the replica's whole protocol state (nodes,
// vector, the document read through the index, log, counters) into a hash
// that must equal the model's. The driver also rebuilds the index from the
// nodes after every operation and requires the kept one to equal it. The
// driver runs compiled and interpreted.
//
// What the layer is for is checked by the model on the traces without
// forged messages: no delivery of a message is answered with an error (a replica that
// applies an interval under the causal condition never lacks a parent, a
// right origin or the target of a delete), and at quiescence the replicas
// hold the same nodes and read the same document.
//
// Every trace runs with echoes (section 15.12), as the dot-store traces of
// e2e_stdlib_crdt_sync_test.go do: the model keeps the echo per neighbor
// and writes and reads the sequence echo message (type 17). An echo message
// that reaches another replica than its addressee is refused there, and is
// the one delivery of an unforged message that is answered with an error.
// TestE2EStdlibCrdtSeqSyncRelay counts what echoes save on a line.

type crdtSeqSyncConfig struct {
	replicas, capacity, logCap, wire, scratch int
	// calm, noEcho: as for crdtSyncConfig.
	calm, noEcho bool
}

// crdtSeqSyncRec is one logged operation: an insert of `node` (not
// deleted), or a delete of node.id.
type crdtSeqSyncRec struct {
	seq    uint64
	insert bool
	node   crdtSeqNode
}

func (r crdtSeqSyncRec) slots() int {
	if r.insert {
		return 2
	}
	return 1
}

type crdtSeqSyncReplica struct {
	nodes       crdtSeqState
	vv          []uint64
	next, base  uint64
	recs        []crdtSeqSyncRec
	acked, seen []uint64
	// elo, ehi: the echo per neighbor, as for crdtSyncReplica.
	elo, ehi []uint64
}

type crdtSeqSyncModel struct {
	cfg    crdtSeqSyncConfig
	reps   []*crdtSeqSyncReplica
	msgs   [][]byte
	acks   [][]byte
	inj    []byte
	ops    []crdtOp
	expect []uint64
	lines  []string
	forged bool
	// Counters that show a trace exercised what it claims.
	fulls, intervals, refusals, cuts, drops, stale, partial, errors, inserted int
	// forgedCodes counts the results of the forged deliveries, by code.
	forgedCodes [7]int
	// forgedTree: states refused because their nodes are not a tree;
	// forgedPartial: intervals that ended at a refused operation.
	forgedTree, forgedPartial int
	// forgeries counts the forged messages, so that their kinds rotate.
	forgeries int
	// As for crdtSyncModel: echo messages written, the changes they stand
	// for, those refused, received again, delivered to another replica than
	// their addressee, written in place of a full state; intervals that
	// stop at an echo; the bytes of every message and the operations of
	// every deltas message written.
	echoes, echoed, echoRefused, echoStale, echoStray, echoStates, upto, wireBytes, records int
}

func newCrdtSeqSyncModel(cfg crdtSeqSyncConfig) *crdtSeqSyncModel {
	m := &crdtSeqSyncModel{cfg: cfg}
	for i := 0; i < cfg.replicas; i++ {
		m.reps = append(m.reps, &crdtSeqSyncReplica{
			nodes: crdtSeqState{},
			vv:    make([]uint64, cfg.replicas),
			acked: make([]uint64, cfg.replicas),
			seen:  make([]uint64, cfg.replicas),
			elo:   make([]uint64, cfg.replicas),
			ehi:   make([]uint64, cfg.replicas),
		})
	}
	return m
}

func (p *crdtSeqSyncReplica) slots() int {
	n := 0
	for _, r := range p.recs {
		n += r.slots()
	}
	return n
}

// record is section 15.10 with the log rule of 15.3: the operation gets the
// number `next`; a full log drops its oldest records, an operation larger
// than the log empties it.
func (m *crdtSeqSyncModel) record(p *crdtSeqSyncReplica, insert bool, node crdtSeqNode) {
	rec := crdtSeqSyncRec{seq: p.next, insert: insert, node: node}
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

// insert is Algorithm 1 of the Fugue paper, lines 21 to 29, as actor r.
func (m *crdtSeqSyncModel) insert(r int, position, value uint64) (code, id, parent uint64) {
	p := m.reps[r]
	s := p.nodes
	visible := s.visible()
	if p.vv[r] >= crdtDotSeqMax {
		return crdtOverflow, 0, 0
	}
	if position > uint64(len(visible)) {
		return crdtInvalid, 0, 0
	}
	if len(s) == m.cfg.capacity {
		return crdtFull, 0, 0
	}
	order := s.order()
	var leftOrigin, rightOrigin uint64
	next := 0
	if position > 0 {
		leftOrigin = visible[position-1]
		for i, o := range order {
			if o == leftOrigin {
				next = i + 1
			}
		}
	}
	if next < len(order) {
		rightOrigin = order[next]
	}
	_, right := s.children()
	id = crdtDot(r, p.vv[r]+1)
	node := &crdtSeqNode{id: id, value: value, right: rightOrigin}
	if len(right[leftOrigin]) == 0 {
		node.parent, node.rightChild = leftOrigin, true
	} else {
		node.parent = rightOrigin
	}
	s[id] = node
	p.vv[r]++
	m.inserted++
	m.record(p, true, *node)
	return crdtOk, id, node.parent
}

func (m *crdtSeqSyncModel) remove(r int, position uint64) (code, id uint64) {
	p := m.reps[r]
	visible := p.nodes.visible()
	if position >= uint64(len(visible)) {
		return crdtInvalid, 0
	}
	id = visible[position]
	p.nodes[id].deleted = true
	m.record(p, false, crdtSeqNode{id: id})
	return crdtOk, id
}

func crdtSeqSyncPutDot(b []byte, dot uint64) []byte {
	return binary.AppendUvarint(binary.AppendUvarint(b, dot>>48), dot&crdtDotSeqMax)
}

// crdtSeqSyncPutRec is one operation of section 15.10: head 0 a delete, 1 an
// insert of a left child, 2 of a right child without a right origin, 3 of a
// right child with one.
func crdtSeqSyncPutRec(b []byte, r crdtSeqSyncRec) []byte {
	if !r.insert {
		return crdtSeqSyncPutDot(append(b, 0), r.node.id)
	}
	head := byte(1)
	if r.node.rightChild {
		head = 2
		if r.node.right != 0 {
			head = 3
		}
	}
	b = crdtSeqSyncPutDot(crdtSeqSyncPutDot(append(b, head), r.node.id), r.node.parent)
	if head == 3 {
		b = crdtSeqSyncPutDot(b, r.node.right)
	}
	return binary.AppendUvarint(b, r.node.value)
}

func crdtSeqSyncEncodeDeltas(lo uint64, recs []crdtSeqSyncRec) []byte {
	b := binary.AppendUvarint([]byte{1, 13}, lo)
	b = binary.AppendUvarint(b, lo+uint64(len(recs)))
	for _, r := range recs {
		b = crdtSeqSyncPutRec(b, r)
	}
	return b
}

func (m *crdtSeqSyncModel) codecState(p *crdtSeqSyncReplica) crdtCodecState {
	st := crdtCodecState{kind: crdtCodecSeq, n: m.cfg.replicas, m: len(p.nodes)}
	st.words = append(st.words, p.vv...)
	for _, id := range p.nodes.sortedIDs() {
		node := p.nodes[id]
		st.words = append(st.words, node.id, node.parent, node.right, node.value, crdtSeqFlags(node))
	}
	return st
}

func (m *crdtSeqSyncModel) stateBytes(p *crdtSeqSyncReplica) []byte {
	return append(binary.AppendUvarint([]byte{1, 14}, p.next), crdtCodecEncode(m.codecState(p))...)
}

// send is sections 15.4 and 15.12 for a sequence. With `from` inside the
// echo of `peer` (and the echo this log's): the echo message for the rest
// of it. Otherwise nothing when the neighbor has everything; the full state
// when the log starts after `from`; or the operations from `from` on, up
// to the echo when `from` is below it, as many as fit after a header sized
// for where the interval could end.
func (m *crdtSeqSyncModel) send(r, peer int, from uint64, limit int) (code, hi, full uint64, wire []byte) {
	p := m.reps[r]
	lo, end := p.elo[peer], p.ehi[peer]
	if lo <= from && from < end && end <= p.next {
		wire = crdtSyncEncodeEcho(17, peer, from, end)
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
	var recs []crdtSeqSyncRec
	for _, rec := range p.recs {
		if rec.seq < from {
			continue
		}
		if rec.seq >= upto {
			break
		}
		size := len(crdtSeqSyncPutRec(nil, rec))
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
	wire = crdtSeqSyncEncodeDeltas(from, recs)
	m.wireBytes += len(wire)
	return crdtOk, from + uint64(len(recs)), 0, wire
}

// crdtSeqSyncNodeOK: the node is one a correct replica can have created
// (seq_node_ok, section 6.1): a real id; the parent and the right origin other nodes, and
// created earlier when by the node's actor; a left child has a parent that
// is also its right origin; a right child's right origin is nothing or
// another node than its parent.
func crdtSeqSyncNodeOK(n crdtSeqNode) bool {
	actor := n.id >> 48
	if n.id&crdtDotSeqMax == 0 || n.parent == n.id || n.right == n.id {
		return false
	}
	if (n.parent>>48 == actor && n.parent >= n.id) || (n.right>>48 == actor && n.right >= n.id) {
		return false
	}
	if n.rightChild {
		return n.right == 0 || n.right != n.parent
	}
	return n.parent != 0 && n.right == n.parent
}

type crdtSeqSyncWire struct {
	state  bool
	lo, hi uint64
	recs   []crdtSeqSyncRec
	st     crdtCodecState
}

// crdtSeqSyncParse accepts exactly the sequence deltas and state messages
// an encoder writes: it reads what the bytes spell, applies the rules of
// section 15.10, and requires the re-encoding to be the input.
func crdtSeqSyncParse(b []byte) (crdtSeqSyncWire, bool) {
	var w crdtSeqSyncWire
	if len(b) < 2 || b[0] != 1 {
		return w, false
	}
	rd := &crdtWireReader{b: b, at: 2}
	dot := func(root bool) (uint64, bool) {
		actor, seq := rd.uv(), rd.uv()
		if rd.bad || actor >= 65536 || seq > crdtDotSeqMax {
			return 0, false
		}
		if seq == 0 && !(root && actor == 0) {
			return 0, false
		}
		return actor<<48 | seq, true
	}
	switch b[1] {
	case 13:
		w.lo, w.hi = rd.uv(), rd.uv()
		if rd.bad || w.lo >= w.hi || w.hi > crdtSyncSeqMax {
			return w, false
		}
		for n := w.lo; n < w.hi; n++ {
			if rd.at >= len(b) {
				return w, false
			}
			head := rd.uv()
			if rd.bad || head > 3 {
				return w, false
			}
			rec := crdtSeqSyncRec{seq: n, insert: head != 0}
			var ok bool
			if rec.node.id, ok = dot(false); !ok {
				return w, false
			}
			if head != 0 {
				if rec.node.parent, ok = dot(head != 1); !ok {
					return w, false
				}
				rec.node.rightChild = head != 1
				switch head {
				case 1:
					rec.node.right = rec.node.parent
				case 3:
					if rec.node.right, ok = dot(false); !ok {
						return w, false
					}
				}
				rec.node.value = rd.uv()
				if rd.bad || !crdtSeqSyncNodeOK(rec.node) {
					return w, false
				}
			}
			w.recs = append(w.recs, rec)
		}
		return w, rd.at == len(b) && bytes.Equal(crdtSeqSyncEncodeDeltas(w.lo, w.recs), b)
	case 14:
		w.state = true
		w.hi = rd.uv()
		if rd.bad || w.hi == 0 || w.hi > crdtSyncSeqMax {
			return w, false
		}
		st, ok := crdtCodecDecode(crdtCodecSeq, b[rd.at:])
		w.st = st
		return w, ok
	}
	return w, false
}

// apply is seq_apply_insert or seq_apply_delete by definition: the code,
// and whether the state changed.
func (m *crdtSeqSyncModel) apply(p *crdtSeqSyncReplica, rec crdtSeqSyncRec) (code uint64, changed bool) {
	n := rec.node
	held, present := p.nodes[n.id]
	if !rec.insert {
		if !present {
			return crdtInvalid, false
		}
		if held.deleted {
			return crdtOk, false
		}
		held.deleted = true
		return crdtOk, true
	}
	if present {
		if held.parent != n.parent || held.right != n.right || held.value != n.value || held.rightChild != n.rightChild {
			return crdtInvalid, false
		}
		return crdtOk, false
	}
	if n.parent != 0 && p.nodes[n.parent] == nil {
		return crdtInvalid, false
	}
	if n.right != 0 && n.right != n.parent && p.nodes[n.right] == nil {
		return crdtInvalid, false
	}
	if len(p.nodes) == m.cfg.capacity {
		return crdtFull, false
	}
	copied := n
	p.nodes[n.id] = &copied
	if seq := n.id & crdtDotSeqMax; seq > p.vv[n.id>>48] {
		p.vv[n.id>>48] = seq
	}
	return crdtOk, true
}

// crdtSeqSyncTree: every node reaches the root through its parents.
func crdtSeqSyncTree(s crdtSeqState) bool {
	for id := range s {
		at := id
		for steps := 0; at != 0; steps++ {
			if steps > len(s) || s[at] == nil {
				return false
			}
			at = s[at].parent
		}
	}
	return true
}

// receiveEcho is section 15.12: an echo message addressed to this replica
// raises `seen` to its end, unless it starts after `seen`.
func (m *crdtSeqSyncModel) receiveEcho(r, from int, b []byte) (code uint64, refused bool) {
	p := m.reps[r]
	rd := &crdtWireReader{b: b, at: 2}
	to, lo, hi := rd.uv(), rd.uv(), rd.uv()
	if rd.bad || rd.at != len(b) || lo >= hi || hi > crdtSyncSeqMax || to > 1<<32-1 || !bytes.Equal(crdtSyncEncodeEcho(17, int(to), lo, hi), b) {
		return crdtInvalid, false
	}
	if to != uint64(r) {
		m.echoStray++
		return crdtInvalid, false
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

// receive is sections 15.10 and 15.12: an echo message, or a deltas or
// state message, after which what this replica numbered is the sender's
// echo.
func (m *crdtSeqSyncModel) receive(r, from int, b []byte) (code uint64, refused bool) {
	if len(b) >= 2 && b[0] == 1 && b[1] == 17 {
		return m.receiveEcho(r, from, b)
	}
	p := m.reps[r]
	before := p.next
	code, refused = m.receiveChanges(r, from, b)
	if code == crdtOk && p.next != before && !m.cfg.noEcho {
		if !(p.elo[from] < p.ehi[from] && p.ehi[from] == before) {
			p.elo[from] = before
		}
		p.ehi[from] = p.next
	}
	return code, refused
}

func (m *crdtSeqSyncModel) receiveChanges(r, from int, b []byte) (code uint64, refused bool) {
	p := m.reps[r]
	w, ok := crdtSeqSyncParse(b)
	if !ok {
		return crdtInvalid, false
	}
	n := uint64(m.cfg.replicas)
	for _, rec := range w.recs {
		if rec.node.id>>48 >= n || rec.node.parent>>48 >= n || rec.node.right>>48 >= n {
			return crdtActorOutOfRange, false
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
		other := crdtSeqState{}
		for i := 0; i < w.st.m; i++ {
			rec := w.st.record(i, 5)
			other[rec[0]] = &crdtSeqNode{id: rec[0], parent: rec[1], right: rec[2], value: rec[3], rightChild: rec[4]&1 != 0, deleted: rec[4]&2 != 0}
		}
		otherVV := w.st.vv()
		changed := false
		for id, o := range other {
			held, present := p.nodes[id]
			if !present {
				changed = true
				continue
			}
			if held.parent != o.parent || held.right != o.right || held.value != o.value || held.rightChild != o.rightChild {
				return crdtInvalid, false
			}
			changed = changed || (o.deleted && !held.deleted)
		}
		for i, v := range otherVV {
			changed = changed || v > p.vv[i]
		}
		if !changed {
			p.seen[from] = w.hi
			return crdtOk, false
		}
		joined := crdtSeqJoin(p.nodes, other)
		if len(joined) > m.cfg.capacity {
			return crdtFull, false
		}
		if !crdtSeqSyncTree(other) {
			m.forgedTree++
			return crdtInvalid, false
		}
		p.nodes = joined
		for i, v := range otherVV {
			if v > p.vv[i] {
				p.vv[i] = v
			}
		}
		p.seen[from] = w.hi
		// Numbered, not logged: the log is cut.
		if len(p.recs) != 0 {
			m.cuts++
		}
		p.recs = nil
		p.next++
		p.base = p.next
		return crdtOk, false
	}
	first := true
	for _, rec := range w.recs[seen-w.lo:] {
		code, changed := m.apply(p, rec)
		if code != crdtOk {
			if first {
				return code, false
			}
			m.forgedPartial++
			break
		}
		first = false
		if changed {
			m.record(p, rec.insert, rec.node)
		}
		p.seen[from]++
	}
	return crdtOk, false
}

func (m *crdtSeqSyncModel) ack(r, peer int, b []byte) (code, acked, refused uint64) {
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

func (m *crdtSeqSyncModel) collect(r int) {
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

// words is the replica's protocol state as the driver folds it.
func (m *crdtSeqSyncModel) words(r int, code, q1, q2 uint64) []uint64 {
	p := m.reps[r]
	words := []uint64{code, q1, q2, uint64(len(p.nodes))}
	for _, id := range p.nodes.sortedIDs() {
		node := p.nodes[id]
		words = append(words, node.id, node.parent, node.right, node.value, crdtSeqFlags(node))
	}
	words = append(words, p.vv...)
	visible := p.nodes.visible()
	words = append(words, uint64(len(visible)))
	for _, id := range visible {
		words = append(words, p.nodes[id].value)
	}
	words = append(words, p.next, p.base, uint64(p.slots()))
	for _, rec := range p.recs {
		if rec.insert {
			words = append(words, rec.seq|crdtSyncLive, rec.node.value, rec.node.id, rec.seq, rec.node.parent, rec.node.right)
		} else {
			words = append(words, rec.seq, 0, rec.node.id)
		}
	}
	words = append(words, p.acked...)
	words = append(words, p.seen...)
	words = append(words, p.elo...)
	return append(words, p.ehi...)
}

// The operations of a trace, as the driver decodes them:
//
//	0     r inserts value y at visible position x
//	1     r deletes the element at visible position x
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
func (m *crdtSeqSyncModel) push(o crdtOp) {
	r := int(o.r)
	p := m.reps[r]
	h := uint64(14695981039346656037)
	var code, q1, q2 uint64
	switch o.op {
	case 0:
		code, q1, q2 = m.insert(r, o.x, o.y)
	case 1:
		code, q1 = m.remove(r, o.x)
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
		if o.op == 10 {
			m.forgedCodes[code]++
		}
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
		} else if o.op == 10 || (len(wire) != 0 && !(wire[1] == 17 && bytes.Equal(wire, m.msgs[o.x]) && wire[2] != byte(r))) {
			// A send that wrote nothing leaves an empty message, which is
			// no message: its delivery is refused and is not counted. Nor
			// is an echo message delivered to another replica than its
			// addressee (the addressee is one byte: fewer than 128
			// replicas).
			m.errors++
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
	}
	words := m.words(r, code, q1, q2)
	for _, w := range words {
		h = crdtSyncFold(h, w)
	}
	m.ops = append(m.ops, o)
	m.expect = append(m.expect, h)
	m.lines = append(m.lines, crdtLine(words))
}

// forge writes a well-formed message for replica `to` as coming from
// `from`, starting where `to` is, that a correct sender could not have
// sent: an operation whose parent or target `to` does not hold, a node
// that disagrees with the one held, a state whose nodes are not a tree or
// that disagrees with the state; or, to show the forged path also applies,
// a new node under a node `to` holds.
func (m *crdtSeqSyncModel) forge(random *rand.Rand, to, from, kind int) []byte {
	p := m.reps[to]
	seen := p.seen[from]
	ids := p.nodes.sortedIDs()
	fresh := crdtDot(from, p.vv[from]+1+uint64(random.Intn(3)))
	stranger := crdtDot((from+1)%m.cfg.replicas, 1<<40+uint64(random.Intn(1000)))
	var held uint64
	if len(ids) != 0 {
		held = ids[random.Intn(len(ids))]
	}
	insert := func(node crdtSeqNode) crdtSeqSyncRec { return crdtSeqSyncRec{insert: true, node: node} }
	child := insert(crdtSeqNode{id: fresh, parent: held, value: uint64('A' + random.Intn(26)), rightChild: true})
	switch kind {
	case 0:
		// A new node under a held node (or the root): applied.
		return crdtSeqSyncEncodeDeltas(seen, []crdtSeqSyncRec{child})
	case 1:
		// The parent is absent.
		return crdtSeqSyncEncodeDeltas(seen, []crdtSeqSyncRec{insert(crdtSeqNode{id: fresh, parent: stranger, value: 1, rightChild: true})})
	case 2:
		// The right origin is absent.
		return crdtSeqSyncEncodeDeltas(seen, []crdtSeqSyncRec{insert(crdtSeqNode{id: fresh, parent: held, right: stranger, value: 1, rightChild: true})})
	case 3:
		// A held node with another value.
		if held != 0 {
			node := *p.nodes[held]
			node.deleted = false
			node.value++
			return crdtSeqSyncEncodeDeltas(seen, []crdtSeqSyncRec{insert(node)})
		}
	case 4:
		// A new node, then a delete of an absent node: the first is
		// applied and the call ends there.
		return crdtSeqSyncEncodeDeltas(seen, []crdtSeqSyncRec{child, {node: crdtSeqNode{id: stranger}}})
	case 5:
		// A state of two nodes that are each other's parent.
		a, b := crdtDot(0, 1<<30+uint64(random.Intn(1000))), crdtDot(1, 1<<30+uint64(random.Intn(1000)))
		st := crdtCodecState{kind: crdtCodecSeq, n: m.cfg.replicas, m: 2}
		st.words = make([]uint64, m.cfg.replicas)
		st.words[0], st.words[1] = a&crdtDotSeqMax, b&crdtDotSeqMax
		st.words = append(st.words, a, b, 0, 1, 1, b, a, 0, 2, 1)
		return append(binary.AppendUvarint([]byte{1, 14}, seen+1), crdtCodecEncode(st)...)
	}
	// The state of `to` with one value changed (or, when it is empty, as it
	// is: a duplicate).
	st := m.codecState(p)
	if st.m != 0 {
		st.record(random.Intn(st.m), 5)[3] ^= 1
	}
	return append(binary.AppendUvarint([]byte{1, 14}, seen+1), crdtCodecEncode(st)...)
}

func crdtSeqSyncDescribe(o crdtOp) string {
	names := []string{"insert", "delete", "", "", "", "send", "receive", "ack", "collect", "crash", "receive forged"}
	return fmt.Sprintf("%s r=%d x=%d y=%d", names[o.op], o.r, o.x, o.y)
}

// crdtSeqSyncTrace generates a trace and runs the model alongside. `forge`
// adds forged messages (mutations of real ones, and well-formed messages no
// correct sender writes). A trace inserts at most `capacity` nodes in all,
// so that no replica is full unless a forged message filled it; without forged messages the model requires every
// delivery to succeed and the replicas to be equal at quiescence.
func crdtSeqSyncTrace(t *testing.T, name string, random *rand.Rand, cfg crdtSeqSyncConfig, length int, forge bool) *crdtSeqSyncModel {
	t.Helper()
	m := newCrdtSeqSyncModel(cfg)
	m.forged = forge
	n := cfg.replicas
	replica := func() int { return random.Intn(n) }
	other := func(r int) int { return (r + 1 + random.Intn(n-1)) % n }
	msgFrom := []int{}
	msgTo := []int{}
	ackFrom := []int{}
	ackTo := []int{}
	strays := 0
	push := func(o crdtOp) {
		before := len(m.acks)
		m.push(o)
		if o.op == 5 {
			msgFrom = append(msgFrom, int(o.r))
			msgTo = append(msgTo, int(o.x&255))
			// An echo message is true of its addressee only: every other
			// one also reaches a replica that is neither end of it, which
			// must refuse it.
			if id := len(m.msgs) - 1; n > 2 && !cfg.calm && len(m.msgs[id]) > 1 && m.msgs[id][1] == 17 {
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
	}
	mutation := func(r int) crdtOp {
		visible := len(m.reps[r].nodes.visible())
		// A forged trace leaves room for the nodes forged messages add.
		limit := cfg.capacity
		if forge {
			limit -= 16
		}
		room := m.inserted < limit
		if room && (visible == 0 || random.Intn(4) != 0) {
			position := random.Intn(visible + 1)
			// Mostly typing: after the last insert position.
			if visible != 0 && random.Intn(3) != 0 {
				position = visible
			}
			return crdtOp{0, uint64(r), uint64(position), uint64('a' + random.Intn(26))}
		}
		// Now and then a position that is not there.
		return crdtOp{1, uint64(r), uint64(random.Intn(visible + 1 + random.Intn(2))), 0}
	}
	recent := func(count int) int {
		if count > 6 && random.Intn(4) != 0 {
			return count - 1 - random.Intn(6)
		}
		return random.Intn(count)
	}
	for len(m.ops) < length {
		r := replica()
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
		case p < 93:
			push(crdtOp{8, uint64(r), 0, 0})
		case p < 95:
			if cfg.calm {
				push(crdtOp{8, uint64(r), 0, 0})
			} else {
				push(crdtOp{9, uint64(r), uint64(random.Intn(2)), 0})
			}
		default:
			if forge && len(m.msgs) != 0 {
				id := recent(len(m.msgs))
				to, from := msgTo[id], msgFrom[id]
				wire := crdtSyncMutate(random, m.msgs[id])
				// Every other forged message is a well-formed one, the
				// kinds in rotation.
				m.forgeries++
				if m.forgeries%2 == 0 {
					wire = m.forge(random, to, from, m.forgeries/2%7)
				}
				at := len(m.inj)
				if at+len(wire) < 1<<16 && len(wire) < 1<<16 {
					m.inj = append(m.inj, wire...)
					push(crdtOp{10, uint64(to), uint64(at)<<16 | uint64(len(wire)), uint64(from)})
				}
			}
		}
	}
	// Quiescence: no more mutations, every pair exchanges until every
	// replica has acknowledged everything.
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
	if !forge {
		if m.errors != 0 {
			t.Fatalf("%s: %d deliveries were answered with an error", name, m.errors)
		}
		a := m.reps[0]
		for r := 1; r < n; r++ {
			b := m.reps[r]
			if fmt.Sprint(m.codecState(a).words) != fmt.Sprint(m.codecState(b).words) || a.nodes.text() != b.nodes.text() {
				t.Fatalf("%s: replicas 0 and %d differ at quiescence:\n%q\n%q", name, r, a.nodes.text(), b.nodes.text())
			}
		}
	}
	return m
}

const crdtSeqSyncDriver = `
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

// word folds one word of the state and, when 'show' is set, prints it.
word: (show: Bool, h: u64, w: u64): u64 {
  show ? { emit(w) }
  fold(h, w)
}

// digest folds the operation's result and the replica's whole protocol
// state, in the order of the model's 'words'.
digest: (show: Bool, start: u64, code: u64, q1: u64, q2: u64, n: []crdt.SeqNode, vv: []u64, out: []u64, log: crdt.SyncLog, s: []crdt.SyncSlot, ak: []u64, sn: []u64, el: []u64, eh: []u64): u64 {
  h: u64 = word(show, word(show, word(show, word(show, start, code), q1), q2), u64(len(n)))
  i: u32 = 0
  while i < len(n) {
    h = word(show, word(show, word(show, word(show, word(show, h, n[i].id), n[i].parent), n[i].right), n[i].value), n[i].flags)
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(vv) {
    h = word(show, h, vv[i])
    i = i + u32(1)
  }
  h = word(show, h, u64(len(out)))
  i = u32(0)
  while i < len(out) {
    h = word(show, h, out[i])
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

// same_index: the index 'a' rebuilt from 'c' nodes equals the kept index
// 'b': the header, the three columns, and the block counts.
same_index: (a: []u32, b: []u32, c: u32, cap: u32): Bool {
  ok: Bool = a[0] == b[0] && a[1] == b[1] && b[0] == c
  i: u32 = 0
  while ok && i < c {
    ok = a[u32(1) + cap - i] == b[u32(1) + cap - i] && a[u32(1) + u32(2) * cap - i] == b[u32(1) + u32(2) * cap - i] && a[u32(1) + u32(3) * cap - i] == b[u32(1) + u32(3) * cap - i]
    i = i + u32(1)
  }
  i = u32(0)
  while ok && i * u32(256) < c {
    ok = a[u32(2) + u32(3) * cap + i] == b[u32(2) + u32(3) * cap + i]
    i = i + u32(1)
  }
  ok
}

run: (): u32 {
  nod: [$RCAP]crdt.SeqNode
  cnt: [$R]u32
  vvs: [$RR]u64
  idx: [$RIW]u32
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
  nm: u32 = 0
  na: u32 = 0
  gn: [$G]crdt.SeqNode
  gv: [$R]u64
  sw: [$SW]u32
  ci: [$IW]u32
  out: [$CAP]u64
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
    ib: u32 = r * u32($IW)
    lb: u32 = r * u32($L)
    c: u32 = cnt[r]
    log: crdt.SyncLog = crdt.SyncLog { next: lnext[r], base: lbase[r], slots: lslots[r] }
    code: u64 = 0
    q1: u64 = 0
    q2: u64 = 0
    h: u64 = u64(14695981039346656037)
    op == u64(0) ? {
      crdt.seq_insert(span(&nod)[eb:eb + u32($CAP)], c, span(&vvs)[vb:vb + u32($R)], span(&idx)[ib:ib + u32($IW)], r, u32_trunc_u64(x), y) ?
        | .Err(e) => { code = err_code(e) }
        | .Ok(node) => {
          c = c + u32(1)
          q1 = node.id
          q2 = node.parent
          crdt.seq_sync_record_insert(span(&logs)[lb:lb + u32($L)], log, node) ?
            | .Err(e) => { code = err_code(e) + u64(100) }
            | .Ok(v) => { log = v }
        }
    }
    op == u64(1) ? {
      crdt.seq_delete(span(&nod)[eb:eb + u32($CAP)], c, span(&idx)[ib:ib + u32($IW)], u32_trunc_u64(x)) ?
        | .Err(e) => { code = err_code(e) }
        | .Ok(id) => {
          q1 = id
          crdt.seq_sync_record_delete(span(&logs)[lb:lb + u32($L)], log, id) ?
            | .Err(e) => { code = err_code(e) + u64(100) }
            | .Ok(v) => { log = v }
        }
    }
    op == u64(5) ? {
      peer: u32 = u32_trunc_u64(x & u64(255))
      room: u32 = u32_trunc_u64(x >> u64(8))
      from: u64 = y == NONE ? acked[vb + peer] | y
      mb: u32 = nm * u32($W)
      crdt.seq_sync_send(span(&msgs)[mb:mb + room], view(&logs)[lb:lb + log.slots], log, peer, from, crdt.SyncEcho { lo: elo[vb + peer], hi: ehi[vb + peer] }, view(&nod)[eb:eb + c], view(&vvs)[vb:vb + u32($R)]) ?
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
      res: Result[crdt.SyncReceipt, crdt.Error] = op == u64(6) ? crdt.seq_sync_receive(span(&nod)[eb:eb + u32($CAP)], c, span(&vvs)[vb:vb + u32($R)], span(&idx)[ib:ib + u32($IW)], span(&logs)[lb:lb + u32($L)], log, r, seen[vb + from], view(&msgs)[off:off + n], span(&gn), span(&gv), span(&sw)) | crdt.seq_sync_receive(span(&nod)[eb:eb + u32($CAP)], c, span(&vvs)[vb:vb + u32($R)], span(&idx)[ib:ib + u32($IW)], span(&logs)[lb:lb + u32($L)], log, r, seen[vb + from], view(&inj)[off:off + n], span(&gn), span(&gv), span(&sw))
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
    }
    cnt[r] = c
    lnext[r] = log.next
    lbase[r] = log.base
    lslots[r] = log.slots
    // The document, read through the kept index; and the kept index against
    // one rebuilt from the nodes. A failure of either shows in the code.
    shown: u32 = 0
    crdt.seq_read(view(&nod)[eb:eb + c], view(&idx)[ib:ib + u32($IW)], span(&out)) ?
      | .Err(e) => { code = code + u64(1000) }
      | .Ok(v) => { shown = v }
    crdt.seq_index(view(&nod)[eb:eb + c], span(&ci), span(&sw)) ?
      | .Err(e) => { code = code + u64(3000) }
      | .Ok(v) => { !same_index(view(&ci), view(&idx)[ib:ib + u32($IW)], c, u32($CAP)) ? { code = code + u64(2000) } }
    sum: u64 = digest(false, h, code, q1, q2, view(&nod)[eb:eb + c], view(&vvs)[vb:vb + u32($R)], view(&out)[u32(0):shown], log, view(&logs)[lb:lb + log.slots], view(&acked)[vb:vb + u32($R)], view(&seen)[vb:vb + u32($R)], view(&elo)[vb:vb + u32($R)], view(&ehi)[vb:vb + u32($R)])
    sum != expect[t] ? {
      shown2: u64 = digest(true, h, code, q1, q2, view(&nod)[eb:eb + c], view(&vvs)[vb:vb + u32($R)], view(&out)[u32(0):shown], log, view(&logs)[lb:lb + log.slots], view(&acked)[vb:vb + u32($R)], view(&seen)[vb:vb + u32($R)], view(&elo)[vb:vb + u32($R)], view(&ehi)[vb:vb + u32($R)])
      newline()
      failed = t + u32(1)
    }
    t = t + u32(1)
  }
  failed
}
`

func crdtSeqSyncProgram(prelude string, m *crdtSeqSyncModel) string {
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
	messages, acks := len(m.msgs)+1, len(m.acks)+1
	words := 4*cfg.capacity + 2
	r := strings.NewReplacer(
		"$ECHO", fmt.Sprint(!cfg.noEcho),
		"$RCAP", fmt.Sprint(cfg.replicas*cfg.capacity),
		"$RIW", fmt.Sprint(cfg.replicas*words),
		"$RR", fmt.Sprint(cfg.replicas*cfg.replicas),
		"$RL", fmt.Sprint(cfg.replicas*cfg.logCap),
		"$MW", fmt.Sprint(messages*cfg.wire),
		"$AW", fmt.Sprint(acks*16),
		"$CAP", fmt.Sprint(cfg.capacity),
		"$IW", fmt.Sprint(words),
		"$SW", fmt.Sprint(6*cfg.capacity+2),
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
	return prelude + r.Replace(crdtSeqSyncDriver)
}

func crdtSeqSyncFail(t *testing.T, name string, m *crdtSeqSyncModel, failed int, stdout string) {
	t.Helper()
	if failed < 1 || failed > len(m.ops) {
		t.Fatalf("%s: the driver reported operation %d of %d\n%s", name, failed, len(m.ops), tailLines(stdout, 3))
	}
	t.Fatalf("%s: operation %d (%s)\n got  %s\n want %s", name, failed-1, crdtSeqSyncDescribe(m.ops[failed-1]), tailLines(stdout, 1), m.lines[failed-1])
}

func crdtSeqSyncRunCompiled(t *testing.T, name string, m *crdtSeqSyncModel) {
	t.Helper()
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/" + name + "\noak 0.1.0\n",
		"main.oak": crdtSeqSyncProgram(crdtSyncPreludeCompiled, m),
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
		crdtSeqSyncFail(t, name, m, failed, strings.Join(lines[:len(lines)-1], "\n"))
	}
}

func crdtSeqSyncRunInterpreted(t *testing.T, name string, m *crdtSeqSyncModel) {
	t.Helper()
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/" + name + "\noak 0.1.0\n",
		"main.oak": crdtSeqSyncProgram(crdtSyncPreludeInterpreted, m),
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
		crdtSeqSyncFail(t, name, m, int(integer.Value), "")
	}
}

func TestE2EStdlibCrdtSeqSync(t *testing.T) {
	type trace struct {
		name   string
		cfg    crdtSeqSyncConfig
		length int
		forge  bool
	}
	// Without forged messages a trace inserts at most `capacity` nodes, so
	// no replica is ever full and a full state always fits the wire.
	traces := []trace{
		{"seq2", crdtSeqSyncConfig{replicas: 2, capacity: 96, logCap: 24, wire: 768, scratch: 96}, 450, false},
		{"seq3", crdtSeqSyncConfig{replicas: 3, capacity: 112, logCap: 32, wire: 768, scratch: 112}, 600, false},
		{"seq3_calm", crdtSeqSyncConfig{replicas: 3, capacity: 144, logCap: 512, wire: 768, scratch: 144, calm: true}, 700, false},
		{"seq4_smalllog", crdtSeqSyncConfig{replicas: 4, capacity: 112, logCap: 5, wire: 768, scratch: 112}, 600, false},
		{"seq3_tinylog", crdtSeqSyncConfig{replicas: 3, capacity: 96, logCap: 1, wire: 768, scratch: 96}, 400, false},
		{"seq3_forged", crdtSeqSyncConfig{replicas: 3, capacity: 56, logCap: 16, wire: 512, scratch: 56}, 900, true},
		{"seq2_forged", crdtSeqSyncConfig{replicas: 2, capacity: 48, logCap: 12, wire: 512, scratch: 48}, 900, true},
	}
	for i, tr := range traces {
		t.Run("compiled_"+tr.name, func(t *testing.T) {
			t.Parallel()
			m := crdtSeqSyncTrace(t, tr.name, rand.New(rand.NewSource(int64(9720+i))), tr.cfg, tr.length, tr.forge)
			crdtSeqSyncLog(t, m)
			crdtSeqSyncRunCompiled(t, "crdt_seq_sync_"+tr.name, m)
		})
		t.Run("interpreted_"+tr.name, func(t *testing.T) {
			t.Parallel()
			m := crdtSeqSyncTrace(t, tr.name, rand.New(rand.NewSource(int64(9820+i))), tr.cfg, tr.length/8, tr.forge)
			crdtSeqSyncRunInterpreted(t, "crdt_seq_sync_"+tr.name+"_interpreted", m)
		})
	}
}

// crdtSeqSyncLog reports what a trace exercised and requires the compiled
// traces to cover the protocol's branches.
func crdtSeqSyncLog(t *testing.T, m *crdtSeqSyncModel) {
	t.Helper()
	t.Logf("%d operations, %d inserts, %d messages (%d intervals, %d of them prefixes, %d full states), %d refused, %d duplicates, %d log cuts, %d records dropped by a full log, %d deliveries answered with an error",
		len(m.ops), m.inserted, len(m.msgs), m.intervals, m.partial, m.fulls, m.refusals, m.stale, m.cuts, m.drops, m.errors)
	// A log of one slot holds a delete and no insert: such a trace is
	// carried by full states and need not show an interval or a refusal.
	tiny := m.cfg.logCap < 2
	if m.stale == 0 || (!m.cfg.calm && (m.fulls == 0 || (!tiny && m.refusals == 0))) || (!tiny && m.intervals == 0) {
		t.Fatalf("the trace does not exercise intervals, full states, refusals and duplicates")
	}
	if m.cfg.calm && m.intervals < 4*m.fulls {
		t.Fatalf("a calm trace is carried by full states: %d intervals, %d full states", m.intervals, m.fulls)
	}
	t.Logf("%d echo messages for %d changes (%d of them where the log no longer reached back), %d intervals stopped at an echo; %d echo messages refused, %d received again, %d delivered to another replica; %d bytes of messages",
		m.echoes, m.echoed, m.echoStates, m.upto, m.echoRefused, m.echoStale, m.echoStray, m.wireBytes)
	if m.echoes == 0 || (!m.cfg.calm && m.cfg.replicas > 2 && m.echoStray == 0) {
		t.Fatalf("the trace does not exercise echo messages, or none that reaches another replica than its addressee")
	}
	if m.forged {
		t.Logf("forged deliveries by result: %d applied or refused as a gap or a duplicate, %d ShapeMismatch, %d ActorOutOfRange, %d Full, %d Invalid",
			m.forgedCodes[crdtOk], m.forgedCodes[crdtShapeMismatch], m.forgedCodes[crdtActorOutOfRange], m.forgedCodes[crdtFull], m.forgedCodes[crdtInvalid])
		if m.forgedCodes[crdtOk] == 0 || m.forgedCodes[crdtInvalid] == 0 || m.forgedTree == 0 || m.forgedPartial == 0 {
			t.Fatalf("a forged trace has no forged message accepted, none refused as invalid, no state refused for a cycle (%d), or no interval cut short by a refused operation (%d)", m.forgedTree, m.forgedPartial)
		}
	}
}

// crdtSeqSyncRelay: a line of replicas, each exchanging with its neighbors
// on the line only. In every round the two ends each type at the end of
// what they read (and now and then delete their first character), then
// every neighboring pair exchanges in both directions until both have
// acknowledged everything. Every operation of an end crosses the line
// through the replicas between; without echoes each hop also returns it to
// the replica it came from.
func crdtSeqSyncRelay(t *testing.T, cfg crdtSeqSyncConfig, rounds, changes int) *crdtSeqSyncModel {
	t.Helper()
	m := newCrdtSeqSyncModel(cfg)
	n := cfg.replicas
	for round := 0; round < rounds; round++ {
		for _, r := range []int{0, n - 1} {
			for k := 0; k < changes; k++ {
				visible := len(m.reps[r].nodes.visible())
				if k == changes-1 && round%3 == 2 && visible != 0 {
					m.push(crdtOp{1, uint64(r), 0, 0})
					continue
				}
				m.push(crdtOp{0, uint64(r), uint64(visible), uint64(97 + (round*changes+k)%26)})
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
	a := m.reps[0]
	for r := 1; r < n; r++ {
		b := m.reps[r]
		if fmt.Sprint(m.codecState(a).words) != fmt.Sprint(m.codecState(b).words) || a.nodes.text() != b.nodes.text() {
			t.Fatalf("relay: replicas 0 and %d differ:\n%q\n%q", r, a.nodes.text(), b.nodes.text())
		}
	}
	return m
}

// What echoes save for sequences, as counts of the bytes and operations
// the package writes (both runs are executed by the package, compiled, and
// must match the model byte for byte): the same typing at the two ends of
// a line of three and of five replicas, with echoes and without.
func TestE2EStdlibCrdtSeqSyncRelay(t *testing.T) {
	for _, n := range []int{3, 5} {
		t.Run(fmt.Sprint(n), func(t *testing.T) {
			t.Parallel()
			const rounds, changes = 8, 6
			cfg := crdtSeqSyncConfig{replicas: n, capacity: 112, logCap: 512, wire: 768, scratch: 112, calm: true}
			with := crdtSeqSyncRelay(t, cfg, rounds, changes)
			cfg.noEcho = true
			without := crdtSeqSyncRelay(t, cfg, rounds, changes)
			if with.reps[0].nodes.text() != without.reps[0].nodes.text() || fmt.Sprint(with.codecState(with.reps[0]).words) != fmt.Sprint(without.codecState(without.reps[0]).words) {
				t.Fatalf("the document ends differently with echoes: %q, %q", with.reps[0].nodes.text(), without.reps[0].nodes.text())
			}
			t.Logf("line of %d, %d operations at the ends: %d bytes in %d messages carrying %d operations with echoes (%d echo messages for %d changes); %d bytes in %d messages carrying %d operations without",
				n, 2*rounds*changes, with.wireBytes, len(with.msgs), with.records, with.echoes, with.echoed, without.wireBytes, len(without.msgs), without.records)
			if without.echoes != 0 || with.echoes == 0 || with.fulls != 0 || without.fulls != 0 || with.errors != 0 || without.errors != 0 {
				t.Fatalf("the relay does not run on intervals and echoes: %d and %d echo messages, %d and %d full states, %d and %d errors", with.echoes, without.echoes, with.fulls, without.fulls, with.errors, without.errors)
			}
			// With echoes the operations sent are those of the outward
			// hops alone: each operation crosses each of the n - 1 links
			// at most once (a delete both ends made is relayed once).
			// Without them every relayed operation also returns.
			if with.records > (n-1)*2*rounds*changes || 2*with.records > without.records+2*rounds*changes || 3*with.wireBytes > 2*without.wireBytes {
				t.Fatalf("echoes saved too little: %d operations and %d bytes with, %d and %d without", with.records, with.wireBytes, without.records, without.wireBytes)
			}
			crdtSeqSyncRunCompiled(t, fmt.Sprintf("crdt_seq_sync_relay%d", n), with)
			crdtSeqSyncRunCompiled(t, fmt.Sprintf("crdt_seq_sync_relay%d_plain", n), without)
		})
	}
}
