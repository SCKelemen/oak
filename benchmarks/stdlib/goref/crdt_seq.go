package main

import (
	"slices"
	"sort"
)

// Go twin of the sequence workloads (bridge_crdt.c, "sequence"): a
// straightforward implementation of the layout of stdlib/crdt_seq.oak.
// The state is a slice of nodes sorted by id and a version vector; the
// index is the document order as node indexes with a deleted bit, the two
// depth columns, and visible counts per block of 256 slots. Inserts shift
// with slices.Insert; the merge is the two-pointer union; the index is
// rebuilt by the same threaded walk. Only what the workloads use is here:
// local inserts and deletes, the merge, the rebuild and the read.

const (
	crdtSeqRight   = uint64(1)
	crdtSeqDeleted = uint64(2)
	crdtSeqBlock   = 256
	crdtSeqGone    = uint32(1) << 31
	crdtSeqSlot    = crdtSeqGone - 1
	crdtSeqNone    = ^uint32(0)
)

type crdtSeqNode struct{ id, parent, right, value, flags uint64 }

type crdtSeq struct {
	nodes          []crdtSeqNode
	vv             []uint64
	order          []uint32
	rdepth, ldepth []uint32
	ranks          []uint32
	shown          int
}

func newCrdtSeq(capacity int) *crdtSeq {
	return &crdtSeq{
		nodes:  make([]crdtSeqNode, 0, capacity),
		vv:     make([]uint64, crdtActors),
		order:  make([]uint32, 0, capacity),
		rdepth: make([]uint32, 0, capacity),
		ldepth: make([]uint32, 0, capacity),
		ranks:  make([]uint32, 0, capacity/crdtSeqBlock+1),
	}
}

func (s *crdtSeq) reset() {
	s.nodes, s.order, s.rdepth, s.ldepth, s.ranks, s.shown = s.nodes[:0], s.order[:0], s.rdepth[:0], s.ldepth[:0], s.ranks[:0], 0
	clear(s.vv)
}

func (s *crdtSeq) copyFrom(o *crdtSeq) {
	s.nodes = append(s.nodes[:0], o.nodes...)
	s.order = append(s.order[:0], o.order...)
	s.rdepth = append(s.rdepth[:0], o.rdepth...)
	s.ldepth = append(s.ldepth[:0], o.ldepth...)
	s.ranks = append(s.ranks[:0], o.ranks...)
	copy(s.vv, o.vv)
	s.shown = o.shown
}

// locate is the order slot of the visible element of rank `position`.
func (s *crdtSeq) locate(position int) int {
	if position < s.shown/2 {
		skip, b := uint32(position), 0
		for s.ranks[b] <= skip {
			skip -= s.ranks[b]
			b++
		}
		q := b * crdtSeqBlock
		for {
			if s.order[q]&crdtSeqGone == 0 {
				if skip == 0 {
					return q
				}
				skip--
			}
			q++
		}
	}
	back, b := uint32(s.shown-position), (len(s.order)-1)/crdtSeqBlock
	for s.ranks[b] < back {
		back -= s.ranks[b]
		b--
	}
	q := min((b+1)*crdtSeqBlock, len(s.order)) - 1
	for {
		if s.order[q]&crdtSeqGone == 0 {
			if back == 1 {
				return q
			}
			back--
		}
		q--
	}
}

// place inserts the node into the sorted nodes and into order slot k.
func (s *crdtSeq) place(k int, node crdtSeqNode, r, l uint32) {
	count := len(s.nodes)
	at := count
	if count != 0 && s.nodes[count-1].id > node.id {
		at = sort.Search(count, func(i int) bool { return s.nodes[i].id >= node.id })
	}
	s.nodes = slices.Insert(s.nodes, at, node)
	if at < count {
		for i, slot := range s.order {
			if slot&crdtSeqSlot >= uint32(at) {
				s.order[i] = slot + 1
			}
		}
	}
	s.order = slices.Insert(s.order, k, uint32(at))
	s.rdepth = slices.Insert(s.rdepth, k, r)
	s.ldepth = slices.Insert(s.ldepth, k, l)
	if count%crdtSeqBlock == 0 {
		s.ranks = append(s.ranks, 0)
	}
	for j := (k/crdtSeqBlock + 1) * crdtSeqBlock; j <= count; j += crdtSeqBlock {
		if s.order[j]&crdtSeqGone == 0 {
			s.ranks[j/crdtSeqBlock-1]--
			s.ranks[j/crdtSeqBlock]++
		}
	}
	s.ranks[k/crdtSeqBlock]++
	s.shown++
}

// insert is the Fugue rule: a right child of the left neighbor when it has
// no right child, otherwise a left child of the next node.
func (s *crdtSeq) insert(actor uint64, position int, value uint64) {
	k := 0
	if position != 0 {
		k = s.locate(position-1) + 1
	}
	var leftID, nextID uint64
	var leftDepth, leftL, nextR, nextL uint32
	if k != 0 {
		leftID = s.nodes[s.order[k-1]&crdtSeqSlot].id
		leftL = s.ldepth[k-1]
		leftDepth = max(s.rdepth[k-1], leftL)
	}
	hasNext := k < len(s.order)
	if hasNext {
		nextID = s.nodes[s.order[k]&crdtSeqSlot].id
		nextR, nextL = s.rdepth[k], s.ldepth[k]
	}
	s.vv[actor]++
	id := crdtDot(actor, s.vv[actor])
	if !hasNext || nextR <= leftDepth {
		s.place(k, crdtSeqNode{id, leftID, nextID, value, crdtSeqRight}, leftDepth+1, leftL)
	} else {
		s.place(k, crdtSeqNode{id, nextID, nextID, value, 0}, nextR, max(nextR, nextL)+1)
	}
}

func (s *crdtSeq) remove(position int) {
	q := s.locate(position)
	s.nodes[s.order[q]&crdtSeqSlot].flags |= crdtSeqDeleted
	s.order[q] |= crdtSeqGone
	s.ranks[q/crdtSeqBlock]--
	s.shown--
}

// edit applies the edit words of bridge_crdt.c (bench_seq_edit).
func (s *crdtSeq) edit(actor uint64, ops []uint64) {
	for _, op := range ops {
		pick := op >> 1
		if op&1 != 0 && s.shown != 0 {
			s.remove(int(pick % uint64(s.shown)))
		} else {
			s.insert(actor, int(pick%(uint64(s.shown)+1)), op)
		}
	}
}

// crdtSeqMerge is the union by id with the fieldwise join of equal ids.
func crdtSeqMerge(dst []crdtSeqNode, dstVV []uint64, a []crdtSeqNode, aVV []uint64, b []crdtSeqNode, bVV []uint64) int {
	i, j, k := 0, 0, 0
	for i < len(a) && j < len(b) {
		x, y := a[i], b[j]
		switch {
		case x.id < y.id:
			dst[k] = x
			i++
		case y.id < x.id:
			dst[k] = y
			j++
		default:
			dst[k] = crdtSeqNode{x.id, max(x.parent, y.parent), max(x.right, y.right), max(x.value, y.value), x.flags | y.flags}
			i++
			j++
		}
		k++
	}
	k += copy(dst[k:], a[i:])
	k += copy(dst[k:], b[j:])
	for w := range dstVV {
		dstVV[w] = max(aVV[w], bVV[w])
	}
	return k
}

// rebuild computes the index of `nodes` (seq_index): link every node under
// its parent, walk the threaded tree in document order.
func (s *crdtSeq) rebuild(nodes []crdtSeqNode, scratch []uint32) bool {
	n := len(nodes)
	left, right, next := scratch[:n+1], scratch[n+1:2*n+2], scratch[2*n+2:3*n+2]
	for i := range scratch[:2*n+2] {
		scratch[i] = crdtSeqNone
	}
	for i := n - 1; i >= 0; i-- {
		parent := nodes[i].parent
		p := n
		if parent != 0 {
			if i != 0 && nodes[i-1].id == parent {
				p = i - 1
			} else {
				p = sort.Search(n, func(j int) bool { return nodes[j].id >= parent })
				if p == n || nodes[p].id != parent {
					return false
				}
			}
		}
		head := &left[p]
		if nodes[i].flags&crdtSeqRight != 0 {
			head = &right[p]
		}
		if *head == crdtSeqNone {
			next[i] = uint32(p) | crdtSeqGone
		} else {
			next[i] = *head
		}
		*head = uint32(i)
	}
	s.order, s.rdepth, s.ldepth, s.ranks, s.shown = s.order[:0], s.rdepth[:0], s.ldepth[:0], s.ranks[:0], 0
	x, r, l := right[n], uint32(1), uint32(0)
	state := 0
	if x == crdtSeqNone {
		state = 3
	}
	for state != 3 {
		switch state {
		case 0:
			if child := left[x]; child != crdtSeqNone {
				left[x] = l
				l = max(r, l) + 1
				x = child
			} else {
				state = 1
			}
		case 1:
			slot := x
			if len(s.order)%crdtSeqBlock == 0 {
				s.ranks = append(s.ranks, 0)
			}
			if nodes[x].flags&crdtSeqDeleted != 0 {
				slot |= crdtSeqGone
			} else {
				s.ranks[len(s.ranks)-1]++
				s.shown++
			}
			s.order = append(s.order, slot)
			s.rdepth = append(s.rdepth, r)
			s.ldepth = append(s.ldepth, l)
			if child := right[x]; child != crdtSeqNone {
				right[x] = r
				r = max(r, l) + 1
				x = child
				state = 0
			} else {
				state = 2
			}
		default:
			link := next[x]
			if link&crdtSeqGone == 0 {
				x = link
				state = 0
				continue
			}
			q := link & crdtSeqSlot
			if nodes[x].flags&crdtSeqRight != 0 {
				if int(q) == n {
					state = 3
				} else {
					r = right[q]
					x = q
				}
			} else {
				l = left[q]
				x = q
				state = 1
			}
		}
	}
	return len(s.order) == n
}

// ---- corpora and runs (the twins of bridge_crdt.c) ------------------------------

type crdtSeqCorpus struct {
	n, typeReps, editM, editReps, divergeM, mergeReps, capacity int
	base, work, a, b, merged                                    *crdtSeq
	ops, aOps, bOps                                             []uint64
	dst                                                         []crdtSeqNode
	dstVV                                                       []uint64
	scratch                                                     []uint32
}

var crdtSeqs [2]*crdtSeqCorpus

func crdtSeqFillOps(m int, seed uint64) []uint64 {
	state := splitMix{seed}
	ops := make([]uint64, m)
	for i := range ops {
		r := state.next()
		ops[i] = r >> 2 << 1
		if r&3 == 0 {
			ops[i] |= 1
		}
	}
	return ops
}

func crdtSeqSetupOne(n, typeReps, editM, editReps, mergeReps int) *crdtSeqCorpus {
	c := &crdtSeqCorpus{n: n, typeReps: typeReps, editM: editM, editReps: editReps, mergeReps: mergeReps, divergeM: n / 25}
	c.capacity = n + editM + 2*c.divergeM
	c.base, c.work, c.a, c.b, c.merged = newCrdtSeq(c.capacity), newCrdtSeq(c.capacity), newCrdtSeq(c.capacity), newCrdtSeq(c.capacity), newCrdtSeq(c.capacity)
	c.ops = crdtSeqFillOps(editM, uint64(900+n))
	c.aOps = crdtSeqFillOps(c.divergeM, uint64(1000+n))
	c.bOps = crdtSeqFillOps(c.divergeM, uint64(1100+n))
	c.dst = make([]crdtSeqNode, c.capacity)
	c.dstVV = make([]uint64, crdtActors)
	c.scratch = make([]uint32, 6*c.capacity+2)
	for at := 0; at < n; at += 64 {
		actor := uint64(0)
		if (at/64)%2 != 0 {
			actor = 2
		}
		for i := 0; i < min(64, n-at); i++ {
			c.base.insert(actor, at+i, uint64(1000+at+i))
		}
	}
	c.a.copyFrom(c.base)
	c.a.edit(1, c.aOps)
	c.b.copyFrom(c.base)
	c.b.edit(3, c.bOps)
	return c
}

func crdtSeqSetup(scale float64) {
	crdtSeqs[0] = crdtSeqSetupOne(scaled(scale, 1000), 1000, scaled(scale, 2000), 50, 2000)
	crdtSeqs[1] = crdtSeqSetupOne(scaled(scale, 100000), 10, scaled(scale, 2000), 1, 20)
	for k, suffix := range []string{"1k", "100k"} {
		c := crdtSeqs[k]
		for name, items := range map[string]int{
			"type":   c.typeReps * c.n,
			"random": c.editReps * c.editM,
			"merge":  c.mergeReps * (len(c.a.nodes) + len(c.b.nodes)),
		} {
			crdtSetItems("crdt/seq_"+name+"_"+suffix, uint64(items), uint64(items)*40)
		}
	}
}

// crdtSeqChecksum folds the nodes, the vector, the order slots and the
// visible values, as seq_checksum of the bridge does.
func crdtSeqChecksum(nodes []crdtSeqNode, vv []uint64, s *crdtSeq) uint64 {
	acc := crdtFnvSeed ^ uint64(len(nodes))
	for _, n := range nodes {
		acc = (acc ^ n.id) * 1099511628211
		acc = (acc ^ n.parent) * 1099511628211
		acc = (acc ^ n.right) * 1099511628211
		acc = (acc ^ n.value) * 1099511628211
		acc = (acc ^ n.flags) * 1099511628211
	}
	acc = crdtFnvWords(acc, vv)
	for _, slot := range s.order {
		acc = (acc ^ uint64(slot)) * 1099511628211
	}
	acc ^= uint64(s.shown)
	for _, slot := range s.order {
		if slot&crdtSeqGone == 0 {
			acc = (acc ^ nodes[slot].value) * 1099511628211
		}
	}
	return acc
}

func crdtSeqTypeRun(c *crdtSeqCorpus) uint64 {
	for r := 0; r < c.typeReps; r++ {
		c.work.reset()
		for i := 0; i < c.n; i++ {
			c.work.insert(0, i, uint64(1+i))
		}
	}
	return crdtSeqChecksum(c.work.nodes, c.work.vv, c.work)
}

func crdtSeqEditRun(c *crdtSeqCorpus) uint64 {
	for r := 0; r < c.editReps; r++ {
		c.work.copyFrom(c.base)
		c.work.edit(1, c.ops)
	}
	return crdtSeqChecksum(c.work.nodes, c.work.vv, c.work)
}

func crdtSeqMergeRun(c *crdtSeqCorpus) uint64 {
	count := 0
	for r := 0; r < c.mergeReps; r++ {
		count = crdtSeqMerge(c.dst, c.dstVV, c.a.nodes, c.a.vv, c.b.nodes, c.b.vv)
		if !c.merged.rebuild(c.dst[:count], c.scratch) {
			return 0
		}
	}
	return crdtSeqChecksum(c.dst[:count], c.dstVV, c.merged)
}

func init() {
	for k, suffix := range []string{"1k", "100k"} {
		register("crdt/seq_type_"+suffix, "go", crdtSetup, func() uint64 { return crdtSeqTypeRun(crdtSeqs[k]) })
		register("crdt/seq_random_"+suffix, "go", crdtSetup, func() uint64 { return crdtSeqEditRun(crdtSeqs[k]) })
		register("crdt/seq_merge_"+suffix, "go", crdtSetup, func() uint64 { return crdtSeqMergeRun(crdtSeqs[k]) })
	}
}
