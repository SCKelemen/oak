package compiler

import (
	"math/rand"
	"slices"
	"strconv"
	"strings"
	"testing"
)

// The remaining containers of the intrusive package: the singly linked
// list, the FIFO queue, the counted list header, the chained hash set with
// its incremental rehash, the addressable heap, the timer wheel, and one
// element array that is a member of four containers at once.

// ---------------------------------------------------------------------------
// Singly linked list, queue, counted list: three hook arrays over the same
// element indices, each with its own sequence model.
// ---------------------------------------------------------------------------

const intrusiveSeqDriver = `
main: (): i32 {
  snext_data: [NH]u32
  qnext_data: [NH]u32
  clink_data: [NH]intrusive.Link
  q0: [1]intrusive.Queue
  q1: [1]intrusive.Queue
  c0: [1]intrusive.Counted
  c1: [1]intrusive.Counted
  snap: [NH]u32
  sn: [*]u32 = span(&snext_data)
  qn: [*]u32 = span(&qnext_data)
  cl: [*]intrusive.Link = span(&clink_data)
  intrusive.forward_links_init(sn)
  intrusive.forward_links_init(qn)
  intrusive.links_init(cl)
  intrusive.queue_init(span(&q0))
  intrusive.queue_init(span(&q1))
  intrusive.counted_init(span(&c0), cl, u32(NE))
  intrusive.counted_init(span(&c1), cl, u32(NE) + u32(1))
  k: u32 = 0
  while k < u32(NOPS) {
    op: u32 = OPS[k]
    a: u32 = ARGA[k]
    b: u32 = ARGB[k]
    j: u32 = 0
    while j < u32(NH) {
      snap[j] = op < u32(11) ? sn[j] | qn[j]
      j = j + u32(1)
    }
    r: u64 = 0
    op == u32(0) ? { intrusive.forward_push_front(sn, a, b) }
    op == u32(1) ? { intrusive.forward_insert_after(sn, a, b) }
    op == u32(2) ? { r = u64(intrusive.forward_erase_after(sn, a, b)) }
    op == u32(3) ? { r = u64(intrusive.forward_pop_front(sn, a)) }
    op == u32(4) ? { r = intrusive.forward_erase(sn, a, b) ? u64(1) | u64(0) }
    op == u32(5) ? { intrusive.forward_reverse(sn, a) }
    op == u32(6) ? { intrusive.forward_splice_after(sn, a, b) }
    op == u32(7) ? { r = res(intrusive.forward_try_insert_after(sn, a, b)) }
    op == u32(8) ? { r = res(intrusive.forward_try_push_front(sn, a, b)) }
    op == u32(9) ? { r = res(intrusive.forward_try_pop_front(sn, a)) }
    op == u32(10) ? { r = u64(intrusive.forward_previous(sn, a, b)) }
    op == u32(11) ? { a == u32(0) ? { intrusive.queue_push_back(span(&q0), qn, b) } | { intrusive.queue_push_back(span(&q1), qn, b) } }
    op == u32(12) ? { a == u32(0) ? { intrusive.queue_push_front(span(&q0), qn, b) } | { intrusive.queue_push_front(span(&q1), qn, b) } }
    op == u32(13) ? { a == u32(0) ? { r = u64(intrusive.queue_pop_front(span(&q0), qn)) } | { r = u64(intrusive.queue_pop_front(span(&q1), qn)) } }
    op == u32(14) ? { a == u32(0) ? { intrusive.queue_append(span(&q0), span(&q1), qn) } | { intrusive.queue_append(span(&q1), span(&q0), qn) } }
    op == u32(15) ? { a == u32(0) ? { r = res(intrusive.queue_try_push_back(span(&q0), qn, b)) } | { r = res(intrusive.queue_try_push_back(span(&q1), qn, b)) } }
    op == u32(16) ? { a == u32(0) ? { r = res(intrusive.queue_try_pop_front(span(&q0), qn)) } | { r = res(intrusive.queue_try_pop_front(span(&q1), qn)) } }
    op == u32(17) ? { a == u32(0) ? { intrusive.counted_push_front(span(&c0), cl, b) } | { intrusive.counted_push_front(span(&c1), cl, b) } }
    op == u32(18) ? { a == u32(0) ? { intrusive.counted_push_back(span(&c0), cl, b) } | { intrusive.counted_push_back(span(&c1), cl, b) } }
    op == u32(19) ? { a == u32(0) ? { intrusive.counted_insert_before(span(&c0), cl, ARGC[k], b) } | { intrusive.counted_insert_before(span(&c1), cl, ARGC[k], b) } }
    op == u32(20) ? { a == u32(0) ? { intrusive.counted_insert_after(span(&c0), cl, ARGC[k], b) } | { intrusive.counted_insert_after(span(&c1), cl, ARGC[k], b) } }
    op == u32(21) ? { a == u32(0) ? { intrusive.counted_erase(span(&c0), cl, b) } | { intrusive.counted_erase(span(&c1), cl, b) } }
    op == u32(22) ? { a == u32(0) ? { r = u64(intrusive.counted_pop_front(span(&c0), cl)) } | { r = u64(intrusive.counted_pop_front(span(&c1), cl)) } }
    op == u32(23) ? { a == u32(0) ? { r = u64(intrusive.counted_pop_back(span(&c0), cl)) } | { r = u64(intrusive.counted_pop_back(span(&c1), cl)) } }
    op == u32(24) ? { a == u32(0) ? { intrusive.counted_splice(span(&c0), span(&c1), cl) } | { intrusive.counted_splice(span(&c1), span(&c0), cl) } }
    changed: u64 = 0
    j = u32(0)
    while j < u32(NH) {
      (op < u32(11) ? sn[j] | qn[j]) != snap[j] ? { changed = u64(1) }
      j = j + u32(1)
    }
    put(r)
    put(changed)
    s: u32 = u32(NE)
    while s < u32(NE) + u32(2) {
      assert(intrusive.forward_validate(sn, s))
      put(u64(intrusive.forward_size(sn, s)))
      i: u32 = intrusive.forward_next(sn, s)
      while i != s {
        put(u64(i))
        i = intrusive.forward_next(sn, i)
      }
      put(u64(intrusive.forward_front(sn, s)))
      put(intrusive.forward_is_empty(sn, s) ? u64(1) | u64(0))
      s = s + u32(1)
    }
    mask: u64 = 0
    j = u32(0)
    while j < u32(NE) {
      intrusive.forward_is_linked(sn, j) ? { mask = mask | (u64(1) << u64(j)) }
      j = j + u32(1)
    }
    put(mask)
    assert(intrusive.queue_validate(span(&q0), qn))
    assert(intrusive.queue_validate(span(&q1), qn))
    put(u64(intrusive.queue_size(span(&q0), qn)))
    i: u32 = intrusive.queue_front(span(&q0))
    while i != intrusive.NIL {
      put(u64(i))
      i = intrusive.forward_next(qn, i)
    }
    put(u64(intrusive.queue_back(span(&q0))))
    put(intrusive.queue_is_empty(span(&q0)) ? u64(1) | u64(0))
    put(u64(intrusive.queue_size(span(&q1), qn)))
    i = intrusive.queue_front(span(&q1))
    while i != intrusive.NIL {
      put(u64(i))
      i = intrusive.forward_next(qn, i)
    }
    put(u64(intrusive.queue_back(span(&q1))))
    put(intrusive.queue_is_empty(span(&q1)) ? u64(1) | u64(0))
    mask = u64(0)
    j = u32(0)
    while j < u32(NE) {
      intrusive.forward_is_linked(qn, j) ? { mask = mask | (u64(1) << u64(j)) }
      j = j + u32(1)
    }
    put(mask)
    s = u32(NE)
    while s < u32(NE) + u32(2) {
      assert(intrusive.list_validate(cl, s))
      size: u32 = s == u32(NE) ? intrusive.counted_size(span(&c0)) | intrusive.counted_size(span(&c1))
      assert(size == intrusive.list_size(cl, s))
      put(u64(size))
      i = intrusive.list_next(cl, s)
      while i != s {
        put(u64(i))
        i = intrusive.list_next(cl, i)
      }
      s = s + u32(1)
    }
    nl()
    k = k + u32(1)
  }
  0
}
`

// seqModel is two sequences over one element index space.
type seqModel struct {
	ne    int
	lists [2][]int
	where []int
}

func newSeqModel(ne int) *seqModel {
	m := &seqModel{ne: ne, where: make([]int, ne)}
	for i := range m.where {
		m.where[i] = -1
	}
	return m
}

func (m *seqModel) pick(rng *rand.Rand, linked bool) (int, bool) {
	var set []int
	for i, w := range m.where {
		if (w >= 0) == linked {
			set = append(set, i)
		}
	}
	if len(set) == 0 {
		return 0, false
	}
	return set[rng.Intn(len(set))], true
}

func (m *seqModel) insertAt(l, at, i int) {
	m.lists[l] = slices.Insert(m.lists[l], at, i)
	m.where[i] = l
}

func (m *seqModel) removeAt(l, at int) int {
	i := m.lists[l][at]
	m.lists[l] = slices.Delete(m.lists[l], at, at+1)
	m.where[i] = -1
	return i
}

func (m *seqModel) mask() uint64 {
	var mask uint64
	for i, w := range m.where {
		if w >= 0 {
			mask |= 1 << uint(i)
		}
	}
	return mask
}

func (m *seqModel) snapshot() [2][]int {
	return [2][]int{slices.Clone(m.lists[0]), slices.Clone(m.lists[1])}
}

func TestE2EStdlibIntrusiveSlistQueueCountedTrace(t *testing.T) {
	skipInShort(t)
	const ne, nops = 24, 6000
	nh := ne + 2
	rng := rand.New(rand.NewSource(424242))
	sl, qu, co := newSeqModel(ne), newSeqModel(ne), newSeqModel(ne)
	type expectation struct {
		op                     int
		result                 uint64
		check, unchanged       bool
		slist, queue, counted  [2][]int
		slistMask, queueMask   uint64
		queueBack0, queueBack1 uint64
	}
	var ops, argA, argB, argC []uint64
	var want []expectation
	emit := func(op, a, b, c int, result uint64, check, unchanged bool) {
		ops, argA, argB, argC = append(ops, uint64(op)), append(argA, uint64(a)), append(argB, uint64(b)), append(argC, uint64(c))
		want = append(want, expectation{op: op, result: result, check: check, unchanged: unchanged,
			slist: sl.snapshot(), queue: qu.snapshot(), counted: co.snapshot(), slistMask: sl.mask(), queueMask: qu.mask()})
	}
	// slistPos picks a sentinel or a linked element, with its list and the
	// offset an insert-after lands at.
	slistPos := func(only int) (pos, l, at int, ok bool) {
		if i, found := sl.pick(rng, true); found && rng.Intn(3) != 0 && (only < 0 || sl.where[i] == only) {
			l = sl.where[i]
			return i, l, slices.Index(sl.lists[l], i) + 1, true
		}
		l = rng.Intn(2)
		if only >= 0 {
			l = only
		}
		return ne + l, l, 0, true
	}
	for len(ops) < nops {
		op := rng.Intn(25)
		l := rng.Intn(2)
		switch op {
		case 0:
			if i, ok := sl.pick(rng, false); ok {
				sl.insertAt(l, 0, i)
				emit(op, ne+l, i, 0, 0, false, false)
			}
		case 1:
			if i, ok := sl.pick(rng, false); ok {
				pos, pl, at, _ := slistPos(-1)
				sl.insertAt(pl, at, i)
				emit(op, pos, i, 0, 0, false, false)
			}
		case 2:
			pos, pl, at, _ := slistPos(l)
			if at >= len(sl.lists[pl]) {
				emit(op, ne+pl, pos, 0, intrusiveNil, true, true)
			} else {
				emit(op, ne+pl, pos, 0, uint64(sl.removeAt(pl, at)), true, false)
			}
		case 3:
			if len(sl.lists[l]) == 0 {
				emit(op, ne+l, 0, 0, intrusiveNil, true, true)
			} else {
				emit(op, ne+l, 0, 0, uint64(sl.removeAt(l, 0)), true, false)
			}
		case 4:
			// Erase by search: an element of this list, of the other
			// list, of neither, or the sentinel itself.
			i := rng.Intn(ne + 1)
			if i == ne {
				i = ne + l
			}
			if i < ne && sl.where[i] == l {
				sl.removeAt(l, slices.Index(sl.lists[l], i))
				emit(op, ne+l, i, 0, 1, true, false)
			} else {
				emit(op, ne+l, i, 0, 0, true, true)
			}
		case 5:
			slices.Reverse(sl.lists[l])
			emit(op, ne+l, 0, 0, 0, false, false)
		case 6:
			pos, pl, at, _ := slistPos(1 - l)
			moved := slices.Clone(sl.lists[l])
			sl.lists[l] = nil
			sl.lists[pl] = slices.Insert(sl.lists[pl], at, moved...)
			for _, i := range moved {
				sl.where[i] = pl
			}
			emit(op, pos, ne+l, 0, 0, false, len(moved) == 0)
		case 7, 8:
			pos, i := rng.Intn(nh+3), rng.Intn(nh+3)
			if op == 8 {
				pos = ne + l
			}
			linked := func(x int) bool {
				if x < ne {
					return sl.where[x] >= 0
				}
				return len(sl.lists[x-ne]) > 0
			}
			switch {
			case pos >= nh || i >= nh:
				emit(op, pos, i, 0, intrusiveErrOutOfBounds, true, true)
			case i == pos || linked(i):
				emit(op, pos, i, 0, intrusiveErrAlreadyLinked, true, true)
			case i >= ne || (pos < ne && sl.where[pos] < 0):
				// An empty sentinel as the hook, or an unlinked element as
				// the position: misuse safe mode cannot see.
			case pos >= ne:
				sl.insertAt(pos-ne, 0, i)
				emit(op, pos, i, 0, uint64(i), true, false)
			default:
				pl := sl.where[pos]
				sl.insertAt(pl, slices.Index(sl.lists[pl], pos)+1, i)
				emit(op, pos, i, 0, uint64(i), true, false)
			}
		case 9:
			s := ne + l
			if rng.Intn(8) == 0 {
				s = nh + rng.Intn(3)
			}
			switch {
			case s >= nh:
				emit(op, s, 0, 0, intrusiveErrOutOfBounds, true, true)
			case len(sl.lists[l]) == 0:
				emit(op, s, 0, 0, intrusiveErrEmpty, true, true)
			default:
				emit(op, s, 0, 0, uint64(sl.removeAt(l, 0)), true, false)
			}
		case 10:
			i := rng.Intn(ne)
			result := intrusiveNil
			if sl.where[i] == l {
				at := slices.Index(sl.lists[l], i)
				result = uint64(ne + l)
				if at > 0 {
					result = uint64(sl.lists[l][at-1])
				}
			}
			emit(op, ne+l, i, 0, result, true, true)
		case 11, 12:
			if i, ok := qu.pick(rng, false); ok {
				if op == 11 {
					qu.insertAt(l, len(qu.lists[l]), i)
				} else {
					qu.insertAt(l, 0, i)
				}
				emit(op, l, i, 0, 0, false, false)
			}
		case 13:
			if len(qu.lists[l]) == 0 {
				emit(op, l, 0, 0, intrusiveNil, true, true)
			} else {
				emit(op, l, 0, 0, uint64(qu.removeAt(l, 0)), true, false)
			}
		case 14:
			moved := qu.lists[1-l]
			qu.lists[1-l] = nil
			for _, i := range moved {
				qu.where[i] = l
			}
			qu.lists[l] = append(qu.lists[l], moved...)
			emit(op, l, 0, 0, 0, false, len(moved) == 0)
		case 15:
			i := rng.Intn(nh + 3)
			switch {
			case i >= nh:
				emit(op, l, i, 0, intrusiveErrOutOfBounds, true, true)
			case i >= ne:
				// The queue's hook array has no sentinels; indices ne and
				// ne+1 are ordinary unlinked hooks the model does not track.
			case qu.where[i] >= 0:
				emit(op, l, i, 0, intrusiveErrAlreadyLinked, true, true)
			default:
				qu.insertAt(l, len(qu.lists[l]), i)
				emit(op, l, i, 0, uint64(i), true, false)
			}
		case 16:
			if len(qu.lists[l]) == 0 {
				emit(op, l, 0, 0, intrusiveErrEmpty, true, true)
			} else {
				emit(op, l, 0, 0, uint64(qu.removeAt(l, 0)), true, false)
			}
		case 17, 18:
			if i, ok := co.pick(rng, false); ok {
				if op == 17 {
					co.insertAt(l, 0, i)
				} else {
					co.insertAt(l, len(co.lists[l]), i)
				}
				emit(op, l, i, 0, 0, false, false)
			}
		case 19, 20:
			i, ok := co.pick(rng, false)
			if !ok {
				continue
			}
			pos, at := ne+l, len(co.lists[l])
			if op == 20 {
				at = 0
			}
			if len(co.lists[l]) > 0 && rng.Intn(4) != 0 {
				at = rng.Intn(len(co.lists[l]))
				pos = co.lists[l][at]
				if op == 20 {
					at++
				}
			}
			co.insertAt(l, at, i)
			emit(op, l, i, pos, 0, false, false)
		case 21:
			if len(co.lists[l]) > 0 {
				emit(op, l, co.removeAt(l, rng.Intn(len(co.lists[l]))), 0, 0, false, false)
			}
		case 22, 23:
			if len(co.lists[l]) == 0 {
				emit(op, l, 0, 0, intrusiveNil, true, false)
				continue
			}
			at := 0
			if op == 23 {
				at = len(co.lists[l]) - 1
			}
			emit(op, l, 0, 0, uint64(co.removeAt(l, at)), true, false)
		case 24:
			moved := co.lists[1-l]
			co.lists[1-l] = nil
			for _, i := range moved {
				co.where[i] = l
			}
			co.lists[l] = append(co.lists[l], moved...)
			emit(op, l, 0, 0, 0, false, false)
		}
	}
	source := intrusiveTestPrelude +
		intrusiveArray("OPS", "u32", ops) + intrusiveArray("ARGA", "u32", argA) +
		intrusiveArray("ARGB", "u32", argB) + intrusiveArray("ARGC", "u32", argC) +
		strings.NewReplacer("NOPS", strconv.Itoa(nops), "NH", strconv.Itoa(nh), "NE", strconv.Itoa(ne)).Replace(intrusiveSeqDriver)
	rows := intrusiveRun(t, "intrusive_seq_trace", source)
	if len(rows) != nops {
		t.Fatalf("printed %d rows, want %d", len(rows), nops)
	}
	for step, row := range rows {
		e := want[step]
		r := &rowReader{t: t, row: row, step: step}
		result, changed := r.next(), r.next()
		if e.check && result != e.result {
			t.Fatalf("step %d op %d: result %d, want %d", step, e.op, result, e.result)
		}
		if e.unchanged && changed != 0 {
			t.Fatalf("step %d op %d: hooks changed on a call that must leave them unchanged", step, e.op)
		}
		ends := func(list []int) (uint64, uint64, uint64) {
			if len(list) == 0 {
				return intrusiveNil, intrusiveNil, 1
			}
			return uint64(list[0]), uint64(list[len(list)-1]), 0
		}
		for l := 0; l < 2; l++ {
			got := r.seq()
			front, empty := r.next(), r.next()
			wantFront, _, wantEmpty := ends(e.slist[l])
			if !slices.Equal(got, e.slist[l]) || front != wantFront || empty != wantEmpty {
				t.Fatalf("step %d op %d: slist %d is %v front %d empty %d, want %v", step, e.op, l, got, front, empty, e.slist[l])
			}
		}
		if mask := r.next(); mask != e.slistMask {
			t.Fatalf("step %d op %d: slist linked mask %b, want %b", step, e.op, mask, e.slistMask)
		}
		for l := 0; l < 2; l++ {
			got := r.seq()
			back, empty := r.next(), r.next()
			_, wantBack, wantEmpty := ends(e.queue[l])
			if !slices.Equal(got, e.queue[l]) || back != wantBack || empty != wantEmpty {
				t.Fatalf("step %d op %d: queue %d is %v back %d empty %d, want %v", step, e.op, l, got, back, empty, e.queue[l])
			}
		}
		if mask := r.next(); mask != e.queueMask {
			t.Fatalf("step %d op %d: queue linked mask %b, want %b", step, e.op, mask, e.queueMask)
		}
		for l := 0; l < 2; l++ {
			if got := r.seq(); !slices.Equal(got, e.counted[l]) {
				t.Fatalf("step %d op %d: counted list %d is %v, want %v", step, e.op, l, got, e.counted[l])
			}
		}
		r.end()
	}
}

// ---------------------------------------------------------------------------
// Hash set with incremental rehash between two bucket arrays.
// ---------------------------------------------------------------------------

const intrusiveHashDriver = `
do_insert: (phase: u32, cursor: u32, ta: [*]u32, tb: [*]u32, nodes: [*]intrusive.HashNode, i: u32): () {
  phase == u32(0) ? { intrusive.hash_insert(ta, nodes, i) }
  phase == u32(1) ? { intrusive.hash_split_insert(ta, tb, nodes, cursor, i) }
  phase == u32(2) ? { intrusive.hash_insert(tb, nodes, i) }
  phase == u32(3) ? { intrusive.hash_split_insert(tb, ta, nodes, cursor, i) }
}
do_insert_unique: (phase: u32, cursor: u32, ta: [*]u32, tb: [*]u32, nodes: [*]intrusive.HashNode, i: u32): u32 {
  r: u32 = 0
  phase == u32(0) ? { r = intrusive.hash_insert_unique(ta, nodes, i) }
  phase == u32(1) ? { r = intrusive.hash_split_insert_unique(ta, tb, nodes, cursor, i) }
  phase == u32(2) ? { r = intrusive.hash_insert_unique(tb, nodes, i) }
  phase == u32(3) ? { r = intrusive.hash_split_insert_unique(tb, ta, nodes, cursor, i) }
  r
}
do_erase: (phase: u32, cursor: u32, ta: [*]u32, tb: [*]u32, nodes: [*]intrusive.HashNode, i: u32): () {
  phase == u32(0) ? { intrusive.hash_erase(ta, nodes, i) }
  phase == u32(1) ? { intrusive.hash_split_erase(ta, tb, nodes, cursor, i) }
  phase == u32(2) ? { intrusive.hash_erase(tb, nodes, i) }
  phase == u32(3) ? { intrusive.hash_split_erase(tb, ta, nodes, cursor, i) }
}
do_find: (phase: u32, cursor: u32, ta: [*]u32, tb: [*]u32, nodes: [*]intrusive.HashNode, hash: u64): u32 {
  r: u32 = 0
  phase == u32(0) ? { r = intrusive.hash_find(ta, nodes, hash) }
  phase == u32(1) ? { r = intrusive.hash_split_find(ta, tb, nodes, cursor, hash) }
  phase == u32(2) ? { r = intrusive.hash_find(tb, nodes, hash) }
  phase == u32(3) ? { r = intrusive.hash_split_find(tb, ta, nodes, cursor, hash) }
  r
}

main: (): i32 {
  a_data: [NA]u32
  b_data: [NB]u32
  hooks: [NE]intrusive.HashNode
  snap: [NE]intrusive.HashNode
  snap_a: [NA]u32
  snap_b: [NB]u32
  ta: [*]u32 = span(&a_data)
  tb: [*]u32 = span(&b_data)
  nodes: [*]intrusive.HashNode = span(&hooks)
  intrusive.hash_buckets_init(ta)
  intrusive.hash_buckets_init(tb)
  j: u32 = 0
  while j < u32(NE) {
    intrusive.hash_node_init(nodes, j, u64(0))
    j = j + u32(1)
  }
  phase: u32 = 0
  cursor: u32 = 0
  k: u32 = 0
  while k < u32(NOPS) {
    op: u32 = OPS[k]
    a: u32 = ARGA[k]
    hash: u64 = HASHES[k]
    op <= u32(1) ? { intrusive.hash_node_init(nodes, a, hash) }
    op >= u32(6) && op <= u32(7) && a < u32(NE) ? {
      !intrusive.hash_is_linked(nodes, a) ? { intrusive.hash_node_init(nodes, a, hash) }
    }
    j = u32(0)
    while j < u32(NE) {
      snap[j] = nodes[j]
      j = j + u32(1)
    }
    j = u32(0)
    while j < u32(NA) {
      snap_a[j] = ta[j]
      j = j + u32(1)
    }
    j = u32(0)
    while j < u32(NB) {
      snap_b[j] = tb[j]
      j = j + u32(1)
    }
    r: u64 = 0
    op == u32(0) ? { do_insert(phase, cursor, ta, tb, nodes, a) }
    op == u32(1) ? { r = u64(do_insert_unique(phase, cursor, ta, tb, nodes, a)) }
    op == u32(2) ? { do_erase(phase, cursor, ta, tb, nodes, a) }
    op == u32(4) ? {
      phase = phase + u32(1)
      cursor = u32(0)
    }
    op == u32(5) ? {
      phase == u32(1) ? {
        cursor = intrusive.hash_rehash_step(ta, tb, nodes, cursor, a)
        cursor == u32(NA) ? { phase = u32(2) }
      } | {
        cursor = intrusive.hash_rehash_step(tb, ta, nodes, cursor, a)
        cursor == u32(NB) ? { phase = u32(0) }
      }
      r = u64(cursor)
    }
    op == u32(6) ? { r = phase == u32(0) ? res(intrusive.hash_try_insert(ta, nodes, a)) | res(intrusive.hash_try_insert(tb, nodes, a)) }
    op == u32(7) ? { r = phase == u32(0) ? res(intrusive.hash_try_insert_unique(ta, nodes, a)) | res(intrusive.hash_try_insert_unique(tb, nodes, a)) }
    op == u32(8) ? { r = phase == u32(0) ? res(intrusive.hash_try_erase(ta, nodes, a)) | res(intrusive.hash_try_erase(tb, nodes, a)) }
    assert(intrusive.hash_validate(ta, nodes))
    assert(intrusive.hash_validate(tb, nodes))
    changed: u64 = 0
    j = u32(0)
    while j < u32(NE) {
      nodes[j].hash != snap[j].hash || nodes[j].next != snap[j].next || nodes[j].prev != snap[j].prev ? { changed = u64(1) }
      j = j + u32(1)
    }
    j = u32(0)
    while j < u32(NA) {
      ta[j] != snap_a[j] ? { changed = u64(1) }
      j = j + u32(1)
    }
    j = u32(0)
    while j < u32(NB) {
      tb[j] != snap_b[j] ? { changed = u64(1) }
      j = j + u32(1)
    }
    put(r)
    put(changed)
    put(u64(phase))
    put(u64(cursor))
    put(u64(intrusive.hash_count(ta, nodes)))
    put(u64(intrusive.hash_count(tb, nodes)))
    // The candidates for this step's hash: find, then find_next to the end.
    found: u32 = 0
    x: u32 = do_find(phase, cursor, ta, tb, nodes, hash)
    while x != intrusive.NIL {
      found = found + u32(1)
      x = intrusive.hash_find_next(nodes, x)
    }
    put(u64(found))
    x = do_find(phase, cursor, ta, tb, nodes, hash)
    while x != intrusive.NIL {
      put(u64(x))
      assert(intrusive.hash_of(nodes, x) == hash)
      x = intrusive.hash_find_next(nodes, x)
    }
    j = u32(0)
    while j < u32(NA) {
      put(u64(ta[j]))
      j = j + u32(1)
    }
    j = u32(0)
    while j < u32(NB) {
      put(u64(tb[j]))
      j = j + u32(1)
    }
    j = u32(0)
    while j < u32(NE) {
      put(nodes[j].hash)
      put(u64(nodes[j].next))
      put(u64(nodes[j].prev))
      put(intrusive.hash_is_linked(nodes, j) ? u64(1) | u64(0))
      j = j + u32(1)
    }
    nl()
    k = k + u32(1)
  }
  0
}
`

func TestE2EStdlibIntrusiveHashTrace(t *testing.T) {
	skipInShort(t)
	const ne, na, nb, nops = 40, 8, 32, 6000
	rng := rand.New(rand.NewSource(77001))
	// A small pool of hashes: full collisions (equal hashes on different
	// elements) and bucket collisions in both table sizes are common.
	pool := make([]uint64, 20)
	for i := range pool {
		pool[i] = rng.Uint64()&^0x3f | uint64(rng.Intn(64))
		if i%4 == 0 {
			pool[i] = pool[i]&^0x1f | 5 // same bucket in both tables
		}
	}
	hashOf := make([]uint64, ne)
	member := make([]bool, ne)
	phase, cursor := 0, 0
	type expectation struct {
		op, arg          int
		hash             uint64
		result           uint64
		check            int // 0 none, 1 exact, 3 duplicate
		unchanged        bool
		phase, cursor    int
		member           []bool
		hashOf           []uint64
		candidatesByHash []int
	}
	var ops, argA, hashes []uint64
	var want []expectation
	withHash := func(h uint64) []int {
		var out []int
		for i := range member {
			if member[i] && hashOf[i] == h {
				out = append(out, i)
			}
		}
		return out
	}
	emit := func(op, a int, hash, result uint64, check int, unchanged bool) {
		ops, argA, hashes = append(ops, uint64(op)), append(argA, uint64(a)), append(hashes, hash)
		want = append(want, expectation{op: op, arg: a, hash: hash, result: result, check: check, unchanged: unchanged,
			phase: phase, cursor: cursor, member: slices.Clone(member), hashOf: slices.Clone(hashOf), candidatesByHash: withHash(hash)})
	}
	pick := func(linked bool) (int, bool) {
		var set []int
		for i, m := range member {
			if m == linked {
				set = append(set, i)
			}
		}
		if len(set) == 0 {
			return 0, false
		}
		return set[rng.Intn(len(set))], true
	}
	for len(ops) < nops {
		hash := pool[rng.Intn(len(pool))]
		switch op := rng.Intn(14); op {
		case 0, 1, 9:
			if i, ok := pick(false); ok {
				hashOf[i], member[i] = hash, true
				emit(0, i, hash, 0, 0, false)
			}
		case 2:
			if i, ok := pick(false); ok {
				if len(withHash(hash)) > 0 {
					hashOf[i] = hash // the driver re-keys the unlinked hook
					emit(1, i, hash, 0, 3, false)
				} else {
					hashOf[i], member[i] = hash, true
					emit(1, i, hash, uint64(i), 1, false)
				}
			}
		case 3, 10, 11:
			if i, ok := pick(true); ok {
				member[i] = false
				emit(2, i, hashOf[i], 0, 0, false)
			}
		case 4:
			if phase == 0 || phase == 2 {
				phase, cursor = phase+1, 0
				emit(4, 0, hash, 0, 0, true)
			}
		case 5, 12, 13:
			if phase == 1 || phase == 3 {
				budget := 1 + rng.Intn(3)
				size := na
				if phase == 3 {
					size = nb
				}
				cursor = min(cursor+budget, size)
				result := uint64(cursor)
				if cursor == size {
					phase = (phase + 1) % 4
				}
				emit(5, budget, hash, result, 1, false)
			}
		case 6, 7:
			if phase != 0 && phase != 2 {
				continue
			}
			i := rng.Intn(ne + 4)
			switch {
			case i >= ne:
				emit(op, i, hash, intrusiveErrOutOfBounds, 1, true)
			case member[i]:
				emit(op, i, hash, intrusiveErrAlreadyLinked, 1, true)
			case op == 7 && len(withHash(hash)) > 0:
				hashOf[i] = hash
				emit(op, i, hash, intrusiveErrDuplicate, 1, true)
			default:
				hashOf[i], member[i] = hash, true
				emit(op, i, hash, uint64(i), 1, false)
			}
		case 8:
			if phase != 0 && phase != 2 {
				continue
			}
			i := rng.Intn(ne + 4)
			switch {
			case i >= ne:
				emit(op, i, hash, intrusiveErrOutOfBounds, 1, true)
			case !member[i]:
				emit(op, i, hash, intrusiveErrNotLinked, 1, true)
			default:
				member[i] = false
				emit(op, i, hash, uint64(i), 1, false)
			}
		}
	}
	source := intrusiveTestPrelude +
		intrusiveArray("OPS", "u32", ops) + intrusiveArray("ARGA", "u32", argA) + intrusiveArray("HASHES", "u64", hashes) +
		strings.NewReplacer("NOPS", strconv.Itoa(nops), "NE", strconv.Itoa(ne), "NA", strconv.Itoa(na), "NB", strconv.Itoa(nb)).Replace(intrusiveHashDriver)
	rows := intrusiveRun(t, "intrusive_hash_trace", source)
	if len(rows) != nops {
		t.Fatalf("printed %d rows, want %d", len(rows), nops)
	}
	for step, row := range rows {
		e := want[step]
		r := &rowReader{t: t, row: row, step: step}
		result, changed := r.next(), r.next()
		gotPhase, gotCursor := int(r.next()), int(r.next())
		countA, countB := int(r.next()), int(r.next())
		candidates := r.seq()
		tables := [2][]int{make([]int, na), make([]int, nb)}
		for _, table := range tables {
			for b := range table {
				table[b] = int(r.next())
			}
		}
		hash, next, prev, linked := make([]uint64, ne), make([]int, ne), make([]int, ne), make([]bool, ne)
		for i := 0; i < ne; i++ {
			hash[i], next[i], prev[i] = r.next(), int(r.next()), int(r.next())
			linked[i] = r.next() == 1
		}
		r.end()
		if gotPhase != e.phase || gotCursor != e.cursor {
			t.Fatalf("step %d op %d: phase %d cursor %d, want %d %d", step, e.op, gotPhase, gotCursor, e.phase, e.cursor)
		}
		// Independent walk of both tables: each member once, in the bucket
		// of its hash, prev the inverse of next, and during a rehash in
		// the table the split rule names.
		oldTable, oldSize := -1, 0
		switch e.phase {
		case 1:
			oldTable, oldSize = 0, na
		case 3:
			oldTable, oldSize = 1, nb
		}
		seen := make([]bool, ne)
		counts := [2]int{}
		for which, table := range tables {
			for b, head := range table {
				before := int(intrusiveNil)
				for x := head; x != int(intrusiveNil); x = next[x] {
					if x >= ne || seen[x] {
						t.Fatalf("step %d: chain of table %d bucket %d reaches %d twice or out of range", step, which, b, x)
					}
					seen[x] = true
					counts[which]++
					if prev[x] != before {
						t.Fatalf("step %d: hook %d has prev %d, want %d", step, x, prev[x], before)
					}
					if int(hash[x]&uint64(len(table)-1)) != b {
						t.Fatalf("step %d: hook %d with hash %x is in bucket %d of table %d", step, x, hash[x], b, which)
					}
					wantTable := which
					switch {
					case e.phase == 0:
						wantTable = 0
					case e.phase == 2:
						wantTable = 1
					case int(hash[x]&uint64(oldSize-1)) >= e.cursor:
						wantTable = oldTable
					default:
						wantTable = 1 - oldTable
					}
					if which != wantTable {
						t.Fatalf("step %d: hook %d is in table %d, the split rule says %d (phase %d cursor %d)", step, x, which, wantTable, e.phase, e.cursor)
					}
					before = x
				}
			}
		}
		if counts[0] != countA || counts[1] != countB {
			t.Fatalf("step %d: hash_count %d %d, chains hold %d %d", step, countA, countB, counts[0], counts[1])
		}
		for i := 0; i < ne; i++ {
			if seen[i] != e.member[i] || linked[i] != e.member[i] {
				t.Fatalf("step %d op %d: hook %d member=%v linked=%v, want %v", step, e.op, i, seen[i], linked[i], e.member[i])
			}
			if hash[i] != e.hashOf[i] {
				t.Fatalf("step %d op %d: hook %d hash %x, want %x", step, e.op, i, hash[i], e.hashOf[i])
			}
		}
		slices.Sort(candidates)
		if !slices.Equal(candidates, e.candidatesByHash) {
			t.Fatalf("step %d op %d: find/find_next for %x gave %v, want %v", step, e.op, e.hash, candidates, e.candidatesByHash)
		}
		switch e.check {
		case 1:
			if result != e.result {
				t.Fatalf("step %d op %d: result %d, want %d", step, e.op, result, e.result)
			}
		case 3:
			if int(result) == e.arg || !slices.Contains(e.candidatesByHash, int(result)) {
				t.Fatalf("step %d: duplicate insert_unique returned %d, want one of %v", step, result, e.candidatesByHash)
			}
		}
		if e.unchanged && changed != 0 {
			t.Fatalf("step %d op %d: hooks changed on a call that must leave them unchanged", step, e.op)
		}
	}
}

// ---------------------------------------------------------------------------
// Addressable heap. Equal keys pop in an order the implementation chooses,
// so the trace cannot name in advance which elements are in the heap: the
// driver resolves each normal-mode operand against the hook array itself
// (the first element at or after ARGA[k] that is, or is not, in the heap),
// prints what it chose, and the model replays the trace from the output.
// ---------------------------------------------------------------------------

const intrusiveHeapDriver = `
// choose: the first element at or after start (cyclically) whose
// membership is want, or NIL.
choose: (pos: [*]u32, start: u32, want: Bool): u32 {
  found: u32 = intrusive.NIL
  j: u32 = 0
  while j < u32(NE) && found == intrusive.NIL {
    i: u32 = (start + j) % u32(NE)
    intrusive.heap_contains(pos, i) == want ? { found = i }
    j = j + u32(1)
  }
  found
}

main: (): i32 {
  slot_data: [NS]intrusive.HeapSlot
  pos_data: [NE]u32
  snap: [NS]intrusive.HeapSlot
  snap_pos: [NE]u32
  slots: [*]intrusive.HeapSlot = span(&slot_data)
  pos: [*]u32 = span(&pos_data)
  intrusive.heap_init(slots)
  intrusive.heap_hooks_init(pos)
  k: u32 = 0
  while k < u32(NOPS) {
    op: u32 = OPS[k]
    a: u32 = ARGA[k]
    key: u64 = KEYS[k]
    j: u32 = 0
    while j < u32(NS) {
      snap[j] = slots[j]
      j = j + u32(1)
    }
    j = u32(0)
    while j < u32(NE) {
      snap_pos[j] = pos[j]
      j = j + u32(1)
    }
    // Resolve normal-mode operands; an operation with no valid operand
    // becomes op 99 (skipped).
    op == u32(0) ? {
      a = choose(pos, a, false)
      a == intrusive.NIL || intrusive.heap_size(slots) + u32(2) > u32(NS) ? { op = u32(99) }
    }
    op >= u32(2) && op <= u32(4) ? {
      a = choose(pos, a, true)
      a == intrusive.NIL ? { op = u32(99) }
    }
    op == u32(4) ? { key = key % (intrusive.heap_key(slots, pos, a) + u64(1)) }
    r: u64 = 0
    op == u32(0) ? { intrusive.heap_push(slots, pos, a, key) }
    op == u32(1) ? { r = u64(intrusive.heap_pop(slots, pos)) }
    op == u32(2) ? { intrusive.heap_erase(slots, pos, a) }
    op == u32(3) ? { intrusive.heap_update(slots, pos, a, key) }
    op == u32(4) ? { intrusive.heap_decrease_key(slots, pos, a, key) }
    op == u32(5) ? { r = res(intrusive.heap_try_push(slots, pos, a, key)) }
    op == u32(6) ? { r = res(intrusive.heap_try_pop(slots, pos)) }
    op == u32(7) ? { r = res(intrusive.heap_try_erase(slots, pos, a)) }
    op == u32(8) ? { r = res(intrusive.heap_try_update(slots, pos, a, key)) }
    assert(intrusive.heap_validate(slots, pos))
    changed: u64 = 0
    j = u32(0)
    while j < u32(NS) {
      slots[j].key != snap[j].key || slots[j].node != snap[j].node ? { changed = u64(1) }
      j = j + u32(1)
    }
    j = u32(0)
    while j < u32(NE) {
      pos[j] != snap_pos[j] ? { changed = u64(1) }
      j = j + u32(1)
    }
    put(u64(op))
    put(u64(a))
    put(key)
    put(r)
    put(changed)
    put(u64(intrusive.heap_top(slots)))
    put(intrusive.heap_is_empty(slots) ? u64(1) | u64(0))
    n: u32 = intrusive.heap_size(slots)
    put(u64(n))
    j = u32(1)
    while j <= n {
      put(slots[j].key)
      put(u64(slots[j].node))
      j = j + u32(1)
    }
    j = u32(0)
    while j < u32(NE) {
      put(u64(pos[j]))
      put(intrusive.heap_contains(pos, j) ? u64(1) | u64(0))
      intrusive.heap_contains(pos, j) ? { put(intrusive.heap_key(slots, pos, j)) } | { put(u64(0)) }
      j = j + u32(1)
    }
    nl()
    k = k + u32(1)
  }
  0
}
`

func TestE2EStdlibIntrusiveHeapTrace(t *testing.T) {
	skipInShort(t)
	const ne, capacity, nops = 40, 30, 9000
	rng := rand.New(rand.NewSource(31337))
	var ops, argA, keys []uint64
	// Operation mix by phase, so the heap fills to capacity, drains to
	// empty, and churns in between.
	for len(ops) < nops {
		phase := (len(ops) / 600) % 3
		op := rng.Intn(9)
		switch {
		case phase == 0 && rng.Intn(2) == 0:
			op = 0
		case phase == 1 && rng.Intn(2) == 0:
			op = 1
		}
		arg := rng.Intn(ne)
		if op >= 5 {
			arg = rng.Intn(ne + 4)
		}
		ops, argA, keys = append(ops, uint64(op)), append(argA, uint64(arg)), append(keys, uint64(rng.Intn(60)))
	}
	source := intrusiveTestPrelude +
		intrusiveArray("OPS", "u32", ops) + intrusiveArray("ARGA", "u32", argA) + intrusiveArray("KEYS", "u64", keys) +
		strings.NewReplacer("NOPS", strconv.Itoa(nops), "NE", strconv.Itoa(ne), "NS", strconv.Itoa(capacity+1)).Replace(intrusiveHeapDriver)
	rows := intrusiveRun(t, "intrusive_heap_trace", source)
	if len(rows) != nops {
		t.Fatalf("printed %d rows, want %d", len(rows), nops)
	}
	model := map[int]uint64{}
	ran := map[uint64]int{}
	sawFull, sawEmpty := false, false
	for step, row := range rows {
		r := &rowReader{t: t, row: row, step: step}
		op, arg, key, result, changed := r.next(), int(r.next()), r.next(), r.next(), r.next()
		top, empty, n := r.next(), r.next(), int(r.next())
		slotKey, slotNode := make([]uint64, n+1), make([]int, n+1)
		for j := 1; j <= n; j++ {
			slotKey[j], slotNode[j] = r.next(), int(r.next())
		}
		pos, contains, heapKey := make([]int, ne), make([]bool, ne), make([]uint64, ne)
		for i := 0; i < ne; i++ {
			pos[i], contains[i], heapKey[i] = int(r.next()), r.next() == 1, r.next()
		}
		r.end()
		ran[op]++
		_, argIn := model[arg]
		failed := false
		switch op {
		case 99:
			failed = true
		case 0:
			if argIn || len(model) >= capacity {
				t.Fatalf("step %d: driver pushed element %d (in heap=%v) at size %d", step, arg, argIn, len(model))
			}
			model[arg] = key
		case 1, 6:
			if len(model) == 0 {
				wantResult := intrusiveNil
				if op == 6 {
					wantResult = intrusiveErrEmpty
				}
				if result != wantResult {
					t.Fatalf("step %d: pop of an empty heap returned %d", step, result)
				}
				failed, sawEmpty = true, true
				break
			}
			popped := int(result)
			k, ok := model[popped]
			if !ok {
				t.Fatalf("step %d: pop returned %d, which is not in the heap", step, result)
			}
			for i, other := range model {
				if other < k {
					t.Fatalf("step %d: pop returned %d (key %d) while %d has key %d", step, popped, k, i, other)
				}
			}
			delete(model, popped)
		case 2:
			if !argIn {
				t.Fatalf("step %d: driver erased element %d, which is not in the heap", step, arg)
			}
			delete(model, arg)
		case 3, 4:
			if !argIn || (op == 4 && key > model[arg]) {
				t.Fatalf("step %d: driver re-keyed element %d (in heap=%v) to %d", step, arg, argIn, key)
			}
			model[arg] = key
		case 5, 7, 8:
			wantResult := uint64(arg)
			switch {
			case arg >= ne:
				wantResult = intrusiveErrOutOfBounds
			case op == 5 && argIn:
				wantResult = intrusiveErrAlreadyLinked
			case op == 5 && len(model) == capacity:
				wantResult, sawFull = intrusiveErrFull, true
			case op != 5 && !argIn:
				wantResult = intrusiveErrNotLinked
			case op == 5 || op == 8:
				model[arg] = key
			default:
				delete(model, arg)
			}
			if result != wantResult {
				t.Fatalf("step %d op %d: result %d, want %d", step, op, result, wantResult)
			}
			failed = wantResult > intrusiveNil
		}
		if failed && changed != 0 {
			t.Fatalf("step %d op %d: storage changed on a call that must leave it unchanged", step, op)
		}
		if n != len(model) || (empty == 1) != (n == 0) {
			t.Fatalf("step %d op %d: size %d empty %d, model has %d", step, op, n, empty, len(model))
		}
		// Independent check of the heap array: the multiset, the order,
		// and every back-reference.
		for j := 1; j <= n; j++ {
			k, ok := model[slotNode[j]]
			if !ok || k != slotKey[j] || pos[slotNode[j]] != j {
				t.Fatalf("step %d op %d: slot %d holds (%d, %d); model key %d (present=%v), back-reference %d", step, op, j, slotKey[j], slotNode[j], k, ok, pos[slotNode[j]])
			}
			if j > 1 && slotKey[j/2] > slotKey[j] {
				t.Fatalf("step %d op %d: heap order broken at slot %d", step, op, j)
			}
		}
		for i := 0; i < ne; i++ {
			k, in := model[i]
			if contains[i] != in || (in && heapKey[i] != k) || (!in && pos[i] != 0) {
				t.Fatalf("step %d op %d: element %d contains=%v key=%d pos=%d; model present=%v key=%d", step, op, i, contains[i], heapKey[i], pos[i], in, k)
			}
		}
		if n == 0 {
			if top != intrusiveNil {
				t.Fatalf("step %d: top of an empty heap is %d", step, top)
			}
		} else if int(top) != slotNode[1] {
			t.Fatalf("step %d: top %d, slot 1 holds %d", step, top, slotNode[1])
		}
	}
	for op := uint64(0); op <= 8; op++ {
		if ran[op] < 100 {
			t.Fatalf("operation %d ran only %d times: %v", op, ran[op], ran)
		}
	}
	if !sawFull || !sawEmpty {
		t.Fatalf("trace never hit a full heap (%v) or an empty one (%v)", sawFull, sawEmpty)
	}
}
