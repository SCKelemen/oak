package compiler

import (
	"math/rand"
	"slices"
	"strconv"
	"strings"
	"testing"
)

// The timer wheel, multi-membership, the package through both realizations
// (compiled and interpreted), and the trap behavior of normal mode.

// ---------------------------------------------------------------------------
// Timer wheel: the model is a map from armed timer to deadline; a tick
// expires exactly the timers whose deadline is at or before the tick.
// ---------------------------------------------------------------------------

const intrusiveWheelDriver = `
main: (): i32 {
  link_data: [NH]intrusive.Link
  deadline_data: [NE]u64
  ws: [1]intrusive.Wheel
  links: [*]intrusive.Link = span(&link_data)
  deadlines: [*]u64 = span(&deadline_data)
  intrusive.links_init(links)
  intrusive.wheel_init(span(&ws), links, u32(NE), u64(START))
  expired: u32 = u32(NH) - u32(1)
  k: u32 = 0
  while k < u32(NOPS) {
    op: u32 = OPS[k]
    a: u32 = ARGA[k]
    v: u64 = VALS[k]
    put(u64(op))
    op == u32(0) ? { intrusive.wheel_add(span(&ws), links, deadlines, a, v) }
    op == u32(1) ? { intrusive.wheel_cancel(links, a) }
    op == u32(2) ? {
      t: u64 = 0
      while t < v {
        now: u64 = intrusive.wheel_now(span(&ws))
        intrusive.wheel_tick(span(&ws), links, deadlines, expired)
        x: u32 = intrusive.list_pop_front(links, expired)
        while x != intrusive.NIL {
          put(now)
          put(u64(x))
          x = intrusive.list_pop_front(links, expired)
        }
        t = t + u64(1)
      }
    }
    s: u32 = u32(NE)
    while s < u32(NH) {
      assert(intrusive.list_validate(links, s))
      s = s + u32(1)
    }
    mask: u64 = 0
    j: u32 = 0
    while j < u32(NE) {
      intrusive.list_is_linked(links, j) ? { mask = mask | (u64(1) << u64(j)) }
      j = j + u32(1)
    }
    put(mask)
    put(intrusive.wheel_now(span(&ws)))
    nl()
    k = k + u32(1)
  }
  0
}
`

func TestE2EStdlibIntrusiveTimerWheel(t *testing.T) {
	skipInShort(t)
	const ne, nops = 48, 5000
	// Start just below a boundary where every level's index wraps.
	const start = uint64(3)<<24 - 40
	nh := ne + 257 + 1
	rng := rand.New(rand.NewSource(1987))
	armed := map[int]uint64{}
	now := start
	type fired struct {
		tick uint64
		i    int
	}
	type expectation struct {
		op    int
		fired []fired
		mask  uint64
		now   uint64
	}
	var ops, argA, vals []uint64
	var want []expectation
	emit := func(op, a int, v uint64, f []fired) {
		ops, argA, vals = append(ops, uint64(op)), append(argA, uint64(a)), append(vals, v)
		var mask uint64
		for i := range armed {
			mask |= 1 << uint(i)
		}
		want = append(want, expectation{op: op, fired: f, mask: mask, now: now})
	}
	delta := func() uint64 {
		switch rng.Intn(9) {
		case 0:
			return 0
		case 1, 2:
			return uint64(rng.Intn(64))
		case 3, 4:
			return uint64(64 + rng.Intn(4096-64))
		case 5:
			return uint64(4096 + rng.Intn(262144-4096))
		case 6:
			return uint64(262144 + rng.Intn(1<<24-262144))
		case 7:
			// Slot boundaries of each level.
			return []uint64{63, 64, 65, 4095, 4096, 4097, 262143, 262144, 262145, 1<<24 - 1, 1 << 24, 1<<24 + 1}[rng.Intn(12)]
		}
		return uint64(1<<24 + rng.Intn(1<<24)) // beyond the wheel's span
	}
	longRuns := 0
	for len(ops) < nops {
		switch op := rng.Intn(10); {
		case op < 5:
			var free []int
			for i := 0; i < ne; i++ {
				if _, ok := armed[i]; !ok {
					free = append(free, i)
				}
			}
			if len(free) == 0 {
				continue
			}
			i := free[rng.Intn(len(free))]
			deadline := now + delta()
			if rng.Intn(12) == 0 {
				deadline = now - uint64(rng.Intn(1000)) // already past
			}
			armed[i] = deadline
			emit(0, i, deadline, nil)
		case op < 7:
			i := rng.Intn(ne) // armed or not: cancel is total
			delete(armed, i)
			emit(1, i, 0, nil)
		default:
			count := uint64(1 + rng.Intn(70))
			switch rng.Intn(40) {
			case 0, 1, 2:
				count = uint64(100 + rng.Intn(5000))
			case 3:
				count = uint64(70000 + rng.Intn(300000))
			case 4:
				if longRuns < 3 {
					longRuns++
					count = uint64(1<<24 + rng.Intn(1<<22))
				}
			}
			var f []fired
			for i, d := range armed {
				if d < now+count {
					f = append(f, fired{max(d, now), i})
					delete(armed, i)
				}
			}
			now += count
			emit(2, 0, count, f)
		}
	}
	source := intrusiveTestPrelude +
		intrusiveArray("OPS", "u32", ops) + intrusiveArray("ARGA", "u32", argA) + intrusiveArray("VALS", "u64", vals) +
		strings.NewReplacer("NOPS", strconv.Itoa(nops), "NH", strconv.Itoa(nh), "NE", strconv.Itoa(ne), "START", strconv.FormatUint(start, 10)).Replace(intrusiveWheelDriver)
	rows := intrusiveRun(t, "intrusive_wheel", source)
	if len(rows) != nops {
		t.Fatalf("printed %d rows, want %d", len(rows), nops)
	}
	order := func(a, b fired) int {
		if a.tick != b.tick {
			if a.tick < b.tick {
				return -1
			}
			return 1
		}
		return a.i - b.i
	}
	for step, row := range rows {
		e := want[step]
		if len(row) < 3 || (len(row)-3)%2 != 0 || row[0] != uint64(e.op) {
			t.Fatalf("step %d: malformed row %v", step, row)
		}
		var got []fired
		for at := 1; at < len(row)-2; at += 2 {
			got = append(got, fired{row[at], int(row[at+1])})
		}
		// Expiry order within and across ticks must be by tick.
		if !slices.IsSortedFunc(got, func(a, b fired) int {
			if a.tick < b.tick {
				return -1
			}
			if a.tick > b.tick {
				return 1
			}
			return 0
		}) {
			t.Fatalf("step %d: timers expired out of tick order: %v", step, got)
		}
		slices.SortFunc(got, order)
		slices.SortFunc(e.fired, order)
		if !slices.Equal(got, e.fired) {
			t.Fatalf("step %d: expired %v, want %v", step, got, e.fired)
		}
		if mask, at := row[len(row)-2], row[len(row)-1]; mask != e.mask || at != e.now {
			t.Fatalf("step %d: armed mask %b now %d, want %b %d", step, mask, at, e.mask, e.now)
		}
	}
	if longRuns == 0 {
		t.Fatal("trace never ran the wheel through a full revolution")
	}
}

// ---------------------------------------------------------------------------
// Multi-membership: one element index space, four hook arrays. Each element
// can be in the list, the red-black tree, the hash set and the heap at
// once and leaves each independently; an operation on one container must
// not change a hook of another (the frame).
// ---------------------------------------------------------------------------

const intrusiveMultiDriver = `
main: (): i32 {
  link_data: [NH]intrusive.Link
  tree_data: [NH]intrusive.TreeNode
  hash_data: [NE]intrusive.HashNode
  bucket_data: [16]u32
  slot_data: [NH]intrusive.HeapSlot
  pos_data: [NE]u32
  snap_links: [NH]intrusive.Link
  snap_tree: [NH]intrusive.TreeNode
  snap_hash: [NE]intrusive.HashNode
  snap_buckets: [16]u32
  snap_slots: [NH]intrusive.HeapSlot
  snap_pos: [NE]u32
  links: [*]intrusive.Link = span(&link_data)
  tn: [*]intrusive.TreeNode = span(&tree_data)
  hn: [*]intrusive.HashNode = span(&hash_data)
  buckets: [*]u32 = span(&bucket_data)
  slots: [*]intrusive.HeapSlot = span(&slot_data)
  pos: [*]u32 = span(&pos_data)
  intrusive.links_init(links)
  intrusive.tree_init(tn, u32(NE))
  intrusive.hash_buckets_init(buckets)
  intrusive.heap_init(slots)
  intrusive.heap_hooks_init(pos)
  j: u32 = 0
  while j < u32(NE) {
    intrusive.tree_node_init(tn, j, u64(0))
    intrusive.hash_node_init(hn, j, u64(0))
    j = j + u32(1)
  }
  k: u32 = 0
  while k < u32(NOPS) {
    op: u32 = OPS[k]
    a: u32 = ARGA[k]
    key: u64 = KEYS[k]
    j = u32(0)
    while j < u32(NH) {
      snap_links[j] = links[j]
      snap_tree[j] = tn[j]
      snap_slots[j] = slots[j]
      j = j + u32(1)
    }
    j = u32(0)
    while j < u32(NE) {
      snap_hash[j] = hn[j]
      snap_pos[j] = pos[j]
      j = j + u32(1)
    }
    j = u32(0)
    while j < u32(16) {
      snap_buckets[j] = buckets[j]
      j = j + u32(1)
    }
    op == u32(0) ? { intrusive.list_push_back(links, u32(NE), a) }
    op == u32(1) ? { intrusive.list_unlink(links, a) }
    op == u32(2) ? {
      intrusive.tree_node_init(tn, a, key)
      intrusive.rb_insert_equal(tn, u32(NE), a)
    }
    op == u32(3) ? { intrusive.rb_erase(tn, u32(NE), a) }
    op == u32(4) ? {
      intrusive.hash_node_init(hn, a, intrusive.hash_mix(key))
      intrusive.hash_insert(buckets, hn, a)
    }
    op == u32(5) ? { intrusive.hash_erase(buckets, hn, a) }
    op == u32(6) ? { intrusive.heap_push(slots, pos, a, key) }
    op == u32(7) ? { intrusive.heap_erase(slots, pos, a) }
    assert(intrusive.list_validate(links, u32(NE)))
    assert(intrusive.rb_validate(tn, u32(NE)))
    assert(intrusive.hash_validate(buckets, hn))
    assert(intrusive.heap_validate(slots, pos))
    c0: u64 = 0
    c1: u64 = 0
    c2: u64 = 0
    c3: u64 = 0
    j = u32(0)
    while j < u32(NH) {
      links[j].next != snap_links[j].next || links[j].prev != snap_links[j].prev ? { c0 = u64(1) }
      tn[j].key != snap_tree[j].key || tn[j].parent != snap_tree[j].parent || tn[j].left != snap_tree[j].left || tn[j].right != snap_tree[j].right || tn[j].meta != snap_tree[j].meta ? { c1 = u64(1) }
      slots[j].key != snap_slots[j].key || slots[j].node != snap_slots[j].node ? { c3 = u64(1) }
      j = j + u32(1)
    }
    j = u32(0)
    while j < u32(NE) {
      hn[j].hash != snap_hash[j].hash || hn[j].next != snap_hash[j].next || hn[j].prev != snap_hash[j].prev ? { c2 = u64(1) }
      pos[j] != snap_pos[j] ? { c3 = u64(1) }
      j = j + u32(1)
    }
    j = u32(0)
    while j < u32(16) {
      buckets[j] != snap_buckets[j] ? { c2 = u64(1) }
      j = j + u32(1)
    }
    put(c0)
    put(c1)
    put(c2)
    put(c3)
    put(u64(intrusive.list_size(links, u32(NE))))
    i: u32 = intrusive.list_next(links, u32(NE))
    while i != u32(NE) {
      put(u64(i))
      i = intrusive.list_next(links, i)
    }
    put(u64(intrusive.tree_size(tn, u32(NE))))
    i = intrusive.tree_first(tn, u32(NE))
    while i != intrusive.NIL {
      put(u64(i))
      i = intrusive.tree_next(tn, u32(NE), i)
    }
    hm: u64 = 0
    pm: u64 = 0
    j = u32(0)
    while j < u32(NE) {
      intrusive.hash_is_linked(hn, j) ? { hm = hm | (u64(1) << u64(j)) }
      intrusive.heap_contains(pos, j) ? { pm = pm | (u64(1) << u64(j)) }
      j = j + u32(1)
    }
    put(hm)
    put(pm)
    put(u64(intrusive.hash_count(buckets, hn)))
    put(u64(intrusive.heap_size(slots)))
    put(u64(intrusive.heap_top(slots)))
    nl()
    k = k + u32(1)
  }
  0
}
`

func TestE2EStdlibIntrusiveMultiMembership(t *testing.T) {
	skipInShort(t)
	const ne, nops = 32, 6000
	rng := rand.New(rand.NewSource(4004))
	var list []int
	tree := newTreeModel(ne)
	inList, inHash, inHeap := make([]bool, ne), make([]bool, ne), make([]bool, ne)
	heapKey := make([]uint64, ne)
	type expectation struct {
		op         int
		list, tree []int
		hash, heap uint64
		heapMin    uint64
		heapSize   int
	}
	var ops, argA, keys []uint64
	var want []expectation
	mask := func(set []bool) uint64 {
		var m uint64
		for i, in := range set {
			if in {
				m |= 1 << uint(i)
			}
		}
		return m
	}
	pick := func(set []bool, in bool) (int, bool) {
		var out []int
		for i, s := range set {
			if s == in {
				out = append(out, i)
			}
		}
		if len(out) == 0 {
			return 0, false
		}
		return out[rng.Intn(len(out))], true
	}
	emit := func(op, a int, key uint64) {
		ops, argA, keys = append(ops, uint64(op)), append(argA, uint64(a)), append(keys, key)
		e := expectation{op: op, list: slices.Clone(list), hash: mask(inHash), heap: mask(inHeap)}
		for _, entry := range tree.entries {
			e.tree = append(e.tree, entry.idx)
		}
		e.heapMin = ^uint64(0)
		for i, in := range inHeap {
			if in {
				e.heapSize++
				e.heapMin = min(e.heapMin, heapKey[i])
			}
		}
		want = append(want, e)
	}
	for len(ops) < nops {
		key := uint64(rng.Intn(50))
		switch op := rng.Intn(8); op {
		case 0:
			if i, ok := pick(inList, false); ok {
				list, inList[i] = append(list, i), true
				emit(op, i, key)
			}
		case 1:
			if i, ok := pick(inList, true); ok {
				at := slices.Index(list, i)
				list, inList[i] = slices.Delete(list, at, at+1), false
				emit(op, i, key)
			}
		case 2:
			if i, ok := pick(tree.linked, false); ok {
				tree.insertEqual(i, key)
				emit(op, i, key)
			}
		case 3:
			if i, ok := pick(tree.linked, true); ok {
				tree.erase(i)
				emit(op, i, key)
			}
		case 4:
			if i, ok := pick(inHash, false); ok {
				inHash[i] = true
				emit(op, i, key)
			}
		case 5:
			if i, ok := pick(inHash, true); ok {
				inHash[i] = false
				emit(op, i, key)
			}
		case 6:
			if i, ok := pick(inHeap, false); ok {
				inHeap[i], heapKey[i] = true, key
				emit(op, i, key)
			}
		case 7:
			if i, ok := pick(inHeap, true); ok {
				inHeap[i] = false
				emit(op, i, key)
			}
		}
	}
	source := intrusiveTestPrelude +
		intrusiveArray("OPS", "u32", ops) + intrusiveArray("ARGA", "u32", argA) + intrusiveArray("KEYS", "u64", keys) +
		strings.NewReplacer("NOPS", strconv.Itoa(nops), "NH", strconv.Itoa(ne+1), "NE", strconv.Itoa(ne)).Replace(intrusiveMultiDriver)
	rows := intrusiveRun(t, "intrusive_multi", source)
	if len(rows) != nops {
		t.Fatalf("printed %d rows, want %d", len(rows), nops)
	}
	sawAllFour := false
	for step, row := range rows {
		e := want[step]
		r := &rowReader{t: t, row: row, step: step}
		changed := [4]uint64{r.next(), r.next(), r.next(), r.next()}
		gotList, gotTree := r.seq(), r.seq()
		hashMask, heapMask, hashCount, heapSize, heapTop := r.next(), r.next(), r.next(), int(r.next()), r.next()
		r.end()
		// The frame: only the operated container's hooks changed.
		for group := range changed {
			if wantChanged := uint64(0); group == e.op/2 {
				wantChanged = 1
				if changed[group] != wantChanged {
					t.Fatalf("step %d op %d: its own hooks did not change", step, e.op)
				}
			} else if changed[group] != 0 {
				t.Fatalf("step %d op %d: hooks of container %d changed", step, e.op, group)
			}
		}
		if !slices.Equal(gotList, e.list) {
			t.Fatalf("step %d op %d: list %v, want %v", step, e.op, gotList, e.list)
		}
		if !slices.Equal(gotTree, e.tree) {
			t.Fatalf("step %d op %d: tree %v, want %v", step, e.op, gotTree, e.tree)
		}
		if hashMask != e.hash || heapMask != e.heap || hashCount != uint64(popcount(e.hash)) || heapSize != e.heapSize {
			t.Fatalf("step %d op %d: hash %b (%d) heap %b (%d), want %b %b (%d)", step, e.op, hashMask, hashCount, heapMask, heapSize, e.hash, e.heap, e.heapSize)
		}
		if e.heapSize == 0 {
			if heapTop != intrusiveNil {
				t.Fatalf("step %d: empty heap has top %d", step, heapTop)
			}
		} else if heapTop >= ne || heapMask&(1<<heapTop) == 0 {
			t.Fatalf("step %d: heap top %d is not a member", step, heapTop)
		}
		// An element in all four containers at once is the point.
		all := e.hash & e.heap
		for _, i := range e.list {
			if all&(1<<uint(i)) != 0 && slices.Contains(e.tree, i) {
				sawAllFour = true
			}
		}
	}
	if !sawAllFour {
		t.Fatal("no element was ever in all four containers at once")
	}
}

func popcount(x uint64) int {
	n := 0
	for ; x != 0; x &= x - 1 {
		n++
	}
	return n
}

// ---------------------------------------------------------------------------
// The package through both realizations, with every safe-mode error path
// and its unchanged-on-failure frame spelled out.
// ---------------------------------------------------------------------------

const intrusivePackageProgram = `package main

import("intrusive")

err: (e: intrusive.Error): u32 = e ?
  | .OutOfBounds => u32(1)
  | .AlreadyLinked => u32(2)
  | .NotLinked => u32(3)
  | .Empty => u32(4)
  | .Duplicate => u32(5)
  | .Full => u32(6)

// code: Ok(v) is v; an Err is 1000 plus the constructor's number.
code: (r: Result[u32, intrusive.Error]): u32 = r ?
  | .Ok(v) => v
  | .Err(e) => u32(1000) + err(e)

lists: (): Bool {
  hooks: [8]intrusive.Link
  links: [*]intrusive.Link = span(&hooks)
  intrusive.links_init(links)
  // Sentinels 6 and 7; elements 0..5.
  ok: Bool = code(intrusive.list_try_push_back(links, u32(6), u32(0))) == u32(0)
  ok = ok && code(intrusive.list_try_push_back(links, u32(6), u32(1))) == u32(1)
  ok = ok && code(intrusive.list_try_push_front(links, u32(6), u32(2))) == u32(2)
  ok = ok && code(intrusive.list_try_insert_before(links, u32(0), u32(3))) == u32(3)
  ok = ok && code(intrusive.list_try_insert_after(links, u32(0), u32(4))) == u32(4)
  // 2 3 0 4 1
  ok = ok && intrusive.list_size(links, u32(6)) == u32(5) && intrusive.list_validate(links, u32(6))
  ok = ok && intrusive.list_front(links, u32(6)) == u32(2) && intrusive.list_back(links, u32(6)) == u32(1)
  ok = ok && intrusive.list_next(links, u32(3)) == u32(0) && intrusive.list_prev(links, u32(4)) == u32(0)
  before: intrusive.Link = links[0]
  // Double insertion, into the same list and into another, is detected.
  ok = ok && code(intrusive.list_try_push_back(links, u32(6), u32(0))) == u32(1002)
  ok = ok && code(intrusive.list_try_push_front(links, u32(7), u32(0))) == u32(1002)
  ok = ok && code(intrusive.list_try_insert_after(links, u32(0), u32(0))) == u32(1002)
  ok = ok && code(intrusive.list_try_push_back(links, u32(6), u32(8))) == u32(1001)
  ok = ok && code(intrusive.list_try_push_back(links, u32(8), u32(5))) == u32(1001)
  ok = ok && code(intrusive.list_try_erase(links, u32(5))) == u32(1003)
  ok = ok && code(intrusive.list_try_erase(links, u32(9))) == u32(1001)
  ok = ok && code(intrusive.list_try_pop_front(links, u32(7))) == u32(1004)
  ok = ok && code(intrusive.list_try_pop_back(links, u32(7))) == u32(1004)
  ok = ok && code(intrusive.list_try_pop_front(links, u32(8))) == u32(1001)
  ok = ok && links[0].next == before.next && links[0].prev == before.prev
  ok = ok && intrusive.list_size(links, u32(6)) == u32(5) && intrusive.list_is_empty(links, u32(7))
  // Erase resets the hook, so a second erase is detected.
  ok = ok && code(intrusive.list_try_erase(links, u32(0))) == u32(0) && !intrusive.list_is_linked(links, u32(0))
  ok = ok && code(intrusive.list_try_erase(links, u32(0))) == u32(1003)
  // Auto-unlink: an element leaves knowing only its own hook; on an
  // unlinked hook it does nothing.
  intrusive.list_unlink(links, u32(4))
  intrusive.list_unlink(links, u32(4))
  ok = ok && intrusive.list_size(links, u32(6)) == u32(3)
  // Splice the rest onto the other list and reverse it: 1 3 2.
  intrusive.list_splice(links, u32(7), u32(6))
  intrusive.list_reverse(links, u32(7))
  ok = ok && intrusive.list_is_empty(links, u32(6))
  ok = ok && code(intrusive.list_try_pop_front(links, u32(7))) == u32(1)
  ok = ok && code(intrusive.list_try_pop_back(links, u32(7))) == u32(2)
  ok = ok && intrusive.list_pop_front(links, u32(7)) == u32(3)
  ok = ok && intrusive.list_pop_front(links, u32(7)) == intrusive.NIL
  ok
}

sorting: (): Bool {
  hooks: [9]intrusive.Link
  keys: [9]u64 = [5, 1, 4, 1, 5, 9, 2, 6, 0]
  links: [*]intrusive.Link = span(&hooks)
  intrusive.links_init(links)
  i: u32 = 0
  while i < u32(8) {
    intrusive.list_push_back(links, u32(8), i)
    i = i + u32(1)
  }
  intrusive.list_sort(links, view(&keys), u32(8))
  // Stable: 1 3 6 2 0 4 7 5 (the equal keys keep their order).
  ok: Bool = intrusive.list_is_sorted(links, view(&keys), u32(8)) && intrusive.list_validate(links, u32(8))
  ok = ok && intrusive.list_pop_front(links, u32(8)) == u32(1) && intrusive.list_pop_front(links, u32(8)) == u32(3)
  ok = ok && intrusive.list_pop_front(links, u32(8)) == u32(6) && intrusive.list_pop_front(links, u32(8)) == u32(2)
  ok = ok && intrusive.list_pop_front(links, u32(8)) == u32(0) && intrusive.list_pop_front(links, u32(8)) == u32(4)
  ok
}

singly: (): Bool {
  next_data: [6]u32
  queue_data: [1]intrusive.Queue
  next: [*]u32 = span(&next_data)
  q: [*]intrusive.Queue = span(&queue_data)
  intrusive.forward_links_init(next)
  ok: Bool = code(intrusive.forward_try_push_front(next, u32(5), u32(0))) == u32(0)
  ok = ok && code(intrusive.forward_try_insert_after(next, u32(0), u32(1))) == u32(1)
  ok = ok && code(intrusive.forward_try_push_front(next, u32(5), u32(0))) == u32(1002)
  ok = ok && code(intrusive.forward_try_push_front(next, u32(5), u32(6))) == u32(1001)
  ok = ok && intrusive.forward_size(next, u32(5)) == u32(2) && intrusive.forward_validate(next, u32(5))
  intrusive.forward_reverse(next, u32(5))
  ok = ok && code(intrusive.forward_try_pop_front(next, u32(5))) == u32(1)
  ok = ok && intrusive.forward_erase(next, u32(5), u32(0)) && !intrusive.forward_erase(next, u32(5), u32(0))
  ok = ok && code(intrusive.forward_try_pop_front(next, u32(5))) == u32(1004)
  // The same hook array now carries a FIFO queue.
  intrusive.queue_init(q)
  ok = ok && code(intrusive.queue_try_push_back(q, next, u32(2))) == u32(2)
  ok = ok && code(intrusive.queue_try_push_back(q, next, u32(3))) == u32(3)
  ok = ok && code(intrusive.queue_try_push_back(q, next, u32(2))) == u32(1002)
  ok = ok && code(intrusive.queue_try_push_back(q, next, u32(6))) == u32(1001)
  ok = ok && intrusive.queue_validate(q, next) && intrusive.queue_size(q, next) == u32(2)
  ok = ok && code(intrusive.queue_try_pop_front(q, next)) == u32(2)
  ok = ok && code(intrusive.queue_try_pop_front(q, next)) == u32(3)
  ok = ok && code(intrusive.queue_try_pop_front(q, next)) == u32(1004)
  ok
}

trees: (): Bool {
  hooks: [8]intrusive.TreeNode
  nodes: [*]intrusive.TreeNode = span(&hooks)
  intrusive.tree_init(nodes, u32(7))
  i: u32 = 0
  while i < u32(6) {
    intrusive.tree_node_init(nodes, i, u64(10) * u64(i % u32(3)))
    i = i + u32(1)
  }
  // Keys 0 10 20 0 10 20.
  ok: Bool = code(intrusive.rb_try_insert_unique(nodes, u32(7), u32(0))) == u32(0)
  ok = ok && code(intrusive.rb_try_insert_unique(nodes, u32(7), u32(1))) == u32(1)
  ok = ok && code(intrusive.rb_try_insert_unique(nodes, u32(7), u32(2))) == u32(2)
  before: intrusive.TreeNode = nodes[1]
  ok = ok && code(intrusive.rb_try_insert_unique(nodes, u32(7), u32(3))) == u32(1005)
  ok = ok && !intrusive.tree_is_linked(nodes, u32(3))
  ok = ok && code(intrusive.rb_try_insert_equal(nodes, u32(7), u32(1))) == u32(1002)
  ok = ok && code(intrusive.rb_try_insert_equal(nodes, u32(7), u32(7))) == u32(1002)
  ok = ok && code(intrusive.rb_try_insert_equal(nodes, u32(7), u32(8))) == u32(1001)
  ok = ok && code(intrusive.rb_try_insert_equal(nodes, u32(9), u32(4))) == u32(1001)
  ok = ok && code(intrusive.rb_try_erase(nodes, u32(7), u32(4))) == u32(1003)
  ok = ok && code(intrusive.rb_try_erase(nodes, u32(7), u32(8))) == u32(1001)
  ok = ok && nodes[1].parent == before.parent && nodes[1].left == before.left && nodes[1].right == before.right && nodes[1].meta == before.meta
  ok = ok && intrusive.tree_size(nodes, u32(7)) == u32(3) && intrusive.rb_validate(nodes, u32(7))
  ok = ok && code(intrusive.rb_try_insert_equal(nodes, u32(7), u32(4))) == u32(4)
  // In order: 0(0) 1(10) 4(10) 2(20).
  ok = ok && intrusive.tree_first(nodes, u32(7)) == u32(0) && intrusive.tree_last(nodes, u32(7)) == u32(2)
  ok = ok && intrusive.tree_next(nodes, u32(7), u32(1)) == u32(4) && intrusive.tree_prev(nodes, u32(7), u32(2)) == u32(4)
  ok = ok && intrusive.tree_next(nodes, u32(7), u32(2)) == intrusive.NIL
  ok = ok && intrusive.tree_lower_bound(nodes, u32(7), u64(10)) == u32(1)
  ok = ok && intrusive.tree_upper_bound(nodes, u32(7), u64(10)) == u32(2)
  ok = ok && intrusive.tree_lower_bound(nodes, u32(7), u64(21)) == intrusive.NIL
  ok = ok && intrusive.tree_find(nodes, u32(7), u64(20)) == u32(2) && intrusive.tree_find(nodes, u32(7), u64(15)) == intrusive.NIL
  ok = ok && code(intrusive.rb_try_erase(nodes, u32(7), u32(1))) == u32(1) && !intrusive.tree_is_linked(nodes, u32(1))
  ok = ok && code(intrusive.rb_try_erase(nodes, u32(7), u32(1))) == u32(1003)
  ok = ok && intrusive.rb_validate(nodes, u32(7)) && intrusive.tree_height(nodes, u32(7)) == u32(2)
  ok
}

balanced: (): Bool {
  hooks: [41]intrusive.TreeNode
  nodes: [*]intrusive.TreeNode = span(&hooks)
  intrusive.tree_init(nodes, u32(40))
  ok: Bool = true
  i: u32 = 0
  while i < u32(40) {
    // Sorted keys: the worst case for an unbalanced tree.
    intrusive.tree_node_init(nodes, i, u64(i))
    ok = ok && code(intrusive.rb_try_insert_equal(nodes, u32(40), i)) == i
    i = i + u32(1)
  }
  ok = ok && intrusive.rb_validate(nodes, u32(40)) && intrusive.tree_height(nodes, u32(40)) <= u32(10)
  i = u32(0)
  while i < u32(40) {
    x: u32 = (i * u32(7)) % u32(40)
    ok = ok && code(intrusive.rb_try_erase(nodes, u32(40), x)) == x && intrusive.rb_validate(nodes, u32(40))
    i = i + u32(1)
  }
  ok && intrusive.tree_is_empty(nodes, u32(40))
}

hashing: (): Bool {
  bucket_data: [4]u32
  grown_data: [16]u32
  hooks: [6]intrusive.HashNode
  buckets: [*]u32 = span(&bucket_data)
  grown: [*]u32 = span(&grown_data)
  nodes: [*]intrusive.HashNode = span(&hooks)
  intrusive.hash_buckets_init(buckets)
  intrusive.hash_buckets_init(grown)
  i: u32 = 0
  while i < u32(6) {
    intrusive.hash_node_init(nodes, i, intrusive.hash_mix(u64(i % u32(4))))
    i = i + u32(1)
  }
  ok: Bool = code(intrusive.hash_try_insert_unique(buckets, nodes, u32(0))) == u32(0)
  ok = ok && code(intrusive.hash_try_insert_unique(buckets, nodes, u32(1))) == u32(1)
  ok = ok && code(intrusive.hash_try_insert_unique(buckets, nodes, u32(2))) == u32(2)
  ok = ok && code(intrusive.hash_try_insert_unique(buckets, nodes, u32(3))) == u32(3)
  ok = ok && code(intrusive.hash_try_insert_unique(buckets, nodes, u32(4))) == u32(1005)
  ok = ok && code(intrusive.hash_try_insert(buckets, nodes, u32(1))) == u32(1002)
  ok = ok && code(intrusive.hash_try_insert(buckets, nodes, u32(6))) == u32(1001)
  ok = ok && code(intrusive.hash_try_erase(buckets, nodes, u32(4))) == u32(1003)
  ok = ok && code(intrusive.hash_try_erase(buckets, nodes, u32(6))) == u32(1001)
  ok = ok && code(intrusive.hash_try_insert(buckets, nodes, u32(4))) == u32(4)
  ok = ok && intrusive.hash_count(buckets, nodes) == u32(5) && intrusive.hash_validate(buckets, nodes)
  ok = ok && intrusive.hash_find(buckets, nodes, intrusive.hash_mix(u64(0))) == u32(4)
  ok = ok && intrusive.hash_find_next(nodes, u32(4)) == u32(0) && intrusive.hash_find_next(nodes, u32(0)) == intrusive.NIL
  ok = ok && intrusive.hash_find(buckets, nodes, intrusive.hash_mix(u64(9))) == intrusive.NIL
  // Rehash into the larger array one bucket at a time; lookups keep
  // working between the steps.
  cursor: u32 = 0
  while cursor < u32(4) {
    cursor = intrusive.hash_rehash_step(buckets, grown, nodes, cursor, u32(1))
    ok = ok && intrusive.hash_split_find(buckets, grown, nodes, cursor, intrusive.hash_mix(u64(3))) == u32(3)
    ok = ok && intrusive.hash_count(buckets, nodes) + intrusive.hash_count(grown, nodes) == u32(5)
  }
  ok = ok && intrusive.hash_count(buckets, nodes) == u32(0) && intrusive.hash_validate(grown, nodes)
  ok = ok && code(intrusive.hash_try_erase(grown, nodes, u32(0))) == u32(0) && !intrusive.hash_is_linked(nodes, u32(0))
  ok = ok && intrusive.hash_find(grown, nodes, intrusive.hash_mix(u64(0))) == u32(4)
  ok
}

heaps: (): Bool {
  slot_data: [4]intrusive.HeapSlot
  pos_data: [6]u32
  slots: [*]intrusive.HeapSlot = span(&slot_data)
  pos: [*]u32 = span(&pos_data)
  intrusive.heap_init(slots)
  ok: Bool = code(intrusive.heap_try_pop(slots, pos)) == u32(1004)
  ok = ok && code(intrusive.heap_try_push(slots, pos, u32(0), u64(50))) == u32(0)
  ok = ok && code(intrusive.heap_try_push(slots, pos, u32(1), u64(30))) == u32(1)
  ok = ok && code(intrusive.heap_try_push(slots, pos, u32(2), u64(40))) == u32(2)
  // Capacity is len(slots) - 1.
  ok = ok && code(intrusive.heap_try_push(slots, pos, u32(3), u64(10))) == u32(1006)
  ok = ok && code(intrusive.heap_try_push(slots, pos, u32(1), u64(10))) == u32(1002)
  ok = ok && code(intrusive.heap_try_push(slots, pos, u32(6), u64(10))) == u32(1001)
  ok = ok && code(intrusive.heap_try_erase(slots, pos, u32(3))) == u32(1003)
  ok = ok && code(intrusive.heap_try_update(slots, pos, u32(3), u64(1))) == u32(1003)
  ok = ok && code(intrusive.heap_try_update(slots, pos, u32(7), u64(1))) == u32(1001)
  ok = ok && intrusive.heap_size(slots) == u32(3) && intrusive.heap_top(slots) == u32(1) && intrusive.heap_validate(slots, pos)
  // Decrease-key and erase by handle.
  intrusive.heap_decrease_key(slots, pos, u32(0), u64(20))
  ok = ok && intrusive.heap_top(slots) == u32(0) && intrusive.heap_key(slots, pos, u32(0)) == u64(20)
  ok = ok && code(intrusive.heap_try_update(slots, pos, u32(0), u64(60))) == u32(0) && intrusive.heap_top(slots) == u32(1)
  ok = ok && code(intrusive.heap_try_erase(slots, pos, u32(1))) == u32(1) && !intrusive.heap_contains(pos, u32(1))
  ok = ok && intrusive.heap_validate(slots, pos)
  ok = ok && code(intrusive.heap_try_pop(slots, pos)) == u32(2) && code(intrusive.heap_try_pop(slots, pos)) == u32(0)
  ok = ok && intrusive.heap_is_empty(slots) && intrusive.heap_top(slots) == intrusive.NIL
  ok
}

wheels: (): Bool {
  link_data: [262]intrusive.Link
  deadline_data: [4]u64
  wheel_data: [1]intrusive.Wheel
  links: [*]intrusive.Link = span(&link_data)
  deadlines: [*]u64 = span(&deadline_data)
  w: [*]intrusive.Wheel = span(&wheel_data)
  intrusive.links_init(links)
  // Timers 0..3, the wheel's sentinels from 4, the expired list at 261.
  intrusive.wheel_init(w, links, u32(4), u64(60))
  intrusive.wheel_add(w, links, deadlines, u32(0), u64(62))
  intrusive.wheel_add(w, links, deadlines, u32(1), u64(130))
  intrusive.wheel_add(w, links, deadlines, u32(2), u64(130))
  intrusive.wheel_add(w, links, deadlines, u32(3), u64(5000))
  intrusive.wheel_cancel(links, u32(2))
  ok: Bool = true
  fired: u32 = 0
  while intrusive.wheel_now(w) < u64(200) {
    now: u64 = intrusive.wheel_now(w)
    intrusive.wheel_tick(w, links, deadlines, u32(261))
    x: u32 = intrusive.list_pop_front(links, u32(261))
    while x != intrusive.NIL {
      ok = ok && deadlines[x] == now
      fired = fired + u32(1)
      x = intrusive.list_pop_front(links, u32(261))
    }
  }
  ok && fired == u32(2) && intrusive.list_is_linked(links, u32(3)) && !intrusive.list_is_linked(links, u32(2))
}

// A tree ordered by position alone, with select, rank and weights.
positions: (): Bool {
  hooks: [9]intrusive.TreeNode
  nodes: [*]intrusive.TreeNode = span(&hooks)
  intrusive.tree_init(nodes, u32(8))
  i: u32 = 0
  while i < u32(8) {
    intrusive.tree_node_init(nodes, i, u64(0))
    i = i + u32(1)
  }
  // Build the sequence 3 0 2 1 4 by position.
  intrusive.rb_link_after(nodes, u32(8), intrusive.NIL, u32(0))
  intrusive.rb_link_after(nodes, u32(8), u32(0), u32(1))
  intrusive.rb_link_before(nodes, u32(8), u32(1), u32(2))
  intrusive.rb_link_after(nodes, u32(8), intrusive.NIL, u32(3))
  intrusive.rb_link_before(nodes, u32(8), intrusive.NIL, u32(4))
  ok: Bool = intrusive.rb_validate(nodes, u32(8)) && intrusive.tree_total_weight(nodes, u32(8)) == u32(5)
  ok = ok && intrusive.tree_select(nodes, u32(8), u32(0)) == u32(3) && intrusive.tree_select(nodes, u32(8), u32(1)) == u32(0)
  ok = ok && intrusive.tree_select(nodes, u32(8), u32(2)) == u32(2) && intrusive.tree_select(nodes, u32(8), u32(3)) == u32(1)
  ok = ok && intrusive.tree_select(nodes, u32(8), u32(4)) == u32(4) && intrusive.tree_select(nodes, u32(8), u32(5)) == intrusive.NIL
  ok = ok && intrusive.tree_rank(nodes, u32(8), u32(3)) == u32(0) && intrusive.tree_rank(nodes, u32(8), u32(1)) == u32(3)
  // Hide element 2: positions now count 3 0 1 4.
  intrusive.tree_set_weight(nodes, u32(8), u32(2), u32(0))
  ok = ok && intrusive.rb_validate(nodes, u32(8)) && intrusive.tree_total_weight(nodes, u32(8)) == u32(4)
  ok = ok && intrusive.tree_select(nodes, u32(8), u32(2)) == u32(1) && intrusive.tree_rank(nodes, u32(8), u32(1)) == u32(2)
  ok = ok && intrusive.tree_rank(nodes, u32(8), u32(2)) == u32(2) && intrusive.tree_weight(nodes, u32(2)) == u32(0)
  // Erase keeps the counts: 3 2 1 4 with 2 hidden.
  intrusive.rb_erase(nodes, u32(8), u32(0))
  ok = ok && intrusive.rb_validate(nodes, u32(8)) && intrusive.tree_total_weight(nodes, u32(8)) == u32(3)
  ok && intrusive.tree_select(nodes, u32(8), u32(1)) == u32(1) && intrusive.tree_rank(nodes, u32(8), u32(4)) == u32(2)
}

main: (): i32 {
  lists() && sorting() && singly() && trees() && balanced() && positions() && hashing() && heaps() && wheels() ? 42 | 1
}
`

func TestE2EStdlibIntrusivePackage(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/intrusive-package\noak 0.1.0\n",
		"main.oak": intrusivePackageProgram,
	})
	comp := New().WithPackageDir(root)
	output, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	// The package allocates nothing and pulls in no other library package.
	for _, forbidden := range []string{"malloc(", "calloc(", "realloc(", "OAK_UNSUPPORTED", "oak_strings__", "oak_json__", "oak_random__"} {
		if strings.Contains(output, forbidden) {
			t.Fatalf("intrusive package emitted forbidden %q", forbidden)
		}
	}
	if got := intrusiveInterpret(t, "intrusive-package-interp", intrusivePackageProgram); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	if code, abnormal := buildPackageAndRun(t, comp); abnormal || code != 42 {
		t.Fatalf("compiled intrusive package exited (%d, abnormal=%v)", code, abnormal)
	}
}

// Normal mode has no checks of its own, but it cannot touch memory outside
// the hook array: an out-of-range index traps.
func TestE2EStdlibIntrusiveNormalModeTraps(t *testing.T) {
	for name, body := range map[string]string{
		"list push":   "hooks: [4]intrusive.Link\n  links: [*]intrusive.Link = span(&hooks)\n  intrusive.links_init(links)\n  intrusive.list_push_back(links, u32(3), u32(4))",
		"list erase":  "hooks: [4]intrusive.Link\n  links: [*]intrusive.Link = span(&hooks)\n  intrusive.links_init(links)\n  intrusive.list_erase(links, u32(9))",
		"stale link":  "hooks: [4]intrusive.Link\n  links: [*]intrusive.Link = span(&hooks)\n  intrusive.links_init(links)\n  links[1].next = u32(77)\n  intrusive.list_erase(links, u32(1))",
		"tree insert": "hooks: [4]intrusive.TreeNode\n  nodes: [*]intrusive.TreeNode = span(&hooks)\n  intrusive.tree_init(nodes, u32(3))\n  intrusive.rb_insert_equal(nodes, u32(3), u32(4))",
		"hash insert": "bucket_data: [4]u32\n  hooks: [4]intrusive.HashNode\n  buckets: [*]u32 = span(&bucket_data)\n  intrusive.hash_buckets_init(buckets)\n  intrusive.hash_insert(buckets, span(&hooks), u32(4))",
		"heap full":   "slot_data: [2]intrusive.HeapSlot\n  pos_data: [4]u32\n  slots: [*]intrusive.HeapSlot = span(&slot_data)\n  pos: [*]u32 = span(&pos_data)\n  intrusive.heap_init(slots)\n  intrusive.heap_push(slots, pos, u32(0), u64(1))\n  intrusive.heap_push(slots, pos, u32(1), u64(2))",
	} {
		t.Run(name, func(t *testing.T) {
			root := writeModule(t, map[string]string{
				"oak.mod":  "module example.com/intrusive-trap\noak 0.1.0\n",
				"main.oak": "package main\nimport(\"intrusive\")\nmain: (): i32 {\n  " + body + "\n  0\n}\n",
			})
			if _, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); !abnormal {
				t.Fatal("an out-of-range index in normal mode must trap")
			}
		})
	}
}

// The legacy prelude's intrusive structures stay as they were: the new
// package is separate, and a program can use both.
func TestE2EStdlibIntrusiveBesideLegacyPrelude(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": "module example.com/intrusive-legacy\noak 0.1.0\n",
		"main.oak": `package main

import(std)
import("intrusive")

Task: type = struct { value: u32, dlist: DListHook }

main: (): i32 {
  pool: [4]Task
  state: [1]IntrusiveCursor
  nodes: [*]Task = span(&pool)
  legacy: [*]IntrusiveCursor = span(&state)
  intrusive_init(legacy, u32(1))
  pushed: Result[u32, CollectionError] = dlist_push_back(legacy, nodes, u32(2))
  first: u32 = pushed ? | .Ok(i) => i | .Err(e) => u32(99)

  hooks: [5]intrusive.Link
  links: [*]intrusive.Link = span(&hooks)
  intrusive.links_init(links)
  intrusive.list_push_back(links, u32(4), u32(2))
  second: u32 = intrusive.list_pop_front(links, u32(4))
  first == u32(2) && second == u32(2) && legacy[0].count == u32(1) ? 42 | 1
}
`,
	})
	if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); abnormal || code != 42 {
		t.Fatalf("legacy prelude beside the intrusive package exited (%d, abnormal=%v)", code, abnormal)
	}
}
