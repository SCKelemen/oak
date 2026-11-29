package compiler

import (
	"fmt"
	"math"
	"math/rand"
	"slices"
	"strconv"
	"strings"
	"testing"
)

// The ordered tree of the intrusive package: a red-black tree over a
// search-tree core. The model is a slice of (key, element) kept sorted by
// key with equal keys in insertion order. After every operation the Oak
// driver asserts the kind's validate function and prints the in-order
// walk in both directions and every hook's raw fields; this file rebuilds
// the tree from the raw fields and checks the search-tree order, the
// parent links, the cached minimum and size, and the kind's balance
// invariant on its own, with the height bound that invariant implies.

const intrusiveTreeDriver = `
main: (): i32 {
  hooks: [NH]intrusive.TreeNode
  snap: [NH]intrusive.TreeNode
  nodes: [*]intrusive.TreeNode = span(&hooks)
  j: u32 = 0
  while j < u32(NH) {
    intrusive.tree_node_init(nodes, j, u64(0))
    j = j + u32(1)
  }
  intrusive.tree_init(nodes, u32(NE))
  intrusive.tree_init(nodes, u32(NE) + u32(1))
  k: u32 = 0
  while k < u32(NOPS) {
    op: u32 = OPS[k]
    a: u32 = ARGA[k]
    hh: u32 = ARGB[k]
    key: u64 = KEYS[k]
    op == u32(0) || op == u32(1) ? { NODEINIT }
    op >= u32(6) && op <= u32(7) && a < u32(NE) ? {
      !intrusive.tree_is_linked(nodes, a) ? { NODEINIT }
    }
    j = u32(0)
    while j < u32(NH) {
      snap[j] = nodes[j]
      j = j + u32(1)
    }
    r: u64 = 0
    op == u32(0) ? { intrusive.KIND_insert_equal(nodes, u32(NE), a) }
    op == u32(1) ? { r = u64(intrusive.KIND_insert_unique(nodes, u32(NE), a)) }
    op == u32(2) ? { intrusive.KIND_erase(nodes, u32(NE), a) }
    op == u32(3) ? { r = u64(intrusive.tree_find(nodes, u32(NE), key)) }
    op == u32(4) ? { r = u64(intrusive.tree_lower_bound(nodes, u32(NE), key)) }
    op == u32(5) ? { r = u64(intrusive.tree_upper_bound(nodes, u32(NE), key)) }
    op == u32(6) ? { r = res(intrusive.KIND_try_insert_equal(nodes, hh, a)) }
    op == u32(7) ? { r = res(intrusive.KIND_try_insert_unique(nodes, hh, a)) }
    op == u32(8) ? { r = res(intrusive.KIND_try_erase(nodes, hh, a)) }
    assert(intrusive.KIND_validate(nodes, u32(NE)))
    assert(intrusive.KIND_validate(nodes, u32(NE) + u32(1)))
    assert(intrusive.tree_is_empty(nodes, u32(NE) + u32(1)))
    changed: u64 = 0
    j = u32(0)
    while j < u32(NH) {
      nodes[j].key != snap[j].key || nodes[j].parent != snap[j].parent || nodes[j].left != snap[j].left || nodes[j].right != snap[j].right || nodes[j].meta != snap[j].meta ? { changed = u64(1) }
      j = j + u32(1)
    }
    put(r)
    put(changed)
    put(u64(intrusive.tree_size(nodes, u32(NE))))
    put(u64(intrusive.tree_height(nodes, u32(NE))))
    put(u64(intrusive.tree_root(nodes, u32(NE))))
    put(u64(intrusive.tree_first(nodes, u32(NE))))
    put(u64(intrusive.tree_last(nodes, u32(NE))))
    put(intrusive.tree_is_empty(nodes, u32(NE)) ? u64(1) | u64(0))
    put(u64(intrusive.tree_size(nodes, u32(NE))))
    i: u32 = intrusive.tree_first(nodes, u32(NE))
    while i != intrusive.NIL {
      put(u64(i))
      i = intrusive.tree_next(nodes, u32(NE), i)
    }
    put(u64(intrusive.tree_size(nodes, u32(NE))))
    i = intrusive.tree_last(nodes, u32(NE))
    while i != intrusive.NIL {
      put(u64(i))
      i = intrusive.tree_prev(nodes, u32(NE), i)
    }
    j = u32(0)
    while j <= u32(NE) {
      put(nodes[j].key)
      put(u64(nodes[j].parent))
      put(u64(nodes[j].left))
      put(u64(nodes[j].right))
      put(u64(nodes[j].meta))
      j = j + u32(1)
    }
    nl()
    k = k + u32(1)
  }
  0
}
`

type treeEntry struct {
	key uint64
	idx int
}

// treeModel is the sorted multiset model.
type treeModel struct {
	ne      int
	entries []treeEntry
	keyOf   []uint64
	linked  []bool
}

func newTreeModel(ne int) *treeModel {
	return &treeModel{ne: ne, keyOf: make([]uint64, ne), linked: make([]bool, ne)}
}

func (m *treeModel) lowerBound(key uint64) int {
	at, _ := slices.BinarySearchFunc(m.entries, key, func(e treeEntry, k uint64) int {
		if e.key < k {
			return -1
		}
		return 1 // never "found": the result is the first entry not below key
	})
	return at
}

func (m *treeModel) upperBound(key uint64) int {
	at, _ := slices.BinarySearchFunc(m.entries, key, func(e treeEntry, k uint64) int {
		if e.key <= k {
			return -1
		}
		return 1
	})
	return at
}

func (m *treeModel) insertEqual(i int, key uint64) {
	m.entries = slices.Insert(m.entries, m.upperBound(key), treeEntry{key, i})
	m.keyOf[i] = key
	m.linked[i] = true
}

func (m *treeModel) contains(key uint64) bool {
	at := m.lowerBound(key)
	return at < len(m.entries) && m.entries[at].key == key
}

func (m *treeModel) erase(i int) {
	at := slices.IndexFunc(m.entries, func(e treeEntry) bool { return e.idx == i })
	m.entries = slices.Delete(m.entries, at, at+1)
	m.linked[i] = false
}

func (m *treeModel) at(position int) uint64 {
	if position >= len(m.entries) {
		return intrusiveNil
	}
	return uint64(m.entries[position].idx)
}

func (m *treeModel) pick(rng *rand.Rand, linked bool) (int, bool) {
	var set []int
	for i, l := range m.linked {
		if l == linked {
			set = append(set, i)
		}
	}
	if len(set) == 0 {
		return 0, false
	}
	return set[rng.Intn(len(set))], true
}

// treeTrace collects operations and the model's state after each.
type treeTrace struct {
	m               *treeModel
	ops, argA, argB []uint64
	keys            []uint64
	want            []treeExpectation
}

type treeExpectation struct {
	op        int
	arg       int
	key       uint64
	result    uint64
	check     int // 0 none, 1 exact result, 2 find (any element with the key, or NIL), 3 duplicate of unique insert
	unchanged bool
	order     []int
	linked    []bool
}

func (tr *treeTrace) emit(op, a, hh int, key, result uint64, check int, unchanged bool) {
	tr.ops = append(tr.ops, uint64(op))
	tr.argA = append(tr.argA, uint64(a))
	tr.argB = append(tr.argB, uint64(hh))
	tr.keys = append(tr.keys, key)
	e := treeExpectation{op: op, arg: a, key: key, result: result, check: check, unchanged: unchanged, linked: slices.Clone(tr.m.linked)}
	for _, entry := range tr.m.entries {
		e.order = append(e.order, entry.idx)
	}
	tr.want = append(tr.want, e)
}

func (tr *treeTrace) insertEqual(i int, key uint64) {
	tr.m.insertEqual(i, key)
	tr.emit(0, i, tr.m.ne, key, 0, 0, false)
}

func (tr *treeTrace) insertUnique(i int, key uint64) {
	if tr.m.contains(key) {
		tr.emit(1, i, tr.m.ne, key, 0, 3, false)
		return
	}
	tr.m.insertEqual(i, key)
	tr.emit(1, i, tr.m.ne, key, uint64(i), 1, false)
}

func (tr *treeTrace) erase(i int) {
	tr.m.erase(i)
	tr.emit(2, i, tr.m.ne, 0, 0, 0, false)
}

func (tr *treeTrace) queries(key uint64) {
	tr.emit(3, 0, tr.m.ne, key, 0, 2, true)
	tr.emit(4, 0, tr.m.ne, key, tr.m.at(tr.m.lowerBound(key)), 1, true)
	tr.emit(5, 0, tr.m.ne, key, tr.m.at(tr.m.upperBound(key)), 1, true)
}

// checkTreeDump rebuilds the tree from the raw hook fields and checks the
// structure and the kind's balance invariant; it returns the in-order
// elements and the height.
func checkTreeDump(t *testing.T, step int, kind string, ne int, key []uint64, parent, left, right, meta []int) ([]int, int) {
	t.Helper()
	h := ne
	var order []int
	fail := func(format string, args ...any) {
		t.Helper()
		t.Fatalf("step %d (%s): %s", step, kind, fmt.Sprintf(format, args...))
	}
	visited := make([]bool, ne+1)
	// walk returns (height, black height).
	var walk func(x, up int) (int, int)
	walk = func(x, up int) (int, int) {
		if x == h {
			return 0, 0
		}
		if x < 0 || x > ne {
			fail("link %d out of range", x)
		}
		if visited[x] {
			fail("hook %d reached twice", x)
		}
		visited[x] = true
		if parent[x] != up {
			fail("hook %d has parent %d, reached from %d", x, parent[x], up)
		}
		lh, lb := walk(left[x], x)
		order = append(order, x)
		rh, rb := walk(right[x], x)
		height := 1 + max(lh, rh)
		black := lb
		switch kind {
		case "rb":
			if meta[x] != 0 && meta[x] != 1 {
				fail("hook %d has color %d", x, meta[x])
			}
			if lb != rb {
				fail("hook %d has black heights %d and %d", x, lb, rb)
			}
			if meta[x] == 1 {
				if (left[x] != h && meta[left[x]] == 1) || (right[x] != h && meta[right[x]] == 1) {
					fail("red hook %d has a red child", x)
				}
			} else {
				black++
			}
		}
		return height, black
	}
	root := left[h]
	height, _ := walk(root, h)
	if kind == "rb" && root != h && meta[root] != 0 {
		fail("root %d is red", root)
	}
	for i := 1; i < len(order); i++ {
		if key[order[i-1]] > key[order[i]] {
			fail("keys out of order at %d, %d", order[i-1], order[i])
		}
	}
	wantFirst := h
	if len(order) > 0 {
		wantFirst = order[0]
	}
	if right[h] != wantFirst {
		fail("cached leftmost is %d, want %d", right[h], wantFirst)
	}
	if key[h] != uint64(len(order)) {
		fail("cached size is %d, want %d", key[h], len(order))
	}
	if meta[h] != 0 {
		fail("header balance word is %d", meta[h])
	}
	n := float64(len(order))
	switch kind {
	case "rb":
		// CLRS lemma 13.1: height <= 2 log2(n + 1).
		if float64(height) > 2*math.Log2(n+1)+1e-9 {
			fail("red-black height %d exceeds 2 log2(%d + 1)", height, len(order))
		}
	}
	for i := 0; i < ne; i++ {
		if !visited[i] && parent[i] != i {
			fail("hook %d is outside the tree but not in the unlinked state", i)
		}
	}
	return order, height
}

func runTreeTrace(t *testing.T, name, kind string, tr *treeTrace) {
	t.Helper()
	ne := tr.m.ne
	nodeInit := "intrusive.tree_node_init(nodes, a, key)"
	source := intrusiveTestPrelude +
		intrusiveArray("OPS", "u32", tr.ops) + intrusiveArray("ARGA", "u32", tr.argA) +
		intrusiveArray("ARGB", "u32", tr.argB) + intrusiveArray("KEYS", "u64", tr.keys) +
		strings.NewReplacer("NOPS", strconv.Itoa(len(tr.ops)), "NH", strconv.Itoa(ne+2), "NE", strconv.Itoa(ne),
			"NODEINIT", nodeInit, "KIND", kind).Replace(intrusiveTreeDriver)
	rows := intrusiveRun(t, name, source)
	if len(rows) != len(tr.ops) {
		t.Fatalf("printed %d rows, want %d", len(rows), len(tr.ops))
	}
	key := make([]uint64, ne+1)
	current := make([]uint64, ne) // the key each element was last inserted with
	parent, left, right, meta := make([]int, ne+1), make([]int, ne+1), make([]int, ne+1), make([]int, ne+1)
	for step, row := range rows {
		e := tr.want[step]
		r := &rowReader{t: t, row: row, step: step}
		result, changed := r.next(), r.next()
		size, height, root, first, last, empty := r.next(), r.next(), r.next(), r.next(), r.next(), r.next()
		forward, backward := r.seq(), r.seq()
		for j := 0; j <= ne; j++ {
			key[j] = r.next()
			parent[j], left[j], right[j], meta[j] = int(r.next()), int(r.next()), int(r.next()), int(r.next())
		}
		r.end()
		order, wantHeight := checkTreeDump(t, step, kind, ne, key, parent, left, right, meta)
		if !slices.Equal(order, e.order) {
			t.Fatalf("step %d op %d: in-order is %v, want %v", step, e.op, order, e.order)
		}
		if !slices.Equal(forward, e.order) {
			t.Fatalf("step %d op %d: tree_next walk is %v, want %v", step, e.op, forward, e.order)
		}
		slices.Reverse(backward)
		if !slices.Equal(backward, e.order) {
			t.Fatalf("step %d op %d: tree_prev walk is %v, want %v", step, e.op, backward, e.order)
		}
		wantRoot, wantFirst, wantLast, wantEmpty := intrusiveNil, intrusiveNil, intrusiveNil, uint64(1)
		if len(e.order) > 0 {
			wantRoot, wantFirst, wantLast, wantEmpty = uint64(left[ne]), uint64(e.order[0]), uint64(e.order[len(e.order)-1]), 0
		}
		if size != uint64(len(e.order)) || int(height) != wantHeight || root != wantRoot || first != wantFirst || last != wantLast || empty != wantEmpty {
			t.Fatalf("step %d op %d: size %d height %d root %d first %d last %d empty %d; want %d %d %d %d %d %d",
				step, e.op, size, height, root, first, last, empty, len(e.order), wantHeight, wantRoot, wantFirst, wantLast, wantEmpty)
		}
		if e.arg < ne && (e.op == 0 || ((e.op == 1 || e.op == 6 || e.op == 7) && e.check == 1 && e.result == uint64(e.arg))) {
			current[e.arg] = e.key
		}
		for i, linked := range e.linked {
			if (parent[i] != i) != linked {
				t.Fatalf("step %d op %d: hook %d linked state is %v, want %v", step, e.op, i, parent[i] != i, linked)
			}
			if linked && key[i] != current[i] {
				t.Fatalf("step %d op %d: hook %d key changed", step, e.op, i)
			}
		}
		switch e.check {
		case 1:
			if result != e.result {
				t.Fatalf("step %d op %d: result %d, want %d", step, e.op, result, e.result)
			}
		case 2:
			present := slices.ContainsFunc(e.order, func(i int) bool { return key[i] == e.key })
			if present != (result != intrusiveNil) || (present && (int(result) >= ne || key[result] != e.key || parent[result] == int(result))) {
				t.Fatalf("step %d: find(%d) returned %d (present=%v)", step, e.key, result, present)
			}
		case 3:
			if int(result) == e.arg || int(result) >= ne || key[result] != e.key || !slices.Contains(e.order, int(result)) {
				t.Fatalf("step %d: duplicate insert_unique of key %d returned %d", step, e.key, result)
			}
			if parent[e.arg] != e.arg {
				t.Fatalf("step %d: refused hook %d was linked", step, e.arg)
			}
		}
		if e.unchanged && changed != 0 {
			t.Fatalf("step %d op %d: hooks changed on a call that must leave them unchanged", step, e.op)
		}
	}
}

func randomTreeTrace(ne, nops int, keyRange int, seed int64) *treeTrace {
	rng := rand.New(rand.NewSource(seed))
	tr := &treeTrace{m: newTreeModel(ne)}
	m := tr.m
	h := ne
	for len(tr.ops) < nops {
		key := uint64(rng.Intn(keyRange))
		switch op := rng.Intn(12); op {
		case 0, 1:
			if i, ok := m.pick(rng, false); ok {
				tr.insertEqual(i, key)
			}
		case 2:
			if i, ok := m.pick(rng, false); ok {
				tr.insertUnique(i, key)
			}
		case 3, 4:
			if i, ok := m.pick(rng, true); ok {
				tr.erase(i)
			}
		case 5:
			tr.queries(key)
		case 6, 7:
			// Safe-mode inserts with any index, linked or not, in range or not.
			i := rng.Intn(ne + 6)
			hh := h
			if rng.Intn(12) == 0 {
				hh = ne + 2 + rng.Intn(3)
			}
			switch {
			case hh >= ne+2 || i >= ne+2:
				tr.emit(op, i, hh, key, intrusiveErrOutOfBounds, 1, true)
			case i >= ne:
				// A header: the tree's own, or the idle second tree's.
				if i == h {
					tr.emit(op, i, hh, key, intrusiveErrAlreadyLinked, 1, true)
				}
			case m.linked[i]:
				tr.emit(op, i, hh, key, intrusiveErrAlreadyLinked, 1, true)
			case op == 7 && m.contains(key):
				// The driver initializes the unlinked hook with the key
				// before the call, so only the search may not change it.
				tr.emit(op, i, hh, key, intrusiveErrDuplicate, 1, true)
			default:
				m.insertEqual(i, key)
				tr.emit(op, i, hh, key, uint64(i), 1, false)
			}
		case 8, 9:
			i := rng.Intn(ne + 6)
			hh := h
			if rng.Intn(12) == 0 {
				hh = ne + 2 + rng.Intn(3)
			}
			switch {
			case hh >= ne+2 || i >= ne+2:
				tr.emit(8, i, hh, 0, intrusiveErrOutOfBounds, 1, true)
			case i >= ne:
				if i == h {
					tr.emit(8, i, hh, 0, intrusiveErrNotLinked, 1, true)
				}
			case !m.linked[i]:
				tr.emit(8, i, hh, 0, intrusiveErrNotLinked, 1, true)
			default:
				m.erase(i)
				tr.emit(8, i, hh, 0, uint64(i), 1, false)
			}
		default:
			// Drain or refill in bursts so the tree visits every size.
			if rng.Intn(40) == 0 {
				for len(m.entries) > 0 && len(tr.ops) < nops {
					tr.erase(m.entries[rng.Intn(len(m.entries))].idx)
				}
			}
		}
	}
	return tr
}

func TestE2EStdlibIntrusiveTreeTrace(t *testing.T) {
	skipInShort(t)
	for _, kind := range []string{"rb"} {
		t.Run(kind, func(t *testing.T) {
			// Few distinct keys: long equal runs. Many: mostly unique.
			runTreeTrace(t, "intrusive_"+kind+"_dups", kind, randomTreeTrace(40, 3000, 9, 7001))
			runTreeTrace(t, "intrusive_"+kind+"_wide", kind, randomTreeTrace(56, 4000, 100000, 7002))
		})
	}
}

// Adversarial insertion and removal orders: sorted, reversed, alternating
// ends, a single repeated key, each followed by erasing in the same order,
// in reverse, and from the middle outward.
func TestE2EStdlibIntrusiveTreeAdversarial(t *testing.T) {
	skipInShort(t)
	const ne = 150
	orders := map[string]func(i int) uint64{
		"sorted":      func(i int) uint64 { return uint64(i) },
		"reversed":    func(i int) uint64 { return uint64(ne - i) },
		"alternating": func(i int) uint64 { return uint64(ne/2 + (i%2*2-1)*(i+1)/2) },
		"duplicates":  func(i int) uint64 { return 7 },
		"pairs":       func(i int) uint64 { return uint64(i / 2) },
	}
	for _, kind := range []string{"rb"} {
		for name, keyOf := range orders {
			t.Run(kind+"/"+name, func(t *testing.T) {
				rng := rand.New(rand.NewSource(99))
				tr := &treeTrace{m: newTreeModel(ne)}
				fill := func() {
					for i := 0; i < ne; i++ {
						tr.insertEqual(i, keyOf(i))
					}
					tr.queries(keyOf(ne / 3))
				}
				fill()
				for i := 0; i < ne; i++ {
					tr.erase(i)
				}
				fill()
				for i := ne - 1; i >= 0; i-- {
					tr.erase(i)
				}
				fill()
				for i := 0; i < ne; i++ {
					// Middle outward, by position in the in-order sequence.
					tr.erase(tr.m.entries[len(tr.m.entries)/2].idx)
				}
				fill()
				for len(tr.m.entries) > 0 {
					tr.erase(tr.m.entries[rng.Intn(len(tr.m.entries))].idx)
				}
				runTreeTrace(t, "intrusive_"+kind+"_"+name, kind, tr)
			})
		}
	}
}

// Every insertion order of n elements followed by every removal order, for
// each n up to six, with the kind's validate function and an in-order
// check after every single operation: 533,417 sequences per key shape. A
// balancing bug needs a specific small configuration; this visits all of
// them. The check is decided by running the compiled code, not proved.
const intrusiveTreeExhaustiveDriver = `
// perm writes the k-th permutation of 0..n-1 in factorial-base order.
perm: (k: u32, n: u32, out: [*]u32): () {
  pool: [8]u32
  i: u32 = 0
  while i < n {
    pool[i] = i
    i = i + u32(1)
  }
  rest: u32 = k
  remaining: u32 = n
  at: u32 = 0
  while remaining > u32(0) {
    pick: u32 = rest % remaining
    rest = rest / remaining
    out[at] = pool[pick]
    j: u32 = pick
    while j + u32(1) < remaining {
      pool[j] = pool[j + u32(1)]
      j = j + u32(1)
    }
    remaining = remaining - u32(1)
    at = at + u32(1)
  }
}

// in_order checks the walk against the member mask: each member exactly
// once, keys non-decreasing, equal keys in index order (insertion order is
// not index order here, so only the multiset is checked for them).
in_order: (nodes: [*]intrusive.TreeNode, h: u32, mask: u32): Bool {
  seen: u32 = 0
  ok: Bool = true
  last: u64 = 0
  i: u32 = intrusive.tree_first(nodes, h)
  while i != intrusive.NIL {
    bit: u32 = u32(1) << i
    seen & bit != u32(0) || intrusive.tree_key(nodes, i) < last ? { ok = false }
    seen = seen | bit
    last = intrusive.tree_key(nodes, i)
    i = intrusive.tree_next(nodes, h, i)
  }
  ok && seen == mask
}

main: (): i32 {
  hooks: [8]intrusive.TreeNode
  first: [8]u32
  second: [8]u32
  nodes: [*]intrusive.TreeNode = span(&hooks)
  total: u64 = 0
  n: u32 = 1
  while n <= u32(NMAX) {
    fact: u32 = 1
    f: u32 = 2
    while f <= n {
      fact = fact * f
      f = f + u32(1)
    }
    a: u32 = 0
    while a < fact {
      perm(a, n, span(&first))
      b: u32 = 0
      while b < fact {
        perm(b, n, span(&second))
        intrusive.tree_init(nodes, u32(7))
        mask: u32 = 0
        s: u32 = 0
        while s < n {
          x: u32 = first[s]
          NODEINIT
          intrusive.KIND_insert_equal(nodes, u32(7), x)
          mask = mask | (u32(1) << x)
          assert(intrusive.KIND_validate(nodes, u32(7)))
          assert(in_order(nodes, u32(7), mask))
          s = s + u32(1)
        }
        s = u32(0)
        while s < n {
          x: u32 = second[s]
          intrusive.KIND_erase(nodes, u32(7), x)
          mask = mask & (^(u32(1) << x))
          assert(intrusive.KIND_validate(nodes, u32(7)))
          assert(in_order(nodes, u32(7), mask))
          assert(!intrusive.tree_is_linked(nodes, x))
          s = s + u32(1)
        }
        total = total + u64(1)
        b = b + u32(1)
      }
      a = a + u32(1)
    }
    n = n + u32(1)
  }
  put(total)
  nl()
  0
}
`

func TestE2EStdlibIntrusiveTreeExhaustive(t *testing.T) {
	skipInShort(t)
	const nmax = 6
	want, fact := uint64(0), uint64(1)
	for n := uint64(1); n <= nmax; n++ {
		fact *= n
		want += fact * fact
	}
	for _, kind := range []string{"rb"} {
		for _, shape := range []struct{ name, key string }{
			{"distinct", "u64(x)"},
			{"pairs", "u64(x >> u32(1))"},
			{"equal", "u64(3)"},
		} {
			t.Run(kind+"/"+shape.name, func(t *testing.T) {
				nodeInit := "intrusive.tree_node_init(nodes, x, " + shape.key + ")"
				source := intrusiveTestPrelude + strings.NewReplacer("NMAX", strconv.Itoa(nmax), "NODEINIT", nodeInit, "KIND", kind).Replace(intrusiveTreeExhaustiveDriver)
				rows := intrusiveRun(t, "intrusive_"+kind+"_exhaustive_"+shape.name, source)
				if len(rows) != 1 || len(rows[0]) != 1 || rows[0][0] != want {
					t.Fatalf("ran %v sequences, want %d", rows, want)
				}
			})
		}
	}
}
