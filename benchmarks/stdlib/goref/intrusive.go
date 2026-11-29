package main

import (
	"container/heap"
	"container/list"
	"slices"
	"strings"
)

// The Go twins of the intrusive workloads (../bridge_intrusive.c and
// ../oak/intrusive/main.oak). Go's standard library has no intrusive
// containers, so backend "go" is the same index-linked structure written
// by hand in Go (a slice of link records, a slice of tree nodes, chains
// through a slice of hash nodes), which is what a Go program wanting this
// layout would write; "go_container" is container/list, which allocates
// an element per push, and "go_map" is the built-in map, for context. The
// heap rows use container/heap with the index back-reference its
// documentation's PriorityQueue example keeps.

const intrusiveSeed = uint64(14695981039346656037)

func fnvStep(acc, v uint64) uint64 { return (acc ^ v) * fnvPrime }

func fillQueries(count int, keys []uint64, seed uint64) []uint64 {
	s := splitMix{seed}
	out := make([]uint64, count)
	for i := range out {
		r, v := s.next(), s.next()
		if r&1 != 0 {
			out[i] = keys[(r>>1)%uint64(len(keys))]
		} else {
			out[i] = v
		}
	}
	return out
}

// ---- lists -----------------------------------------------------------------

type ilink struct{ next, prev uint32 }

func ilistInit(l []ilink, s uint32) { l[s] = ilink{s, s} }

func ilistPushBack(l []ilink, s, i uint32) {
	before := l[s].prev
	l[i] = ilink{s, before}
	l[before].next = i
	l[s].prev = i
}

func ilistPushFront(l []ilink, s, i uint32) {
	after := l[s].next
	l[i] = ilink{after, s}
	l[after].prev = i
	l[s].next = i
}

func ilistErase(l []ilink, i uint32) {
	node := l[i]
	l[node.prev].next = node.next
	l[node.next].prev = node.prev
}

func ilistSplice(l []ilink, pos, src uint32) {
	first := l[src].next
	if first != src {
		last, before := l[src].prev, l[pos].prev
		l[before].next = first
		l[first].prev = before
		l[last].next = pos
		l[pos].prev = last
		l[src] = ilink{src, src}
	}
}

var (
	listPushN, listEraseN, listSpliceN, listSortN int
	listLinks                                     []ilink
	listOrder, listPairs                          []uint32
	listSortKeys                                  []uint64
	listSortIndex                                 []uint32
	listElements                                  []*list.Element
)

const listRounds, listLists = 10, 256

func listPushPop() uint64 {
	n := uint32(listPushN)
	l := listLinks[:n+1]
	ilistInit(l, n)
	acc := intrusiveSeed
	for r := 0; r < listRounds; r++ {
		for i := uint32(0); i < n; i++ {
			ilistPushBack(l, n, i)
		}
		for l[n].next != n {
			x := l[n].next
			ilistErase(l, x)
			l[x] = ilink{x, x}
			acc = fnvStep(acc, uint64(x))
		}
	}
	return acc
}

func listPushPopContainer() uint64 {
	l := list.New()
	acc := intrusiveSeed
	for r := 0; r < listRounds; r++ {
		for i := 0; i < listPushN; i++ {
			l.PushBack(i)
		}
		for l.Len() > 0 {
			acc = fnvStep(acc, uint64(l.Remove(l.Front()).(int)))
		}
	}
	return acc
}

func listErase() uint64 {
	n := uint32(listEraseN)
	l := listLinks[:n+1]
	ilistInit(l, n)
	for i := uint32(0); i < n; i++ {
		ilistPushBack(l, n, i)
	}
	for _, j := range listOrder {
		ilistErase(l, j)
		ilistPushFront(l, n, j)
	}
	acc := intrusiveSeed
	for x := l[n].next; x != n; x = l[x].next {
		acc = fnvStep(acc, uint64(x))
	}
	return acc
}

func listEraseContainer() uint64 {
	l := list.New()
	for i := 0; i < listEraseN; i++ {
		listElements[i] = l.PushBack(i)
	}
	for _, j := range listOrder {
		l.MoveToFront(listElements[j])
	}
	acc := intrusiveSeed
	for e := l.Front(); e != nil; e = e.Next() {
		acc = fnvStep(acc, uint64(e.Value.(int)))
	}
	return acc
}

func listSplice() uint64 {
	n := uint32(listSpliceN)
	l := listLinks[:n+listLists]
	for s := uint32(0); s < listLists; s++ {
		ilistInit(l, n+s)
	}
	for i := uint32(0); i < n; i++ {
		ilistPushBack(l, n+i%listLists, i)
	}
	for k := 0; k+1 < len(listPairs); k += 2 {
		ilistSplice(l, n+listPairs[k], n+listPairs[k+1])
	}
	acc := intrusiveSeed
	for s := uint32(0); s < listLists; s++ {
		for x := l[n+s].next; x != n+s; x = l[x].next {
			acc = fnvStep(acc, uint64(x))
		}
		acc = fnvStep(acc, uint64(n))
	}
	return acc
}

// The Go side of list_sort is a stable sort of the element indices by key:
// the same result as relinking the list, without the links.
func listSort() uint64 {
	for i := range listSortIndex {
		listSortIndex[i] = uint32(i)
	}
	slices.SortStableFunc(listSortIndex, func(a, b uint32) int {
		switch ka, kb := listSortKeys[a], listSortKeys[b]; {
		case ka < kb:
			return -1
		case ka > kb:
			return 1
		}
		return 0
	})
	acc := intrusiveSeed
	for _, x := range listSortIndex {
		acc = fnvStep(acc, uint64(x))
	}
	return acc
}

// ---- red-black tree ----------------------------------------------------------
// stdlib/intrusive_tree.oak line for line: index links, a header hook
// whose left is the root and whose right is the cached minimum.

type tnode struct {
	key                 uint64
	parent, left, right uint32
	meta                uint32
}

func trbRotateLeft(t []tnode, x uint32) {
	y := t[x].right
	inner := t[y].left
	p := t[x].parent
	t[x].right = inner
	t[inner].parent = x
	t[y].parent = p
	if t[p].left == x {
		t[p].left = y
	} else {
		t[p].right = y
	}
	t[y].left = x
	t[x].parent = y
}

func trbRotateRight(t []tnode, x uint32) {
	y := t[x].left
	inner := t[y].right
	p := t[x].parent
	t[x].left = inner
	t[inner].parent = x
	t[y].parent = p
	if t[p].left == x {
		t[p].left = y
	} else {
		t[p].right = y
	}
	t[y].right = x
	t[x].parent = y
}

func trbInsert(t []tnode, h, i uint32) {
	key := t[i].key
	p, x := h, t[h].left
	goLeft, leftmost := true, true
	for x != h {
		p = x
		goLeft = key < t[x].key
		if goLeft {
			x = t[x].left
		} else {
			x = t[x].right
			leftmost = false
		}
	}
	t[i].parent, t[i].left, t[i].right, t[i].meta = p, h, h, 1
	if goLeft {
		t[p].left = i
	} else {
		t[p].right = i
	}
	if leftmost {
		t[h].right = i
	}
	t[h].key++
	x = i
	for {
		p = t[x].parent
		if t[p].meta == 0 {
			break
		}
		g := t[p].parent
		gl := t[g].left
		if p == gl {
			u := t[g].right
			if t[u].meta == 1 {
				t[p].meta, t[u].meta, t[g].meta = 0, 0, 1
				x = g
				continue
			}
			if x == t[p].right {
				trbRotateLeft(t, p)
				p = x
			}
			t[p].meta, t[g].meta = 0, 1
			trbRotateRight(t, g)
			break
		}
		if t[gl].meta == 1 {
			t[p].meta, t[gl].meta, t[g].meta = 0, 0, 1
			x = g
			continue
		}
		if x == t[p].left {
			trbRotateRight(t, p)
			p = x
		}
		t[p].meta, t[g].meta = 0, 1
		trbRotateLeft(t, g)
		break
	}
	t[t[h].left].meta = 0
}

func trbAfter(t []tnode, h, i uint32) uint32 {
	x := t[i].right
	if x != h {
		for t[x].left != h {
			x = t[x].left
		}
		return x
	}
	c, p := i, t[i].parent
	for p != h && t[p].right == c {
		c, p = p, t[p].parent
	}
	return p
}

func trbErase(t []tnode, h, z uint32) {
	if t[h].right == z {
		t[h].right = trbAfter(t, h, z)
	}
	zl, zr, zp := t[z].left, t[z].right, t[z].parent
	child, parent, meta := zr, zp, t[z].meta
	if zl == h || zr == h {
		if zl != h {
			child = zl
		}
		if t[zp].left == z {
			t[zp].left = child
		} else {
			t[zp].right = child
		}
		t[child].parent = zp
	} else {
		y := zr
		for t[y].left != h {
			y = t[y].left
		}
		meta = t[y].meta
		child = t[y].right
		yp := t[y].parent
		if yp == z {
			parent = y
		} else {
			parent = yp
			t[yp].left = child
			t[child].parent = yp
			t[y].right = zr
			t[zr].parent = y
		}
		if t[zp].left == z {
			t[zp].left = y
		} else {
			t[zp].right = y
		}
		t[y].parent, t[y].left = zp, zl
		t[zl].parent = y
		t[y].meta = t[z].meta
	}
	t[h].key--
	t[z].parent = z
	if meta != 0 {
		return
	}
	x, xp := child, parent
	for x != t[h].left && t[x].meta == 0 {
		if x == t[xp].left {
			w := t[xp].right
			if t[w].meta == 1 {
				t[w].meta, t[xp].meta = 0, 1
				trbRotateLeft(t, xp)
				w = t[xp].right
			}
			if t[t[w].left].meta == 0 && t[t[w].right].meta == 0 {
				t[w].meta = 1
				x = xp
				xp = t[x].parent
				continue
			}
			if t[t[w].right].meta == 0 {
				t[t[w].left].meta, t[w].meta = 0, 1
				trbRotateRight(t, w)
				w = t[xp].right
			}
			t[w].meta, t[xp].meta = t[xp].meta, 0
			t[t[w].right].meta = 0
			trbRotateLeft(t, xp)
			break
		}
		w := t[xp].left
		if t[w].meta == 1 {
			t[w].meta, t[xp].meta = 0, 1
			trbRotateRight(t, xp)
			w = t[xp].left
		}
		if t[t[w].left].meta == 0 && t[t[w].right].meta == 0 {
			t[w].meta = 1
			x = xp
			xp = t[x].parent
			continue
		}
		if t[t[w].left].meta == 0 {
			t[t[w].right].meta, t[w].meta = 0, 1
			trbRotateLeft(t, w)
			w = t[xp].left
		}
		t[w].meta, t[xp].meta = t[xp].meta, 0
		t[t[w].left].meta = 0
		trbRotateRight(t, xp)
		break
	}
	t[x].meta = 0
}

// treeCase is one corpus: a size and a key order, with a tree built over
// it for the read-only workloads and a second node array for the builds.
type treeCase struct {
	n, rounds     int
	keys, queries []uint64
	order         []uint32
	built, work   []tnode
}

func trbBuild(t []tnode, keys []uint64) {
	h := uint32(len(keys))
	t[h] = tnode{0, h, h, h, 0}
	for i, k := range keys {
		t[i].key = k
		trbInsert(t, h, uint32(i))
	}
}

func newTreeCase(scale float64, size string, sorted bool) *treeCase {
	c := &treeCase{n: 1000, rounds: scaled(scale, 1000)}
	switch size {
	case "100k":
		c.n, c.rounds = scaled(scale, 100000), 10
	case "1m":
		c.n, c.rounds = scaled(scale, 1000000), 1
	}
	c.keys = fillU64(c.n, 31)
	c.order = fillPerm(c.n, 32)
	c.queries = fillQueries(c.n, c.keys, 33)
	if sorted {
		slices.Sort(c.keys)
	}
	c.built, c.work = make([]tnode, c.n+1), make([]tnode, c.n+1)
	trbBuild(c.built, c.keys)
	return c
}

func (c *treeCase) insert() uint64 {
	t, h := c.work, uint32(c.n)
	acc := intrusiveSeed
	for r := 0; r < c.rounds; r++ {
		trbBuild(t, c.keys)
		last := t[h].left
		for t[last].right != h {
			last = t[last].right
		}
		acc = fnvStep(acc, t[h].key)
		acc = fnvStep(acc, t[t[h].right].key)
		acc = fnvStep(acc, t[last].key)
	}
	return acc
}

func (c *treeCase) find() uint64 {
	t, h := c.built, uint32(c.n)
	acc := intrusiveSeed
	for r := 0; r < c.rounds; r++ {
		for _, q := range c.queries {
			x := t[h].left
			for x != h && t[x].key != q {
				if q < t[x].key {
					x = t[x].left
				} else {
					x = t[x].right
				}
			}
			if x == h {
				acc = fnvStep(acc, 1)
			} else {
				acc = fnvStep(acc, t[x].key)
			}
		}
	}
	return acc
}

func (c *treeCase) scan() uint64 {
	t, h := c.built, uint32(c.n)
	acc := intrusiveSeed
	for r := 0; r < c.rounds; r++ {
		for x := t[h].right; x != h; x = trbAfter(t, h, x) {
			acc = fnvStep(acc, t[x].key)
		}
	}
	return acc
}

func (c *treeCase) insertErase() uint64 {
	t, h := c.work, uint32(c.n)
	acc := intrusiveSeed
	for r := 0; r < c.rounds; r++ {
		trbBuild(t, c.keys)
		for k, j := range c.order {
			if k&1023 == 0 {
				acc = fnvStep(acc, t[t[h].right].key)
			}
			trbErase(t, h, j)
		}
		acc = fnvStep(acc, t[h].key)
	}
	return acc
}

// ---- hash set ----------------------------------------------------------------

type hnode struct {
	hash       uint64
	next, prev uint32
}

const hnil = ^uint32(0)

func hashMix(x uint64) uint64 {
	a := (x ^ (x >> 30)) * 13787848793156543929
	b := (a ^ (a >> 27)) * 10723151780598845931
	return b ^ (b >> 31)
}

var (
	hashKeys, hashQueries []uint64
	hashOrder             []uint32
	hashBuilt, hashWork   []uint32
	hashBuiltNodes        []hnode
	hashWorkNodes         []hnode
	hashMap               map[uint64]uint32
)

func ihashFind(buckets []uint32, nodes []hnode, hash uint64) uint32 {
	x := buckets[uint32(hash)&uint32(len(buckets)-1)]
	for x != hnil && nodes[x].hash != hash {
		x = nodes[x].next
	}
	return x
}

func ihashBuild(buckets []uint32, nodes []hnode, keys []uint64) uint64 {
	for b := range buckets {
		buckets[b] = hnil
	}
	inserted := uint64(0)
	for i, k := range keys {
		hash := hashMix(k)
		nodes[i] = hnode{hash, hnil, uint32(i)}
		if ihashFind(buckets, nodes, hash) != hnil {
			continue
		}
		b := uint32(hash) & uint32(len(buckets)-1)
		head := buckets[b]
		nodes[i].next, nodes[i].prev = head, hnil
		if head != hnil {
			nodes[head].prev = uint32(i)
		}
		buckets[b] = uint32(i)
		inserted++
	}
	return inserted
}

func hashInsert() uint64 {
	return fnvStep(intrusiveSeed, ihashBuild(hashWork, hashWorkNodes, hashKeys))
}

func hashFind() uint64 {
	acc := intrusiveSeed
	for _, q := range hashQueries {
		if ihashFind(hashBuilt, hashBuiltNodes, hashMix(q)) == hnil {
			acc = fnvStep(acc, 1)
		} else {
			acc = fnvStep(acc, q)
		}
	}
	// One round; the C runner folds each round's checksum the same way.
	return fnvStep(intrusiveSeed, acc)
}

func hashInsertErase() uint64 {
	buckets, nodes := hashWork, hashWorkNodes
	acc := fnvStep(intrusiveSeed, ihashBuild(buckets, nodes, hashKeys))
	for k, j := range hashOrder {
		if k&1023 == 0 {
			found := uint64(0)
			if ihashFind(buckets, nodes, hashMix(hashKeys[j])) == j {
				found = 1
			}
			acc = fnvStep(acc, found)
		}
		node := nodes[j]
		if node.prev == hnil {
			buckets[uint32(node.hash)&uint32(len(buckets)-1)] = node.next
		} else {
			nodes[node.prev].next = node.next
		}
		if node.next != hnil {
			nodes[node.next].prev = node.prev
		}
		nodes[j].prev = j
	}
	return acc
}

func hashMapBuild() (map[uint64]uint32, uint64) {
	m := make(map[uint64]uint32, len(hashKeys))
	inserted := uint64(0)
	for i, k := range hashKeys {
		if _, ok := m[k]; !ok {
			m[k] = uint32(i)
			inserted++
		}
	}
	return m, inserted
}

func hashInsertMap() uint64 {
	_, inserted := hashMapBuild()
	return fnvStep(intrusiveSeed, inserted)
}

func hashFindMap() uint64 {
	acc := intrusiveSeed
	for _, q := range hashQueries {
		if _, ok := hashMap[q]; ok {
			acc = fnvStep(acc, q)
		} else {
			acc = fnvStep(acc, 1)
		}
	}
	// One round; the C runner folds each round's checksum the same way.
	return fnvStep(intrusiveSeed, acc)
}

func hashInsertEraseMap() uint64 {
	m, inserted := hashMapBuild()
	acc := fnvStep(intrusiveSeed, inserted)
	for k, j := range hashOrder {
		if k&1023 == 0 {
			found := uint64(0)
			if at, ok := m[hashKeys[j]]; ok && at == j {
				found = 1
			}
			acc = fnvStep(acc, found)
		}
		delete(m, hashKeys[j])
	}
	return acc
}

// ---- heap --------------------------------------------------------------------

type heapEntry struct {
	key  uint64
	node uint32
}

// indexedHeap is container/heap's interface with the position of every
// element kept current in pos, as the package documentation's
// PriorityQueue example does with its index field.
type indexedHeap struct {
	entries []heapEntry
	pos     []int32
}

func (h *indexedHeap) Len() int           { return len(h.entries) }
func (h *indexedHeap) Less(i, j int) bool { return h.entries[i].key < h.entries[j].key }
func (h *indexedHeap) Swap(i, j int) {
	h.entries[i], h.entries[j] = h.entries[j], h.entries[i]
	h.pos[h.entries[i].node] = int32(i)
	h.pos[h.entries[j].node] = int32(j)
}
func (h *indexedHeap) Push(x any) {
	e := x.(heapEntry)
	h.pos[e.node] = int32(len(h.entries))
	h.entries = append(h.entries, e)
}
func (h *indexedHeap) Pop() any {
	last := len(h.entries) - 1
	e := h.entries[last]
	h.entries = h.entries[:last]
	h.pos[e.node] = -1
	return e
}

var (
	heapKeys    []uint64
	heapTargets []uint32
	heapState   indexedHeap
)

func heapFill() *indexedHeap {
	h := &heapState
	h.entries = h.entries[:0]
	for i, k := range heapKeys {
		heap.Push(h, heapEntry{k, uint32(i)})
	}
	return h
}

func heapDrain(h *indexedHeap) uint64 {
	acc := intrusiveSeed
	for h.Len() > 0 {
		acc = fnvStep(acc, heap.Pop(h).(heapEntry).key)
	}
	return acc
}

func heapPushPop() uint64 { return heapDrain(heapFill()) }

func heapDecrease() uint64 {
	h := heapFill()
	for _, t := range heapTargets {
		at := int(h.pos[t])
		key := h.entries[at].key
		h.entries[at].key = key - key>>2
		heap.Fix(h, at)
	}
	return heapDrain(h)
}

// ---- registration ------------------------------------------------------------

var treeCases = map[string]*treeCase{}

func intrusiveSetup(scale float64) {
	listPushN = scaled(scale, 100000)
	listEraseN = scaled(scale, 1000000)
	listSpliceN = scaled(scale, 65536)
	listSortN = scaled(scale, 1000000)
	listLinks = make([]ilink, max(listPushN, listEraseN, listSpliceN)+listLists)
	listOrder = fillPerm(listEraseN, 21)
	listElements = make([]*list.Element, listEraseN)
	pairs := scaled(scale, 1000000)
	listPairs = make([]uint32, 2*pairs)
	s := splitMix{22}
	for k := 0; k < pairs; k++ {
		r := s.next()
		a := uint32(r % listLists)
		listPairs[2*k] = a
		listPairs[2*k+1] = uint32((uint64(a) + 1 + (r>>32)%(listLists-1)) % listLists)
	}
	listSortKeys = fillU64(listSortN, 23)
	listSortIndex = make([]uint32, listSortN)

	treeCases["1k"] = newTreeCase(scale, "1k", false)
	treeCases["sorted_1k"] = newTreeCase(scale, "1k", true)
	treeCases["0k"] = newTreeCase(scale, "100k", false)
	treeCases["1m"] = newTreeCase(scale, "1m", false)
	treeCases["sorted_1m"] = newTreeCase(scale, "1m", true)

	hashN := scaled(scale, 1000000)
	buckets := 1
	for buckets < hashN {
		buckets <<= 1
	}
	hashKeys = fillU64(hashN, 41)
	hashOrder = fillPerm(hashN, 42)
	hashQueries = fillQueries(hashN, hashKeys, 43)
	hashBuilt, hashWork = make([]uint32, buckets), make([]uint32, buckets)
	hashBuiltNodes, hashWorkNodes = make([]hnode, hashN), make([]hnode, hashN)
	ihashBuild(hashBuilt, hashBuiltNodes, hashKeys)
	hashMap, _ = hashMapBuild()

	heapN := scaled(scale, 1000000)
	heapKeys = fillU64(heapN, 51)
	heapTargets = make([]uint32, heapN)
	t := splitMix{52}
	for k := range heapTargets {
		heapTargets[k] = uint32(t.next() % uint64(heapN))
	}
	heapState = indexedHeap{entries: make([]heapEntry, 0, heapN), pos: make([]int32, heapN)}

	items := map[string]int{
		"intrusive/list_push_pop": listPushN * listRounds, "intrusive/list_erase": listEraseN,
		"intrusive/list_splice": pairs, "intrusive/list_sort": listSortN,
		"intrusive/hash_insert": hashN, "intrusive/hash_find": hashN, "intrusive/hash_insert_erase": hashN,
		"intrusive/heap_push_pop": heapN, "intrusive/heap_decrease": heapN,
	}
	for _, w := range workloads {
		if !strings.HasPrefix(w.name, "intrusive/") {
			continue
		}
		n, ok := items[w.name]
		if !ok {
			// A tree row: intrusive/rb_<operation>_<case>.
			size := w.name[len(w.name)-2:]
			if strings.Contains(w.name, "_sorted_") {
				size = "sorted_" + size
			}
			n = treeCases[size].n * treeCases[size].rounds
		}
		w.items, w.bytes = uint64(n), uint64(n)*8
	}
}

func init() {
	register("intrusive/list_push_pop", "go", intrusiveSetup, listPushPop)
	register("intrusive/list_push_pop", "go_container", intrusiveSetup, listPushPopContainer)
	register("intrusive/list_erase", "go", intrusiveSetup, listErase)
	register("intrusive/list_erase", "go_container", intrusiveSetup, listEraseContainer)
	register("intrusive/list_splice", "go", intrusiveSetup, listSplice)
	register("intrusive/list_sort", "go", intrusiveSetup, listSort)
	for _, size := range []string{"1k", "1m"} {
		register("intrusive/rb_insert_"+size, "go", intrusiveSetup, func() uint64 { return treeCases[size].insert() })
		register("intrusive/rb_find_"+size, "go", intrusiveSetup, func() uint64 { return treeCases[size].find() })
		register("intrusive/rb_scan_"+size, "go", intrusiveSetup, func() uint64 { return treeCases[size].scan() })
		register("intrusive/rb_insert_erase_"+size, "go", intrusiveSetup, func() uint64 { return treeCases[size].insertErase() })
		register("intrusive/rb_sorted_insert_"+size, "go", intrusiveSetup, func() uint64 { return treeCases["sorted_"+size].insert() })
		register("intrusive/rb_sorted_find_"+size, "go", intrusiveSetup, func() uint64 { return treeCases["sorted_"+size].find() })
	}
	// The fits-L2 class; treeCases is keyed by the last two characters of
	// the workload name.
	register("intrusive/rb_insert_100k", "go", intrusiveSetup, func() uint64 { return treeCases["0k"].insert() })
	register("intrusive/rb_find_100k", "go", intrusiveSetup, func() uint64 { return treeCases["0k"].find() })
	register("intrusive/rb_insert_erase_100k", "go", intrusiveSetup, func() uint64 { return treeCases["0k"].insertErase() })
	register("intrusive/hash_insert", "go", intrusiveSetup, hashInsert)
	register("intrusive/hash_insert", "go_map", intrusiveSetup, hashInsertMap)
	register("intrusive/hash_find", "go", intrusiveSetup, hashFind)
	register("intrusive/hash_find", "go_map", intrusiveSetup, hashFindMap)
	register("intrusive/hash_insert_erase", "go", intrusiveSetup, hashInsertErase)
	register("intrusive/hash_insert_erase", "go_map", intrusiveSetup, hashInsertEraseMap)
	register("intrusive/heap_push_pop", "go", intrusiveSetup, heapPushPop)
	register("intrusive/heap_decrease", "go", intrusiveSetup, heapDecrease)
}
