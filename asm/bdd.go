package asm

import (
	"math"
	"sync/atomic"
)

// A small reduced ordered binary decision diagram (ROBDD) for the §8
// verifier's bit-blaster (docs/spec/94-assembler.md). Nodes are canonical:
// two equal boolean functions are the same node index, so equivalence of
// two blasted terms is index equality per bit, and a differing bit yields a
// concrete counterexample by walking a path to the true terminal. A node
// budget keeps blow-up fail-closed: when exceeded, the caller keeps the
// labeled witness-checked verdict instead of claiming proof.

// Edges carry a complement bit: edge = 2*node + c, and the function of the
// complemented edge is the negation of the node's. One terminal node
// (index 0) stands for false, so zero-initialized lanes read as false as
// they always did, and true is the terminal's complement, edge 1.
// Negation is then a bit flip, and a function and its negation share
// every node. The canonical form keeps a node's high edge positive (mk
// normalizes), so two equal functions are still one edge — the equality
// test the decider relies on. The Oak solver (prove/solver/bdd.oak) is the
// same engine in Oak and must stay node-for-node its twin.
const (
	bddFalse = 0
	bddTrue  = 1
)

// A node's fields are 32 bits, as the tables' keys are: node ids and edges
// fit (maxNodeBudget), and a node is twelve bytes instead of twenty-four,
// which halves the arena of a diagram near the escalated budget.
type bddNode struct {
	variable int32 // ordering position; terminals use bddTerminalVar
	low      int32 // cofactor for variable = 0
	high     int32 // cofactor for variable = 1
}

const bddTerminalVar = math.MaxInt32

// maxNodeBudget bounds a node budget so that every edge (a node id shifted
// left once, plus its complement bit) fits in a node's 32-bit fields, as
// does an ite cache key's c+4 (ite).
const maxNodeBudget = 1 << 29

// The unique table and the operation cache are open-addressed hash tables
// over the node ids (docs/notes/formal-methods-performance-2026-09.md,
// item 2): flat slices of fixed-width entries, linear probing, a load
// factor of at most one half, growth by rehashing into twice the capacity.
// Node ids fit in 32 bits (maxNodeBudget). Go maps keyed by the same
// triples were the engine's measured cost — the diagrams are built and
// read through these two tables and almost nothing else. A slot stores
// its node or result plus one, so that the zero value an allocation
// already holds marks an empty slot: the tables were filled with a
// sentinel at every allocation and doubling, a pass over the whole table
// each time.
//
// A unique slot holds the node and its key's hash, not the key: the key
// (variable, low, high) is the node itself, read from the arena when the
// hashes agree. Eight bytes a slot instead of sixteen is most of a large
// diagram's memory, the table having twice as many slots as the arena has
// nodes; the stored hash keeps probes past other keys, and the rehash at
// each doubling, out of the arena.
type uniqueSlot struct {
	node1 int32 // node id + 1; 0 marks an empty slot
	hash  uint32
}
type opEntry struct{ op, a, b, result1 int32 }

// Delay the large first allocation until a diagram inserts a key. Unused
// variable orders and proofs settled by terminal cases need no tables.
const bddInitialTableCapacity = 1 << 16

type uniqueTable struct {
	slots []uniqueSlot
	count int
}

type opTable struct {
	entries []opEntry // result1 == 0 marks an empty slot
	count   int
	limit   int // entries past which the table overwrites (opCacheMaxEntries)
}

func hashMix(a, b, c uint32) uint32 {
	h := a*0x9E3779B1 ^ b*0x85EBCA77 ^ c*0xC2B2AE3D
	h ^= h >> 15
	h *= 0x2C1B3C6D
	h ^= h >> 12
	return h
}

// findNode is the node with the key, if the unique table holds one, and
// the key's hash, which insertNode takes for a node the table lacks.
func (b *bdd) findNode(variable, low, high int32) (int32, uint32, bool) {
	hash := hashMix(uint32(variable), uint32(low), uint32(high))
	slots := b.unique.slots
	if len(slots) == 0 {
		return 0, hash, false
	}
	mask := uint32(len(slots) - 1)
	for i := hash & mask; ; i = (i + 1) & mask {
		slot := slots[i]
		if slot.node1 == 0 {
			return 0, hash, false
		}
		if slot.hash == hash {
			if n := &b.nodes[slot.node1-1]; n.variable == variable && n.low == low && n.high == high {
				return slot.node1 - 1, hash, true
			}
		}
	}
}

// insertNode adds an arena node, with its key's hash, whose key the table
// does not hold.
func (b *bdd) insertNode(node int32, hash uint32) {
	if 2*(b.unique.count+1) > len(b.unique.slots) {
		old := b.unique.slots
		b.unique.slots = make([]uniqueSlot, max(bddInitialTableCapacity, 2*len(old)))
		for _, slot := range old {
			if slot.node1 != 0 {
				b.unique.place(slot)
			}
		}
	}
	b.unique.place(uniqueSlot{node + 1, hash})
	b.unique.count++
}

// place stores a slot at its hash's probe position.
func (t *uniqueTable) place(slot uniqueSlot) {
	mask := uint32(len(t.slots) - 1)
	i := slot.hash & mask
	for t.slots[i].node1 != 0 {
		i = (i + 1) & mask
	}
	t.slots[i] = slot
}

// The operation cache is a cache, not a store: past opCacheMaxEntries it
// overwrites instead of growing. A lost entry is recomputed, and the unique
// table makes the recomputed edge the same edge, so a miss costs time and
// never a different diagram, node count or verdict. The bound keeps a
// diagram's memory proportional to its nodes: unbounded, the cache held an
// entry per operation, past a gigabyte for each variable order racing under
// the escalated budget (asm/verify.go, escalatedNodeBudget).
const (
	opCacheMaxEntries = 1 << 22 // 64 MiB of 16-byte entries
	opCacheProbes     = 8       // slots a lookup or an insert examines
)

func (t *opTable) lookup(op, a, b int32) (int32, bool) {
	if len(t.entries) == 0 {
		return 0, false
	}
	mask := uint32(len(t.entries) - 1)
	i := hashMix(uint32(op), uint32(a), uint32(b)) & mask
	for range opCacheProbes {
		e := &t.entries[i]
		if e.result1 == 0 {
			return 0, false
		}
		if e.a == a && e.b == b && e.op == op {
			return e.result1 - 1, true
		}
		i = (i + 1) & mask
	}
	return 0, false
}

// insert caches a result, growing the table below its bound.
func (t *opTable) insert(op, a, b, result int32) {
	if 2*(t.count+1) > len(t.entries) && len(t.entries) < t.limit {
		t.grow()
	}
	t.place(opEntry{op, a, b, result + 1})
}

// place stores an entry in the first free slot of its probe window, or
// over the window's first slot when every slot holds another key.
func (t *opTable) place(e opEntry) {
	mask := uint32(len(t.entries) - 1)
	home := hashMix(uint32(e.op), uint32(e.a), uint32(e.b)) & mask
	i := home
	for range opCacheProbes {
		if t.entries[i].result1 == 0 {
			t.entries[i] = e
			t.count++
			return
		}
		i = (i + 1) & mask
	}
	t.entries[home] = e
}

func (t *opTable) grow() {
	old := t.entries
	t.entries = make([]opEntry, max(bddInitialTableCapacity, 2*len(old)))
	t.count = 0
	for _, e := range old {
		if e.result1 != 0 {
			t.place(e)
		}
	}
}

type bdd struct {
	nodes    []bddNode
	unique   uniqueTable
	memo     opTable
	budget   int
	exceeded bool
	// stop, when set, ends this diagram as if its budget were exceeded:
	// another variable order over the same terms has already decided.
	stop *atomic.Bool
}

const (
	opAnd = iota
	opOr
	opXor
)

func newBDD(budget int) *bdd {
	return &bdd{nodes: []bddNode{{variable: bddTerminalVar}}, memo: opTable{limit: opCacheMaxEntries}, budget: budget}
}

// variableOf is the variable of an edge's node; a terminal edge's is the
// terminal marker, which orders after every real variable.
func (b *bdd) variableOf(e int) int { return int(b.nodes[e>>1].variable) }

// low and high are an edge's cofactors: the node's, complemented when the
// edge is (Oak.BddComplement.cofactor_complement).
func (b *bdd) low(e int) int  { return int(b.nodes[e>>1].low) ^ (e & 1) }
func (b *bdd) high(e int) int { return int(b.nodes[e>>1].high) ^ (e & 1) }

// mk returns the canonical edge for (variable, low, high). A complemented
// high edge is normalized by complementing both cofactors and the result
// (Oak.BddComplement.mk_complement), so every node's high edge is
// positive and equal functions are one edge.
func (b *bdd) mk(variable, low, high int) int {
	if low == high {
		return low
	}
	flip := high & 1
	low, high = low^flip, high^flip
	found, hash, ok := b.findNode(int32(variable), int32(low), int32(high))
	if ok {
		return int(found)<<1 ^ flip
	}
	if len(b.nodes) >= b.budget || (b.stop != nil && b.stop.Load()) {
		b.exceeded = true
		return bddFalse
	}
	// Grow in larger steps to limit copying. Once the arena reaches 64K
	// nodes, a half-size step limits spare space in million-node proofs.
	if len(b.nodes) == cap(b.nodes) {
		capacity := 2 * len(b.nodes)
		if len(b.nodes) >= 1<<16 {
			capacity = len(b.nodes) + len(b.nodes)/2
		}
		nodes := make([]bddNode, len(b.nodes), min(capacity, b.budget))
		copy(nodes, b.nodes)
		b.nodes = nodes
	}
	b.nodes = append(b.nodes, bddNode{variable: int32(variable), low: int32(low), high: int32(high)})
	n := len(b.nodes) - 1
	b.insertNode(int32(n), hash)
	return n<<1 ^ flip
}

// variable returns the edge for a single input variable.
func (b *bdd) variable(v int) int { return b.mk(v, bddFalse, bddTrue) }

// not is the complement bit: no node, no lookup.
func (b *bdd) not(a int) int { return a ^ 1 }

func (b *bdd) apply(op, x, y int) int {
	if b.exceeded {
		return bddFalse
	}
	// Terminal cases, an operand equal to the other's complement included
	// (Oak.BddComplement: and_self_not, or_self_not, xor_self_not, xor_true).
	switch op {
	case opAnd:
		if x == bddFalse || y == bddFalse {
			return bddFalse
		}
		if x == bddTrue {
			return y
		}
		if y == bddTrue {
			return x
		}
		if x == y {
			return x
		}
		if x == y^1 {
			return bddFalse
		}
	case opOr:
		if x == bddTrue || y == bddTrue {
			return bddTrue
		}
		if x == bddFalse {
			return y
		}
		if y == bddFalse {
			return x
		}
		if x == y {
			return x
		}
		if x == y^1 {
			return bddTrue
		}
	case opXor:
		if x == bddFalse {
			return y
		}
		if y == bddFalse {
			return x
		}
		if x == bddTrue {
			return y ^ 1
		}
		if y == bddTrue {
			return x ^ 1
		}
		if x == y {
			return bddFalse
		}
		if x == y^1 {
			return bddTrue
		}
	}
	if x > y && (op == opAnd || op == opOr || op == opXor) {
		x, y = y, x // commutative: canonical memo key
	}
	if r, ok := b.memo.lookup(int32(op), int32(x), int32(y)); ok {
		return int(r)
	}
	vx, vy := b.variableOf(x), b.variableOf(y)
	v := vx
	if vy < v {
		v = vy
	}
	xl, xh := x, x
	if vx == v {
		xl, xh = b.low(x), b.high(x)
	}
	yl, yh := y, y
	if vy == v {
		yl, yh = b.low(y), b.high(y)
	}
	r := b.mk(v, b.apply(op, xl, yl), b.apply(op, xh, yh))
	b.memo.insert(int32(op), int32(x), int32(y), int32(r))
	return r
}

// ite uses one ternary Shannon expansion, avoiding the two intermediate
// conjunctions. Complement normalization gives each cache key one polarity.
// Keys use c+4 in the operation field, disjoint from binary operations.
func (b *bdd) ite(c, t, e int) int {
	if b.exceeded {
		return bddFalse
	}
	if c == bddTrue {
		return t
	}
	if c == bddFalse || t == e {
		return e
	}
	if t == bddTrue && e == bddFalse {
		return c
	}
	if t == bddFalse && e == bddTrue {
		return c ^ 1
	}
	if c&1 != 0 {
		c, t, e = c^1, e, t
	}
	flip := e & 1
	t, e = t^flip, e^flip
	if r, ok := b.memo.lookup(int32(c+4), int32(t), int32(e)); ok {
		return int(r) ^ flip
	}
	v := min(b.variableOf(c), b.variableOf(t), b.variableOf(e))
	cl, ch, tl, th, el, eh := c, c, t, t, e, e
	if b.variableOf(c) == v {
		cl, ch = b.low(c), b.high(c)
	}
	if b.variableOf(t) == v {
		tl, th = b.low(t), b.high(t)
	}
	if b.variableOf(e) == v {
		el, eh = b.low(e), b.high(e)
	}
	lo := b.ite(cl, tl, el)
	hi := b.ite(ch, th, eh)
	if b.exceeded {
		return bddFalse
	}
	r := b.mk(v, lo, hi)
	b.memo.insert(int32(c+4), int32(t), int32(e), int32(r))
	return r ^ flip
}

// restrict is the cofactor of e at variable = value: the diagram with the
// variable's nodes replaced by the chosen branch (Oak.BddComplement's
// cofactors through complemented edges). Variables are ordered ascending
// from the root, so a subgraph rooted past the variable is unchanged.
func (b *bdd) restrict(e, variable int, value bool) int {
	memo := map[int]int{}
	var walk func(e int) int
	walk = func(e int) int {
		if e>>1 == 0 || b.variableOf(e) > variable {
			return e
		}
		if done, seen := memo[e]; seen {
			return done
		}
		var out int
		if b.variableOf(e) == variable {
			if value {
				out = b.high(e)
			} else {
				out = b.low(e)
			}
		} else {
			out = b.mk(b.variableOf(e), walk(b.low(e)), walk(b.high(e)))
		}
		memo[e] = out
		return out
	}
	return walk(e)
}

// satisfyingPath assigns variables along one path from n to the true
// terminal (every non-false node of a reduced BDD has such a path).
// holdsUnder evaluates an edge under a variable assignment (a variable
// the assignment lacks is false).
func (b *bdd) holdsUnder(e int, assignment map[int]bool) bool {
	for e>>1 != 0 {
		if assignment[b.variableOf(e)] {
			e = b.high(e)
		} else {
			e = b.low(e)
		}
	}
	return e == bddTrue
}

func (b *bdd) satisfyingPath(e int) map[int]bool {
	assignment := map[int]bool{}
	for e>>1 != 0 {
		variable := b.variableOf(e)
		if high := b.high(e); high != bddFalse {
			assignment[variable] = true
			e = high
		} else {
			assignment[variable] = false
			e = b.low(e)
		}
	}
	return assignment
}
