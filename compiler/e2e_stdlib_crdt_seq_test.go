package compiler

import (
	"fmt"
	"math/rand"
	"sort"
	"strings"
	"testing"
)

// The sequence type of stdlib/crdt_seq.oak (`seq_*`) against an independent
// Go model of Fugue written from the paper (Weidner and Kleppmann, "The Art
// of the Fugue", arXiv:2305.00583v3, section 4, Algorithm 1): a set of
// nodes, each with a parent and a side; the document is the recursive
// in-order traversal with same-side siblings in id order; an insert becomes
// a right child of its left neighbor when that neighbor has no right child,
// and otherwise a left child of the next node. The model keeps no index, no
// depths and no sorted array: it rebuilds the children lists and walks the
// tree for every answer.
//
// One compiled Oak driver per configuration executes a generated trace over
// 3 to 5 replicas (inserts and deletes at random positions, typed runs
// forward and backward, full-state merges in random order, deltas delivered
// late, twice and out of order, roomy and tight storage) and prints, after
// every operation, the result code and the touched replica's state: the
// node array, the vector, the document order and the visible values, in
// full for the small configurations and as digests for the large one. The
// driver also rebuilds the index from the nodes after every operation and
// asserts that it equals the incrementally maintained one, word for word.
// Replicas that have seen the same updates must print the same line.

const crdtSeqDriver = `
mix: (h: u64, w: u64): u64 {
  a: u64 = h ^ w
  b: u64 = a ^ (a << u64(13))
  d: u64 = b ^ (b >> u64(7))
  d ^ (d << u64(17))
}

copy_nodes: (dst: [*]crdt.SeqNode, doff: u32, src: []crdt.SeqNode, soff: u32, n: u32): () {
  i: u32 = 0
  while i < n {
    dst[doff + i] = src[soff + i]
    i = i + u32(1)
  }
}

copy_index: (dst: [*]u32, doff: u32, src: []u32, soff: u32, n: u32): () {
  i: u32 = 0
  while i < n {
    dst[doff + i] = src[soff + i]
    i = i + u32(1)
  }
}

blank: (): crdt.SeqNode = crdt.SeqNode { id: u64(0), parent: u64(0), right: u64(0), value: u64(0), flags: u64(0) }

main: (): i32 {
  nod: [$RCAP]crdt.SeqNode
  cnt: [$R]u32
  vvs: [$RR]u64
  idx: [$RIW]u32
  dnode: [$D]crdt.SeqNode
  dkind: [$D]u32
  nd: u32 = 0
  wn: [$CAP]crdt.SeqNode
  wv: [$R]u64
  wi: [$IW]u32
  sn: [$CAP]crdt.SeqNode
  sv: [$R]u64
  dn: [$CAP]crdt.SeqNode
  dv: [$R]u64
  ci: [$IW]u32
  sc: [$SW]u32
  out: [$CAP]u64
  trace: [$TLEN]u64 = [$TLEN]u64{ $TRACE }
  t: u32 = 0
  while t < u32($NOPS) {
    op: u64 = trace[t * u32(4)]
    r: u32 = u32_trunc_u64(trace[t * u32(4) + u32(1)])
    x: u64 = trace[t * u32(4) + u32(2)]
    y: u64 = trace[t * u32(4) + u32(3)]
    s: u32 = op == u64(4) || op == u64(10) ? u32_trunc_u64(x) | u32(0)
    c: u32 = cnt[r]
    code: u64 = 0
    q1: u64 = 0
    q2: u64 = 0
    true ? {
      copy_nodes(span(&wn), u32(0), view(&nod), r * u32($CAP), u32($CAP))
      copy_words(span(&wv), u32(0), view(&vvs), r * u32($R), u32($R))
      copy_index(span(&wi), u32(0), view(&idx), r * u32($IW), u32($IW))
      copy_nodes(span(&sn), u32(0), view(&nod), s * u32($CAP), u32($CAP))
      copy_words(span(&sv), u32(0), view(&vvs), s * u32($R), u32($R))
    }
    op == u64(0) ? {
      crdt.seq_insert(span(&wn), c, span(&wv), span(&wi), r, u32_trunc_u64(x), y) ?
        | .Ok(node) => {
          c = c + u32(1)
          dnode[nd] = node
          dkind[nd] = u32(0)
          nd = nd + u32(1)
          q1 = node.id
          q2 = node.parent
        }
        | .Err(e) => { code = err_code(e) }
    }
    op == u64(1) ? {
      crdt.seq_delete(span(&wn), c, span(&wi), u32_trunc_u64(x)) ?
        | .Ok(id) => {
          dnode[nd] = blank()
          dnode[nd].id = id
          dkind[nd] = u32(1)
          nd = nd + u32(1)
          q1 = id
        }
        | .Err(e) => { code = err_code(e) }
    }
    op == u64(5) ? {
      id: u32 = u32_trunc_u64(x)
      dkind[id] == u32(0) ? {
        res: Result[u32, crdt.Error] = crdt.seq_apply_insert(span(&wn), c, span(&wv), span(&wi), dnode[id])
        code = code_u32(res)
        c = value_u32(res, c)
      } | {
        res: Result[Bool, crdt.Error] = crdt.seq_apply_delete(span(&wn), c, span(&wi), dnode[id].id)
        code = code_bool(res)
        q1 = flag(value_bool(res))
      }
    }
    op == u64(4) || op == u64(10) ? {
      cap: u32 = op == u64(10) ? u32_trunc_u64(y) | u32($CAP)
      true ? {
        a: []crdt.SeqNode = view(&wn)
        b: []crdt.SeqNode = view(&sn)
        d: [*]crdt.SeqNode = span(&dn)
        res: Result[u32, crdt.Error] = crdt.seq_merge(d[u32(0):cap], span(&dv), span(&wi), a[u32(0):c], view(&wv), b[u32(0):cnt[s]], view(&sv))
        code = code_u32(res)
        c = value_u32(res, c)
      }
      code == u64(0) ? {
        copy_nodes(span(&wn), u32(0), view(&dn), u32(0), u32($CAP))
        copy_words(span(&wv), u32(0), view(&dv), u32(0), u32($R))
        a: []crdt.SeqNode = view(&wn)
        // The merge marked the replica's index: nothing reads through it
        // until it is rebuilt.
        assert(code_u32(crdt.seq_len(a[u32(0):c], view(&wi))) == u64(1))
        assert(code_u32(crdt.seq_index(a[u32(0):c], span(&wi), span(&sc))) == u64(0))
      }
      // A failed merge must not have written the destination: it is
      // zeroed after every merge, so a stale store would show here.
      i: u32 = 0
      while i < u32($CAP) {
        code != u64(0) ? { assert(dn[i].id == u64(0) && dn[i].parent == u64(0) && dn[i].right == u64(0) && dn[i].value == u64(0) && dn[i].flags == u64(0)) }
        dn[i] = blank()
        i = i + u32(1)
      }
      i = u32(0)
      while i < u32($R) {
        code != u64(0) ? { assert(dv[i] == u64(0)) }
        dv[i] = u64(0)
        i = i + u32(1)
      }
    }
    // The index kept by the mutators equals the index rebuilt from the
    // nodes: the header, the three columns, and the block counts.
    true ? {
      a: []crdt.SeqNode = view(&wn)
      assert(code_u32(crdt.seq_index(a[u32(0):c], span(&ci), span(&sc))) == u64(0))
      assert(ci[0] == wi[0] && ci[1] == wi[1] && wi[0] == c)
      i: u32 = 0
      while i < c {
        // Slot i of each column (the columns are stored backward).
        assert(ci[u32(1) + u32($CAP) - i] == wi[u32(1) + u32($CAP) - i])
        assert(ci[u32(1) + u32(2) * u32($CAP) - i] == wi[u32(1) + u32(2) * u32($CAP) - i])
        assert(ci[u32(1) + u32(3) * u32($CAP) - i] == wi[u32(1) + u32(3) * u32($CAP) - i])
        i = i + u32(1)
      }
      i = u32(0)
      while i * u32(256) < c {
        assert(ci[u32(2) + u32(3) * u32($CAP) + i] == wi[u32(2) + u32(3) * u32($CAP) + i])
        i = i + u32(1)
      }
    }
    true ? {
      copy_nodes(span(&nod), r * u32($CAP), view(&wn), u32(0), u32($CAP))
      copy_words(span(&vvs), r * u32($R), view(&wv), u32(0), u32($R))
      copy_index(span(&idx), r * u32($IW), view(&wi), u32(0), u32($IW))
    }
    cnt[r] = c
    emit(code)
    emit(q1)
    emit(q2)
    a: []crdt.SeqNode = view(&wn)
    emit(flag(crdt.seq_valid(a[u32(0):c], view(&wv))))
    emit(u64(c))
    shown: u32 = value_u32(crdt.seq_len(a[u32(0):c], view(&wi)), u32(4294967295))
    emit(u64(shown))
    read: u32 = value_u32(crdt.seq_read(a[u32(0):c], view(&wi), span(&out)), u32(4294967295))
    assert(read == shown)
    hn: u64 = u64(11400714819323198485)
    hv: u64 = hn
    ho: u64 = hn
    hs: u64 = hn
    i: u32 = 0
    while i < c {
      hn = mix(mix(mix(mix(mix(hn, wn[i].id), wn[i].parent), wn[i].right), wn[i].value), wn[i].flags)
      ho = mix(ho, u64(wi[u32(1) + u32($CAP) - i]))
      i = i + u32(1)
    }
    i = u32(0)
    while i < u32($R) {
      hv = mix(hv, wv[i])
      i = i + u32(1)
    }
    i = u32(0)
    while i < shown {
      hs = mix(hs, out[i])
      i = i + u32(1)
    }
    emit(hn)
    emit(hv)
    emit(ho)
    emit(hs)
    u32($FULL) != u32(0) ? {
      i = u32(0)
      while i < c {
        emit(wn[i].id)
        emit(wn[i].parent)
        emit(wn[i].right)
        emit(wn[i].value)
        emit(wn[i].flags)
        i = i + u32(1)
      }
      i = u32(0)
      while i < u32($R) {
        emit(wv[i])
        i = i + u32(1)
      }
      i = u32(0)
      while i < c {
        emit(u64(wi[u32(1) + u32($CAP) - i]))
        i = i + u32(1)
      }
      i = u32(0)
      while i < shown {
        emit(out[i])
        i = i + u32(1)
      }
    }
    newline()
    t = t + u32(1)
  }
  42
}
`

type crdtSeqConfig struct {
	replicas, capacity int
	full               bool
}

func crdtSeqProgram(cfg crdtSeqConfig, ops []crdtOp) string {
	deltas := 1
	for _, o := range ops {
		if o.op == 0 || o.op == 1 {
			deltas++
		}
	}
	full := 0
	if cfg.full {
		full = 1
	}
	words := 4*cfg.capacity + 2
	r := strings.NewReplacer(
		"$RCAP", fmt.Sprint(cfg.replicas*cfg.capacity),
		"$RIW", fmt.Sprint(cfg.replicas*words),
		"$RR", fmt.Sprint(cfg.replicas*cfg.replicas),
		"$CAP", fmt.Sprint(cfg.capacity),
		"$IW", fmt.Sprint(words),
		"$SW", fmt.Sprint(6*cfg.capacity+2),
		"$D", fmt.Sprint(deltas),
		"$R", fmt.Sprint(cfg.replicas),
		"$FULL", fmt.Sprint(full),
		"$TLEN", fmt.Sprint(4*len(ops)),
		"$NOPS", fmt.Sprint(len(ops)),
		"$TRACE", crdtTraceLiteral(ops),
	)
	return crdtDriverPrelude + r.Replace(crdtSeqDriver)
}

// ---------------------------------------------------------------------------
// The model: Fugue as a set of nodes (Algorithm 1 of the paper).
// ---------------------------------------------------------------------------

type crdtSeqNode struct {
	id, parent, right, value uint64
	rightChild, deleted      bool
}

type crdtSeqState map[uint64]*crdtSeqNode

func (s crdtSeqState) clone() crdtSeqState {
	c := crdtSeqState{}
	for id, n := range s {
		copied := *n
		c[id] = &copied
	}
	return c
}

// children are the left and the right children of every node (0 is the
// root), each list in increasing id order (section 4.1: "siblings are
// sorted by their IDs").
func (s crdtSeqState) children() (left, right map[uint64][]uint64) {
	left, right = map[uint64][]uint64{}, map[uint64][]uint64{}
	for id, n := range s {
		if n.rightChild {
			right[n.parent] = append(right[n.parent], id)
		} else {
			left[n.parent] = append(left[n.parent], id)
		}
	}
	for _, m := range []map[uint64][]uint64{left, right} {
		for _, list := range m {
			sort.Slice(list, func(i, j int) bool { return list[i] < list[j] })
		}
	}
	return left, right
}

// order is the in-order traversal including deleted nodes: the left
// children's subtrees, the node, the right children's subtrees.
func (s crdtSeqState) order() []uint64 {
	left, right := s.children()
	var list []uint64
	var walk func(id uint64)
	walk = func(id uint64) {
		for _, child := range left[id] {
			walk(child)
		}
		if id != 0 {
			list = append(list, id)
		}
		for _, child := range right[id] {
			walk(child)
		}
	}
	walk(0)
	return list
}

func (s crdtSeqState) visible() []uint64 {
	var ids []uint64
	for _, id := range s.order() {
		if !s[id].deleted {
			ids = append(ids, id)
		}
	}
	return ids
}

func (s crdtSeqState) text() string {
	var b strings.Builder
	for _, id := range s.visible() {
		b.WriteByte(byte(s[id].value))
	}
	return b.String()
}

func (s crdtSeqState) sortedIDs() []uint64 {
	ids := make([]uint64, 0, len(s))
	for id := range s {
		ids = append(ids, id)
	}
	sort.Slice(ids, func(i, j int) bool { return ids[i] < ids[j] })
	return ids
}

// vector is the greatest sequence number held per actor.
func (s crdtSeqState) vector(n int) []uint64 {
	vv := make([]uint64, n)
	for id := range s {
		if seq := id & (1<<48 - 1); seq > vv[id>>48] {
			vv[id>>48] = seq
		}
	}
	return vv
}

func crdtSeqFlags(n *crdtSeqNode) uint64 {
	var f uint64
	if n.rightChild {
		f |= 1
	}
	if n.deleted {
		f |= 2
	}
	return f
}

func crdtSeqMix(h, w uint64) uint64 {
	a := h ^ w
	b := a ^ a<<13
	d := b ^ b>>7
	return d ^ d<<17
}

// words renders the driver's output line for the state.
func (s crdtSeqState) words(n int, full bool, code, q1, q2 uint64) []uint64 {
	ids := s.sortedIDs()
	at := map[uint64]uint64{}
	for i, id := range ids {
		at[id] = uint64(i)
	}
	var nodes, order, values []uint64
	for _, id := range ids {
		node := s[id]
		nodes = append(nodes, id, node.parent, node.right, node.value, crdtSeqFlags(node))
	}
	for _, id := range s.order() {
		slot := at[id]
		if s[id].deleted {
			slot |= 1 << 31
		} else {
			values = append(values, s[id].value)
		}
		order = append(order, slot)
	}
	vv := s.vector(n)
	hash := func(list []uint64) uint64 {
		h := uint64(11400714819323198485)
		for _, w := range list {
			h = crdtSeqMix(h, w)
		}
		return h
	}
	words := []uint64{code, q1, q2, 1, uint64(len(ids)), uint64(len(values)), hash(nodes), hash(vv), hash(order), hash(values)}
	if full {
		words = append(words, nodes...)
		words = append(words, vv...)
		words = append(words, order...)
		words = append(words, values...)
	}
	return words
}

// crdtSeqJoin is the join by definition: the union of the nodes, deleted
// where either side deleted.
func crdtSeqJoin(a, b crdtSeqState) crdtSeqState {
	out := a.clone()
	for id, n := range b {
		if held, ok := out[id]; ok {
			held.deleted = held.deleted || n.deleted
		} else {
			copied := *n
			out[id] = &copied
		}
	}
	return out
}

type crdtSeqDelta struct {
	insert  bool
	node    crdtSeqNode
	eventID int
}

// crdtSeqOrigin records where an element was inserted: its neighbors in
// the traversal that includes deleted nodes (0: the start or the end).
type crdtSeqOrigin struct{ left, right uint64 }

type crdtSeqModel struct {
	cfg     crdtSeqConfig
	states  []crdtSeqState
	seen    []map[int]bool
	deltas  []crdtSeqDelta
	origins map[uint64]crdtSeqOrigin
	events  int
	// Counters the tests use to show a trace exercised what it claims.
	full, orphans, siblings, duplicates int
}

func newCrdtSeqModel(cfg crdtSeqConfig) *crdtSeqModel {
	m := &crdtSeqModel{cfg: cfg, origins: map[uint64]crdtSeqOrigin{}}
	for i := 0; i < cfg.replicas; i++ {
		m.states = append(m.states, crdtSeqState{})
		m.seen = append(m.seen, map[int]bool{})
	}
	return m
}

// insert is Algorithm 1, lines 21 to 29.
func (m *crdtSeqModel) insert(r int, position, value uint64) (code, id, parent uint64) {
	s := m.states[r]
	visible := s.visible()
	if position > uint64(len(visible)) {
		return crdtInvalid, 0, 0
	}
	if len(s) == m.cfg.capacity {
		m.full++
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
	id = crdtDot(r, s.vector(m.cfg.replicas)[r]+1)
	node := &crdtSeqNode{id: id, value: value, right: rightOrigin}
	if len(right[leftOrigin]) == 0 {
		node.parent, node.rightChild = leftOrigin, true
	} else {
		node.parent = rightOrigin
	}
	s[id] = node
	m.origins[id] = crdtSeqOrigin{leftOrigin, rightOrigin}
	m.deltas = append(m.deltas, crdtSeqDelta{insert: true, node: *node, eventID: m.events})
	m.seen[r][m.events] = true
	m.events++
	return crdtOk, id, node.parent
}

func (m *crdtSeqModel) remove(r int, position uint64) (code, id uint64) {
	s := m.states[r]
	visible := s.visible()
	if position >= uint64(len(visible)) {
		return crdtInvalid, 0
	}
	id = visible[position]
	s[id].deleted = true
	m.deltas = append(m.deltas, crdtSeqDelta{node: crdtSeqNode{id: id}, eventID: m.events})
	m.seen[r][m.events] = true
	m.events++
	return crdtOk, id
}

func (m *crdtSeqModel) step(o crdtOp) string {
	r := int(o.r)
	s := m.states[r]
	var code, q1, q2 uint64
	switch o.op {
	case 0:
		code, q1, q2 = m.insert(r, o.x, o.y)
	case 1:
		code, q1 = m.remove(r, o.x)
	case 4, 10:
		capacity := m.cfg.capacity
		if o.op == 10 {
			capacity = int(o.y)
		}
		joined := crdtSeqJoin(s, m.states[o.x])
		if len(joined) > capacity {
			code = crdtFull
			m.full++
		} else {
			m.states[r] = joined
			for id := range m.seen[o.x] {
				m.seen[r][id] = true
			}
		}
	case 5:
		d := m.deltas[o.x]
		if d.insert {
			_, present := s[d.node.id]
			_, hasParent := s[d.node.parent]
			_, hasRight := s[d.node.right]
			switch {
			case present:
				m.duplicates++
				m.seen[r][d.eventID] = true
			case (d.node.parent != 0 && !hasParent) || (d.node.right != 0 && !hasRight):
				code = crdtInvalid
				m.orphans++
			case len(s) == m.cfg.capacity:
				code = crdtFull
				m.full++
			default:
				for _, n := range s {
					if n.parent == d.node.parent && n.rightChild == d.node.rightChild {
						m.siblings++
						break
					}
				}
				node := d.node
				s[node.id] = &node
				m.seen[r][d.eventID] = true
			}
		} else if node, ok := s[d.node.id]; !ok {
			code = crdtInvalid
			m.orphans++
		} else {
			if !node.deleted {
				q1 = 1
			}
			node.deleted = true
			m.seen[r][d.eventID] = true
		}
	}
	return crdtLine(m.states[r].words(m.cfg.replicas, m.cfg.full, code, q1, q2))
}

// intention checks, for every node the replica holds, that it lies between
// the neighbors it was inserted between (Fugue satisfies the strong list
// specification, paper Theorem 1; here it is tested, state by state).
func (m *crdtSeqModel) intention(r int) error {
	s := m.states[r]
	at := map[uint64]int{}
	for i, id := range s.order() {
		at[id] = i
	}
	for id := range s {
		o := m.origins[id]
		if o.left != 0 {
			if p, ok := at[o.left]; !ok || p >= at[id] {
				return fmt.Errorf("replica %d: node %x is not after its left neighbor %x", r, id, o.left)
			}
		}
		if o.right != 0 {
			if p, ok := at[o.right]; !ok || p <= at[id] {
				return fmt.Errorf("replica %d: node %x is not before its right neighbor %x", r, id, o.right)
			}
		}
	}
	return nil
}

// crdtSeqTrace generates a trace. Each replica has a cursor: most inserts
// continue a run after the previous one (typing), some go before it
// (typing backward), the rest go to a random position. Deltas are
// delivered at random later points, possibly several times and in any
// order. `inserts` bounds the successful inserts of a roomy trace so that
// nothing can report Full. With `gossip` there is no full-state merge
// before the end: replicas learn of each other through deltas only, most
// of them delivered in the order of issue (so few are refused) but late,
// and a third of the inserts go to the first few positions, so that
// replicas insert next to the same nodes concurrently and the deltas meet
// siblings.
func crdtSeqTrace(random *rand.Rand, cfg crdtSeqConfig, length, inserts, syncEvery int, tight, gossip bool) []crdtOp {
	var ops []crdtOp
	model := newCrdtSeqModel(crdtSeqConfig{replicas: cfg.replicas, capacity: cfg.capacity})
	cursor := make([]uint64, cfg.replicas)
	next := make([]int, cfg.replicas)
	made := 0
	push := func(o crdtOp) bool {
		line := model.step(o)
		ops = append(ops, o)
		return strings.HasPrefix(line, "0000000000000000 ")
	}
	replica := func() uint64 { return uint64(random.Intn(cfg.replicas)) }
	for len(ops) < length {
		r := replica()
		shown := uint64(len(model.states[r].visible()))
		switch p := random.Intn(100); {
		case p < 38:
			if !tight && made >= inserts {
				continue
			}
			position := uint64(random.Intn(int(shown) + 1))
			switch q := random.Intn(10); {
			case q < 6 && cursor[r] <= shown:
				position = cursor[r]
			case q < 8 && cursor[r] >= 1 && cursor[r] <= shown+1:
				position = cursor[r] - 1
			}
			if gossip && random.Intn(3) == 0 {
				position = uint64(random.Intn(4))
				if position > shown {
					position = shown
				}
			}
			if random.Intn(40) == 0 {
				position = shown + 1 + uint64(random.Intn(3))
			}
			if push(crdtOp{0, r, position, uint64(1000 + len(ops))}) {
				cursor[r] = position + 1
				made++
			}
		case p < 48:
			position := uint64(random.Intn(int(shown) + 2))
			push(crdtOp{1, r, position, 0})
		case p < 55:
			if !gossip {
				push(crdtOp{4, r, replica(), 0})
			} else if next[r] < len(model.deltas) {
				push(crdtOp{5, r, uint64(next[r]), 0})
				next[r]++
			}
		case p < 96:
			if gossip && random.Intn(4) != 0 {
				if next[r] < len(model.deltas) {
					push(crdtOp{5, r, uint64(next[r]), 0})
					next[r]++
				}
			} else if n := len(model.deltas); n > 0 {
				id := random.Intn(n)
				if random.Intn(3) != 0 && n > 8 {
					id = n - 1 - random.Intn(8)
				}
				push(crdtOp{5, r, uint64(id), 0})
			}
		default:
			if tight {
				push(crdtOp{10, r, replica(), uint64(random.Intn(cfg.capacity + 1))})
			}
		}
		if syncEvery > 0 && len(ops)%syncEvery == 0 {
			for i := 0; i < cfg.replicas; i++ {
				for j := 0; j < cfg.replicas; j++ {
					if i != j {
						push(crdtOp{4, uint64(i), uint64(j), 0})
					}
				}
			}
		}
	}
	return ops
}

func crdtSeqDescribe(ops []crdtOp) func(int) string {
	names := map[uint64]string{0: "seq_insert", 1: "seq_delete", 4: "seq_merge", 5: "seq_apply_insert/seq_apply_delete", 10: "seq_merge(capacity)"}
	return func(i int) string {
		return fmt.Sprintf("%s r=%d x=%d y=%d", names[ops[i].op], ops[i].r, ops[i].x, ops[i].y)
	}
}

func crdtSeqSync(replicas int) []crdtOp {
	var ops []crdtOp
	for round := 0; round < 2; round++ {
		for i := 0; i < replicas; i++ {
			for j := 0; j < replicas; j++ {
				if i != j {
					ops = append(ops, crdtOp{4, uint64(i), uint64(j), 0})
				}
			}
		}
	}
	return ops
}

// crdtSeqRun runs the ops through the model and the compiled driver,
// compares every line, checks intention preservation at the touched
// replica every `checkEvery` operations and at every replica at the end,
// and returns the model and the driver's output lines.
func crdtSeqRun(t *testing.T, name string, cfg crdtSeqConfig, ops []crdtOp, checkEvery int) (*crdtSeqModel, []string) {
	t.Helper()
	model := newCrdtSeqModel(cfg)
	want := make([]string, len(ops))
	for i, o := range ops {
		want[i] = model.step(o)
		if i%checkEvery == 0 {
			if err := model.intention(int(o.r)); err != nil {
				t.Fatalf("%s: operation %d (%s): %v", name, i, crdtSeqDescribe(ops)(i), err)
			}
		}
	}
	for r := range model.states {
		if err := model.intention(r); err != nil {
			t.Fatalf("%s: final state: %v", name, err)
		}
	}
	got := crdtRun(t, name, crdtSeqProgram(cfg, ops))
	crdtCompareLines(t, name, got, want, crdtSeqDescribe(ops))
	return model, strings.Split(strings.TrimRight(got, "\n"), "\n")
}

// crdtSeqText reads the visible values of a full output line as text.
func crdtSeqText(t *testing.T, line string, replicas int) string {
	t.Helper()
	fields := strings.Fields(line)
	var count, shown int
	fmt.Sscanf(fields[4], "%x", &count)
	fmt.Sscanf(fields[5], "%x", &shown)
	values := fields[10+5*count+replicas+count:]
	if len(values) != shown {
		t.Fatalf("line has %d visible values, header says %d", len(values), shown)
	}
	var b strings.Builder
	for _, v := range values {
		var ch int
		fmt.Sscanf(v, "%x", &ch)
		b.WriteByte(byte(ch))
	}
	return b.String()
}

// crdtSeqScript builds scripted traces: typed text, with the delta index
// of every successful mutation in order of issue.
type crdtSeqScript struct {
	ops    []crdtOp
	deltas int
}

func (s *crdtSeqScript) insert(r int, position int, ch byte) int {
	s.ops = append(s.ops, crdtOp{0, uint64(r), uint64(position), uint64(ch)})
	s.deltas++
	return s.deltas - 1
}

// typed types `text` forward from `position` and returns the delta ids.
func (s *crdtSeqScript) typed(r int, position int, text string) []int {
	var ids []int
	for i := 0; i < len(text); i++ {
		ids = append(ids, s.insert(r, position+i, text[i]))
	}
	return ids
}

// typedBack types `text` backward: its last character first, every
// character at `position`, in front of the one typed before it.
func (s *crdtSeqScript) typedBack(r int, position int, text string) []int {
	var ids []int
	for i := len(text) - 1; i >= 0; i-- {
		ids = append(ids, s.insert(r, position, text[i]))
	}
	return ids
}

func (s *crdtSeqScript) remove(r int, position int) int {
	s.ops = append(s.ops, crdtOp{1, uint64(r), uint64(position), 0})
	s.deltas++
	return s.deltas - 1
}

func (s *crdtSeqScript) merge(r, from int) {
	s.ops = append(s.ops, crdtOp{4, uint64(r), uint64(from), 0})
}

func (s *crdtSeqScript) apply(r, delta int) {
	s.ops = append(s.ops, crdtOp{5, uint64(r), uint64(delta), 0})
}

func (s *crdtSeqScript) sync(replicas int) {
	s.ops = append(s.ops, crdtSeqSync(replicas)...)
}

// crdtSeqScenario runs a script on full output and requires every replica
// to end with the visible text `want`, read from the driver's own lines.
func crdtSeqScenario(t *testing.T, name string, replicas int, script *crdtSeqScript, want string) (*crdtSeqModel, []string) {
	t.Helper()
	cfg := crdtSeqConfig{replicas: replicas, capacity: 64, full: true}
	script.sync(replicas)
	model, lines := crdtSeqRun(t, name, cfg, script.ops, 1)
	last := map[uint64]string{}
	for i, o := range script.ops {
		last[o.r] = lines[i]
	}
	for r := 0; r < replicas; r++ {
		if got := crdtSeqText(t, last[uint64(r)], replicas); got != want {
			t.Fatalf("%s: replica %d reads %q, want %q", name, r, got, want)
		}
	}
	if groups := crdtCheckConvergence(t, name, lines, script.ops, model.seen); groups != 1 {
		t.Fatalf("%s: after anti-entropy the replicas form %d groups, want 1", name, groups)
	}
	return model, lines
}

func TestE2EStdlibCrdtSeq(t *testing.T) {
	type shape struct {
		name            string
		capacity        int
		length, inserts int
		tight, full     bool
		gossip          bool
		checkEvery      int
	}
	shapes := []shape{
		{"roomy", 150, 500, 150, false, true, false, 1},
		{"tight", 12, 500, 0, true, true, false, 1},
		{"gossip", 150, 700, 150, false, true, true, 1},
	}
	for _, replicas := range []int{3, 4, 5} {
		for _, sh := range shapes {
			name := fmt.Sprintf("crdt_seq_%s_%d", sh.name, replicas)
			t.Run(name, func(t *testing.T) {
				t.Parallel()
				crdtSeqGenerated(t, name, replicas, sh.capacity, sh.length, sh.inserts, sh.tight, sh.full, sh.gossip, sh.checkEvery)
			})
		}
	}
	// A document longer than several index blocks (256 slots each), so the
	// block counts carry across boundaries; lines are digests.
	t.Run("crdt_seq_blocks_3", func(t *testing.T) {
		t.Parallel()
		crdtSeqGenerated(t, "crdt_seq_blocks_3", 3, 1100, 3200, 1100, false, false, false, 40)
	})

	// The interleaving traces of docs/notes/crdt-research-2026-11.md,
	// Decision 4. The expected texts are written out; each is also what the
	// model computes, and what every replica prints after anti-entropy.
	t.Run("forward_non_interleaving", func(t *testing.T) {
		t.Parallel()
		// Fugue appendix A.1: A types "ab", B concurrently inserts "x" into
		// the empty document. "axb" must not occur.
		s := &crdtSeqScript{}
		s.typed(0, 0, "ab")
		s.typed(1, 0, "x")
		crdtSeqScenario(t, "crdt_seq_forward", 2, s, "abx")
	})
	t.Run("forward_runs_by_delta", func(t *testing.T) {
		t.Parallel()
		// Three replicas type a run each at the same place, concurrently;
		// a fourth receives the characters one at a time, round-robin, so
		// every delta meets concurrent siblings. No run is interleaved.
		s := &crdtSeqScript{}
		base := s.typed(3, 0, "[]")
		for r := 0; r < 3; r++ {
			for _, d := range base {
				s.apply(r, d)
			}
		}
		var runs [][]int
		for r, text := range []string{"aaaaaaaa", "bbbbbbbb", "cccccccc"} {
			runs = append(runs, s.typed(r, 1, text))
		}
		for i := 0; i < 8; i++ {
			for r := 2; r >= 0; r-- {
				s.apply(3, runs[r][i])
			}
		}
		crdtSeqScenario(t, "crdt_seq_forward_runs", 4, s, "[aaaaaaaabbbbbbbbcccccccc]")
	})
	t.Run("backward_non_interleaving_one_replica", func(t *testing.T) {
		t.Parallel()
		// Fugue appendix A.1.8 (RGA): A inserts "b", then "a" in front of
		// it; B concurrently inserts "x". RGA gives "axb".
		s := &crdtSeqScript{}
		s.typedBack(0, 0, "ab")
		s.typed(1, 0, "x")
		crdtSeqScenario(t, "crdt_seq_backward", 2, s, "abx")
	})
	t.Run("backward_runs_by_delta", func(t *testing.T) {
		t.Parallel()
		s := &crdtSeqScript{}
		base := s.typed(3, 0, "[]")
		for r := 0; r < 3; r++ {
			for _, d := range base {
				s.apply(r, d)
			}
		}
		var runs [][]int
		for r, text := range []string{"aaaaaaaa", "bbbbbbbb", "cccccccc"} {
			runs = append(runs, s.typedBack(r, 1, text))
		}
		for i := 0; i < 8; i++ {
			for r := 2; r >= 0; r-- {
				s.apply(3, runs[r][i])
			}
		}
		crdtSeqScenario(t, "crdt_seq_backward_runs", 4, s, "[aaaaaaaabbbbbbbbcccccccc]")
	})
	t.Run("backward_non_interleaving_multi_replica", func(t *testing.T) {
		t.Parallel()
		// Fugue appendix A.1.9 (Yjs 13.6.8): replica 2 inserts "b";
		// replica 0 receives it and inserts "a" in front; replica 1
		// concurrently inserts "x". Yjs prints "axb".
		s := &crdtSeqScript{}
		b := s.insert(2, 0, 'b')
		s.apply(0, b)
		s.insert(0, 0, 'a')
		s.insert(1, 0, 'x')
		crdtSeqScenario(t, "crdt_seq_backward_multi", 3, s, "xab")
	})
	t.Run("fugue_figure_6", func(t *testing.T) {
		t.Parallel()
		// Three replicas concurrently insert A, B, C; a replica holding
		// only A and C inserts X between them. The result is AXBC.
		s := &crdtSeqScript{}
		s.insert(0, 0, 'A')
		s.insert(1, 0, 'B')
		s.insert(2, 0, 'C')
		s.merge(0, 2)
		s.insert(0, 1, 'X')
		crdtSeqScenario(t, "crdt_seq_figure6", 3, s, "AXBC")
	})
	t.Run("fugue_figure_7_plain_fugue_order", func(t *testing.T) {
		t.Parallel()
		// As figure 6, and a replica holding only A and B concurrently
		// inserts Y between them. X and Y are both right children of A
		// with different right origins. FugueMax orders them by their
		// right origins (AXYBC); this version is plain Fugue and orders
		// them by id, so with X from the higher actor the result is AYXBC.
		// This is the trace that must change if FugueMax is adopted.
		s := &crdtSeqScript{}
		s.insert(0, 0, 'A')
		s.insert(1, 0, 'B')
		s.insert(2, 0, 'C')
		s.merge(2, 0)
		s.insert(2, 1, 'X')
		s.merge(1, 0)
		s.insert(1, 1, 'Y')
		crdtSeqScenario(t, "crdt_seq_figure7", 3, s, "AYXBC")
	})
	t.Run("papoc_figure_2", func(t *testing.T) {
		t.Parallel()
		// Kleppmann et al. 2019, figure 2: two users insert a word each
		// between "Hello" and "!". The words must not mix.
		s := &crdtSeqScript{}
		s.typed(0, 0, "Hello!")
		s.merge(1, 0)
		s.typed(0, 5, " Alice")
		s.typed(1, 5, " Charlie")
		crdtSeqScenario(t, "crdt_seq_papoc2", 2, s, "Hello Alice Charlie!")
	})
	t.Run("papoc_figure_4", func(t *testing.T) {
		t.Parallel()
		// Figure 4: user 1 types " reader" after "Hello", moves back and
		// types " dear" after "Hello"; user 2 concurrently inserts
		// " Alice". "Hello dear Alice reader!" is the anomaly.
		s := &crdtSeqScript{}
		s.typed(0, 0, "Hello!")
		s.merge(1, 0)
		s.typed(0, 5, " reader")
		s.typed(0, 5, " dear")
		s.typed(1, 5, " Alice")
		crdtSeqScenario(t, "crdt_seq_papoc4", 2, s, "Hello dear reader Alice!")
	})
	t.Run("delete_idempotent_and_commutes", func(t *testing.T) {
		t.Parallel()
		s := &crdtSeqScript{}
		typed := s.typed(0, 0, "abcd")
		s.merge(1, 0)
		s.merge(2, 0)
		d0 := s.remove(0, 1)     // r0 deletes b
		d1 := s.remove(1, 1)     // r1 deletes b concurrently
		d2 := s.remove(2, 2)     // r2 deletes c
		x := s.insert(1, 1, 'X') // r1 inserts after a, next to the tombstone
		// Replica 3 has nothing: a delete before its insert is refused.
		refused := len(s.ops)
		s.apply(3, d0)
		for _, d := range typed {
			s.apply(3, d)
		}
		// Every order, with duplicates.
		for _, d := range []int{d2, d0, d1, d0, x, d2} {
			s.apply(3, d)
		}
		for _, d := range []int{d1, d2, d1, x, d0, x} {
			s.apply(0, d)
		}
		for _, d := range []int{x, d0, d2, d2} {
			s.apply(2, d)
		}
		model, lines := crdtSeqScenario(t, "crdt_seq_delete", 4, s, "aXd")
		if !strings.HasPrefix(lines[refused], crdtLine([]uint64{crdtInvalid})) {
			t.Fatalf("a delete delivered before its insert: got %s, want Invalid", lines[refused])
		}
		if model.orphans != 1 {
			t.Fatalf("%d refused deltas, want 1", model.orphans)
		}
	})
	t.Run("errors_write_nothing", func(t *testing.T) {
		t.Parallel()
		got := crdtRun(t, "crdt_seq_errors", crdtDriverPrelude+crdtSeqErrors)
		if !strings.HasSuffix(strings.TrimRight(got, "\n"), crdtLine([]uint64{8})) {
			t.Fatalf("the error script stopped early:\n%s", tailLines(got, 3))
		}
	})
	t.Run("insert_before_its_origins_is_refused", func(t *testing.T) {
		t.Parallel()
		s := &crdtSeqScript{}
		a := s.insert(0, 0, 'a')
		b := s.insert(0, 1, 'b')
		q := s.insert(2, 0, 'q')
		// r1 holds a and q and inserts m between them: m is a right child
		// of a whose right origin is q.
		s.apply(1, a)
		s.apply(1, q)
		m := s.insert(1, 1, 'm')
		// r3: b before its parent a; m before its parent; m with its
		// parent but without its right origin q. All refused, then
		// accepted once the origins are there.
		first := len(s.ops)
		s.apply(3, b)
		s.apply(3, m)
		s.apply(3, a)
		s.apply(3, m)
		s.apply(3, q)
		s.apply(3, m)
		s.apply(3, b)
		model, lines := crdtSeqScenario(t, "crdt_seq_orphans", 4, s, "abmq")
		for i, code := range []uint64{crdtInvalid, crdtInvalid, crdtOk, crdtInvalid, crdtOk, crdtOk, crdtOk} {
			if !strings.HasPrefix(lines[first+i], crdtLine([]uint64{code})) {
				t.Fatalf("delivery %d: got %s, want code %d", i, lines[first+i], code)
			}
		}
		if model.orphans != 3 {
			t.Fatalf("%d refused deltas, want 3", model.orphans)
		}
	})
}

// crdtSeqErrors is a scripted driver for the error paths: every failing
// call is followed by a comparison of the whole state (nodes, vector,
// index) with a snapshot taken before it. It prints a marker before each
// group, so a failed assertion is located by the last marker printed.
const crdtSeqErrors = `
same_node: (a: crdt.SeqNode, b: crdt.SeqNode): Bool = a.id == b.id && a.parent == b.parent && a.right == b.right && a.value == b.value && a.flags == b.flags

unchanged: (n: []crdt.SeqNode, v: []u64, x: []u32, n0: []crdt.SeqNode, v0: []u64, x0: []u32): Bool {
  ok: Bool = true
  i: u32 = 0
  while i < len(n) {
    ok = ok && same_node(n[i], n0[i])
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(v) {
    ok = ok && v[i] == v0[i]
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(x) {
    ok = ok && x[i] == x0[i]
    i = i + u32(1)
  }
  ok
}

node_err: (r: Result[crdt.SeqNode, crdt.Error]): u64 = r ? | .Ok(v) => u64(0) | .Err(e) => err_code(e)
node_of: (r: Result[crdt.SeqNode, crdt.Error]): crdt.SeqNode = r ? | .Ok(v) => v | .Err(e) => crdt.SeqNode { id: u64(0), parent: u64(0), right: u64(0), value: u64(0), flags: u64(0) }

// The calls under test, over the first cap records of the node storage and
// the first xw words of the index.
ins: (n: [*]crdt.SeqNode, cap: u32, c: u32, v: [*]u64, x: [*]u32, xw: u32, actor: u32, position: u32): u64 {
  node_err(crdt.seq_insert(n[u32(0):cap], c, v, x[u32(0):xw], actor, position, u64(1)))
}
del: (n: [*]crdt.SeqNode, c: u32, x: [*]u32, position: u32): Result[u64, crdt.Error] = crdt.seq_delete(n, c, x, position)
adel: (n: [*]crdt.SeqNode, c: u32, x: [*]u32, xw: u32, id: u64): Result[Bool, crdt.Error] = crdt.seq_apply_delete(n, c, x[u32(0):xw], id)
ains: (n: [*]crdt.SeqNode, cap: u32, c: u32, v: [*]u64, x: [*]u32, node: crdt.SeqNode): Result[u32, crdt.Error] {
  crdt.seq_apply_insert(n[u32(0):cap], c, v, x, node)
}
vis: (n: []crdt.SeqNode, c: u32, x: []u32): Result[u32, crdt.Error] = crdt.seq_len(n[u32(0):c], x)
rd: (n: []crdt.SeqNode, c: u32, x: []u32, out: [*]u64, ow: u32): Result[u32, crdt.Error] = crdt.seq_read(n[u32(0):c], x, out[u32(0):ow])
valid: (n: []crdt.SeqNode, c: u32, v: []u64): Bool = crdt.seq_valid(n[u32(0):c], v)
idx: (n: []crdt.SeqNode, c: u32, x: [*]u32, xw: u32, sc: [*]u32, sw: u32): Result[u32, crdt.Error] = crdt.seq_index(n[u32(0):c], x[u32(0):xw], sc[u32(0):sw])
mrg: (d: [*]crdt.SeqNode, dv: [*]u64, a: []crdt.SeqNode, ac: u32, av: []u64, b: []crdt.SeqNode, bc: u32, bv: []u64): Result[u32, crdt.Error] {
  none: [1]u32
  crdt.seq_merge(d, dv, span(&none)[u32(0):u32(0)], a[u32(0):ac], av, b[u32(0):bc], bv)
}
mrgx: (d: [*]crdt.SeqNode, dv: [*]u64, x: [*]u32, a: []crdt.SeqNode, av: []u64, b: []crdt.SeqNode, bv: []u64): Result[u32, crdt.Error] {
  crdt.seq_merge(d, dv, x, a[u32(0):u32(1)], av, b[u32(0):u32(1)], bv)
}
same_index: (x: []u32, y: []u32): Bool {
  ok: Bool = true
  i: u32 = 0
  while i < len(x) {
    ok = ok && x[i] == y[i]
    i = i + u32(1)
  }
  ok
}
ok_u32: (r: Result[u32, crdt.Error]): u32 = value_u32(r, u32(4294967295))

mark: (k: u64): () {
  emit(k)
  newline()
}

main: (): i32 {
  n: [8]crdt.SeqNode
  v: [2]u64
  x: [34]u32
  n0: [8]crdt.SeqNode
  v0: [2]u64
  x0: [34]u32
  sc: [50]u32
  out: [8]u64
  c: u32 = 0
  mark(u64(1))
  // The empty sequence: a zeroed index is valid.
  assert(ok_u32(vis(view(&n), u32(0), view(&x))) == u32(0))
  assert(ok_u32(rd(view(&n), u32(0), view(&x), span(&out), u32(8))) == u32(0))
  assert(valid(view(&n), u32(0), view(&v)))
  assert(crdt.seq_index_words(u32(8)) == u64(34) && crdt.seq_scratch_words(u32(8)) == u64(50))
  // "abc" by actor 0, then "x" by actor 1 in front.
  a1: crdt.SeqNode = node_of(crdt.seq_insert(span(&n), c, span(&v), span(&x), u32(0), u32(0), u64(97)))
  c = c + u32(1)
  a2: crdt.SeqNode = node_of(crdt.seq_insert(span(&n), c, span(&v), span(&x), u32(0), u32(1), u64(98)))
  c = c + u32(1)
  a3: crdt.SeqNode = node_of(crdt.seq_insert(span(&n), c, span(&v), span(&x), u32(0), u32(2), u64(99)))
  c = c + u32(1)
  b1: crdt.SeqNode = node_of(crdt.seq_insert(span(&n), c, span(&v), span(&x), u32(1), u32(0), u64(120)))
  c = c + u32(1)
  assert(a1.id == crdt.dot_pack(u32(0), u64(1)) && a1.parent == u64(0) && a1.flags == u64(1) && a1.right == u64(0))
  assert(a2.parent == a1.id && a2.flags == u64(1) && a3.parent == a2.id)
  // The root has a right child, so the insert at the front is a left
  // child of the first node, and its right origin is its parent.
  assert(b1.id == crdt.dot_pack(u32(1), u64(1)) && b1.parent == a1.id && b1.right == a1.id && b1.flags == u64(0))
  n0 = n
  v0 = v
  x0 = x
  mark(u64(2))
  // seq_insert: every error, nothing written. A count above the storage,
  // a count the index does not describe, an index too short for the
  // storage, an actor outside the vector, a position past the end, a full
  // store, an exhausted sequence.
  assert(ins(span(&n), u32(8), u32(9), span(&v), span(&x), u32(34), u32(0), u32(0)) == u64(1))
  assert(ins(span(&n), u32(8), u32(3), span(&v), span(&x), u32(34), u32(0), u32(0)) == u64(1))
  assert(ins(span(&n), u32(8), c, span(&v), span(&x), u32(33), u32(0), u32(0)) == u64(1))
  assert(ins(span(&n), u32(8), c, span(&v), span(&x), u32(1), u32(0), u32(0)) == u64(1))
  assert(ins(span(&n), u32(8), c, span(&v), span(&x), u32(34), u32(2), u32(0)) == u64(2))
  assert(ins(span(&n), u32(8), c, span(&v), span(&x), u32(34), u32(0), u32(5)) == u64(5))
  assert(ins(span(&n), c, c, span(&v), span(&x), u32(34), u32(0), u32(0)) == u64(4))
  assert(unchanged(view(&n), view(&v), view(&x), view(&n0), view(&v0), view(&x0)))
  v[1] = u64(281474976710655)
  assert(ins(span(&n), u32(8), c, span(&v), span(&x), u32(34), u32(1), u32(0)) == u64(3))
  v[1] = u64(1)
  assert(unchanged(view(&n), view(&v), view(&x), view(&n0), view(&v0), view(&x0)))
  mark(u64(3))
  // seq_delete, seq_apply_delete, seq_read, seq_len.
  assert(code_u64(del(span(&n), c, span(&x), u32(4))) == u64(5))
  assert(code_u64(del(span(&n), u32(2), span(&x), u32(0))) == u64(1))
  assert(code_bool(adel(span(&n), c, span(&x), u32(34), crdt.dot_pack(u32(1), u64(2)))) == u64(5))
  assert(code_bool(adel(span(&n), c, span(&x), u32(20), a1.id)) == u64(1))
  out[0] = u64(7)
  out[2] = u64(7)
  assert(code_u32(rd(view(&n), c, view(&x), span(&out), u32(3))) == u64(4))
  assert(code_u32(rd(view(&n), u32(3), view(&x), span(&out), u32(8))) == u64(1))
  assert(code_u32(vis(view(&n), u32(3), view(&x))) == u64(1))
  assert(out[0] == u64(7) && out[1] == u64(0) && out[2] == u64(7))
  assert(unchanged(view(&n), view(&v), view(&x), view(&n0), view(&v0), view(&x0)))
  assert(ok_u32(rd(view(&n), c, view(&x), span(&out), u32(8))) == u32(4))
  assert(out[0] == u64(120) && out[1] == u64(97) && out[2] == u64(98) && out[3] == u64(99))
  // Deleting "b": the id is the delta; a second application changes
  // nothing; the node stays.
  assert(value_u64(del(span(&n), c, span(&x), u32(2)), u64(0)) == a2.id)
  assert(code_bool(adel(span(&n), c, span(&x), u32(34), a2.id)) == u64(0))
  assert(!value_bool(adel(span(&n), c, span(&x), u32(34), a2.id)))
  assert(value_bool(adel(span(&n), c, span(&x), u32(34), a3.id)))
  assert(!value_bool(adel(span(&n), c, span(&x), u32(34), a3.id)))
  assert(ok_u32(vis(view(&n), c, view(&x))) == u32(2))
  assert(valid(view(&n), c, view(&v)))
  n0 = n
  v0 = v
  x0 = x
  mark(u64(4))
  // seq_apply_insert: malformed and conflicting nodes, missing origins,
  // a full store; nothing written.
  good: crdt.SeqNode = crdt.SeqNode { id: crdt.dot_pack(u32(1), u64(2)), parent: a3.id, right: u64(0), value: u64(5), flags: u64(1) }
  bad: crdt.SeqNode = good
  bad.id = crdt.dot_pack(u32(2), u64(1))
  assert(code_u32(ains(span(&n), u32(8), c, span(&v), span(&x), bad)) == u64(2))
  bad = good
  bad.id = crdt.dot_pack(u32(1), u64(0))
  assert(code_u32(ains(span(&n), u32(8), c, span(&v), span(&x), bad)) == u64(5))
  bad = good
  bad.flags = u64(5)
  assert(code_u32(ains(span(&n), u32(8), c, span(&v), span(&x), bad)) == u64(5))
  bad = good
  bad.flags = u64(0)
  assert(code_u32(ains(span(&n), u32(8), c, span(&v), span(&x), bad)) == u64(5))
  bad = good
  bad.parent = u64(0)
  bad.flags = u64(0)
  assert(code_u32(ains(span(&n), u32(8), c, span(&v), span(&x), bad)) == u64(5))
  bad = good
  bad.parent = good.id
  assert(code_u32(ains(span(&n), u32(8), c, span(&v), span(&x), bad)) == u64(5))
  bad = good
  bad.right = a3.id
  assert(code_u32(ains(span(&n), u32(8), c, span(&v), span(&x), bad)) == u64(5))
  bad = good
  bad.parent = crdt.dot_pack(u32(1), u64(3))
  assert(code_u32(ains(span(&n), u32(8), c, span(&v), span(&x), bad)) == u64(5))
  bad = good
  bad.parent = crdt.dot_pack(u32(0), u64(9))
  assert(code_u32(ains(span(&n), u32(8), c, span(&v), span(&x), bad)) == u64(5))
  bad = good
  bad.right = crdt.dot_pack(u32(0), u64(9))
  assert(code_u32(ains(span(&n), u32(8), c, span(&v), span(&x), bad)) == u64(5))
  bad = a1
  bad.value = u64(1)
  assert(code_u32(ains(span(&n), u32(8), c, span(&v), span(&x), bad)) == u64(5))
  bad = b1
  bad.flags = u64(1)
  bad.right = u64(0)
  assert(code_u32(ains(span(&n), u32(8), c, span(&v), span(&x), bad)) == u64(5))
  assert(code_u32(ains(span(&n), c, c, span(&v), span(&x), good)) == u64(4))
  assert(code_u32(ains(span(&n), u32(8), u32(3), span(&v), span(&x), good)) == u64(1))
  assert(unchanged(view(&n), view(&v), view(&x), view(&n0), view(&v0), view(&x0)))
  // A node already held: nothing changes. The same node carrying a
  // deletion deletes; a new node carrying one arrives deleted.
  assert(ok_u32(ains(span(&n), u32(8), c, span(&v), span(&x), a1)) == c)
  assert(unchanged(view(&n), view(&v), view(&x), view(&n0), view(&v0), view(&x0)))
  gone: crdt.SeqNode = b1
  gone.flags = u64(2)
  assert(ok_u32(ains(span(&n), u32(8), c, span(&v), span(&x), gone)) == c)
  assert(ok_u32(vis(view(&n), c, view(&x))) == u32(1))
  good.flags = u64(3)
  assert(ok_u32(ains(span(&n), u32(8), c, span(&v), span(&x), good)) == c + u32(1))
  c = c + u32(1)
  assert(ok_u32(vis(view(&n), c, view(&x))) == u32(1) && v[1] == u64(2))
  assert(valid(view(&n), c, view(&v)))
  n0 = n
  v0 = v
  x0 = x
  mark(u64(5))
  // seq_index: storage too short, and node arrays that are not a tree.
  // The index is untouched on error.
  assert(code_u32(idx(view(&n), c, span(&x), u32(21), span(&sc), u32(50))) == u64(4))
  assert(code_u32(idx(view(&n), c, span(&x), u32(34), span(&sc), u32(31))) == u64(4))
  assert(code_u32(idx(view(&n), u32(0), span(&x), u32(1), span(&sc), u32(50))) == u64(4))
  assert(ok_u32(idx(view(&n), c, span(&x), u32(34), span(&sc), u32(32))) == u32(1))
  assert(unchanged(view(&n), view(&v), view(&x), view(&n0), view(&v0), view(&x0)))
  wrong: [3]crdt.SeqNode
  p: u64 = crdt.dot_pack(u32(0), u64(1))
  q: u64 = crdt.dot_pack(u32(1), u64(1))
  // A cycle between two actors: each is the right child of the other.
  // seq_valid cannot see it; seq_index refuses it.
  wrong[0] = crdt.SeqNode { id: p, parent: q, right: u64(0), value: u64(1), flags: u64(1) }
  wrong[1] = crdt.SeqNode { id: q, parent: p, right: u64(0), value: u64(2), flags: u64(1) }
  assert(valid(view(&wrong), u32(2), view(&v)))
  assert(code_u32(idx(view(&wrong), u32(2), span(&x), u32(34), span(&sc), u32(50))) == u64(5))
  // A cycle beside a tree.
  wrong[2] = crdt.SeqNode { id: crdt.dot_pack(u32(1), u64(2)), parent: u64(0), right: u64(0), value: u64(3), flags: u64(1) }
  assert(code_u32(idx(view(&wrong), u32(3), span(&x), u32(34), span(&sc), u32(50))) == u64(5))
  // An absent parent.
  wrong[1] = crdt.SeqNode { id: q, parent: crdt.dot_pack(u32(0), u64(7)), right: u64(0), value: u64(2), flags: u64(1) }
  wrong[0] = crdt.SeqNode { id: p, parent: u64(0), right: u64(0), value: u64(1), flags: u64(1) }
  assert(!valid(view(&wrong), u32(2), view(&v)))
  assert(code_u32(idx(view(&wrong), u32(2), span(&x), u32(34), span(&sc), u32(50))) == u64(5))
  // A left child of the root.
  wrong[1] = crdt.SeqNode { id: q, parent: u64(0), right: u64(0), value: u64(2), flags: u64(0) }
  assert(!valid(view(&wrong), u32(2), view(&v)))
  assert(code_u32(idx(view(&wrong), u32(2), span(&x), u32(34), span(&sc), u32(50))) == u64(5))
  assert(unchanged(view(&n), view(&v), view(&x), view(&n0), view(&v0), view(&x0)))
  // seq_valid: flags, a left child whose right origin is not its parent,
  // a sequence number above the vector, an actor outside it, a repeated
  // id, a zero sequence number.
  wrong[1] = crdt.SeqNode { id: q, parent: p, right: u64(0), value: u64(2), flags: u64(1) }
  assert(valid(view(&wrong), u32(2), view(&v)))
  wrong[1].flags = u64(4)
  assert(!valid(view(&wrong), u32(2), view(&v)))
  wrong[1].flags = u64(0)
  assert(!valid(view(&wrong), u32(2), view(&v)))
  wrong[1].right = p
  assert(valid(view(&wrong), u32(2), view(&v)))
  wrong[1].id = crdt.dot_pack(u32(1), u64(3))
  assert(!valid(view(&wrong), u32(2), view(&v)))
  wrong[1].id = crdt.dot_pack(u32(2), u64(1))
  assert(!valid(view(&wrong), u32(2), view(&v)))
  wrong[1].id = p
  assert(!valid(view(&wrong), u32(2), view(&v)))
  wrong[1].id = crdt.dot_pack(u32(0), u64(0))
  assert(!valid(view(&wrong), u32(2), view(&v)))
  mark(u64(6))
  // seq_merge: shapes, and the join of two records of one id that
  // disagree (forged) is the same whichever side comes first.
  d: [8]crdt.SeqNode
  e: [8]crdt.SeqNode
  dv: [2]u64
  v3: [3]u64
  f: [1]crdt.SeqNode
  f[0] = a1
  f[0].value = u64(500)
  f[0].flags = u64(3)
  assert(code_u32(mrg(span(&d), span(&dv), view(&n), c, view(&v), view(&n0), c, view(&v3))) == u64(1))
  assert(code_u32(mrg(span(&d), span(&dv), view(&n), c, view(&v3), view(&n0), c, view(&v))) == u64(1))
  assert(d[0].id == u64(0) && dv[0] == u64(0))
  assert(ok_u32(mrg(span(&d), span(&dv), view(&n), c, view(&v), view(&f), u32(1), view(&v))) == c)
  assert(ok_u32(mrg(span(&e), span(&dv), view(&f), u32(1), view(&v), view(&n), c, view(&v))) == c)
  i: u32 = 0
  while i < u32(8) {
    assert(same_node(d[i], e[i]))
    i = i + u32(1)
  }
  assert(d[0].value == u64(500) && d[0].flags == u64(3) && dv[0] == v[0] && dv[1] == v[1])
  mark(u64(7))
  // seq_merge and the index. Two replicas hold one node; one deleted it.
  // Their join has the same count as the replica that still shows it, so
  // that replica's index would pass the header test and show the deleted
  // element. A merge that fails leaves the index as it was; one that
  // succeeds marks it, and every indexed call is refused until seq_index
  // has run.
  g: [8]crdt.SeqNode
  gv: [2]u64
  gx: [34]u32
  g1: crdt.SeqNode = node_of(crdt.seq_insert(span(&g), u32(0), span(&gv), span(&gx), u32(0), u32(0), u64(7)))
  h: [8]crdt.SeqNode = g
  hx: [34]u32 = gx
  assert(code_u64(del(span(&h), u32(1), span(&hx), u32(0))) == u64(0) && h[0].flags == u64(3))
  assert(ok_u32(vis(view(&g), u32(1), view(&gx))) == u32(1))
  gx0: [34]u32 = gx
  m: [8]crdt.SeqNode
  mv: [2]u64
  assert(code_u32(mrgx(span(&m)[u32(0):u32(0)], span(&mv), span(&gx), view(&g), view(&gv), view(&h), view(&gv))) == u64(4))
  assert(code_u32(mrgx(span(&m), span(&mv), span(&gx), view(&g), view(&v3), view(&h), view(&gv))) == u64(1))
  assert(same_index(view(&gx), view(&gx0)) && m[0].id == u64(0) && mv[0] == u64(0))
  assert(ok_u32(mrgx(span(&m), span(&mv), span(&gx), view(&g), view(&gv), view(&h), view(&gv))) == u32(1))
  assert(m[0].id == g1.id && m[0].flags == u64(3) && mv[0] == u64(1))
  assert(gx[0] == u32(4294967295) && gx[1] == gx0[1] && gx[9] == gx0[9])
  assert(code_u32(vis(view(&m), u32(1), view(&gx))) == u64(1))
  assert(code_u32(rd(view(&m), u32(1), view(&gx), span(&out), u32(8))) == u64(1))
  assert(ins(span(&m), u32(8), u32(1), span(&mv), span(&gx), u32(34), u32(0), u32(0)) == u64(1))
  assert(code_u64(del(span(&m), u32(1), span(&gx), u32(0))) == u64(1))
  assert(code_bool(adel(span(&m), u32(1), span(&gx), u32(34), g1.id)) == u64(1))
  assert(code_u32(ains(span(&m), u32(8), u32(1), span(&mv), span(&gx), a1)) == u64(1))
  assert(ok_u32(idx(view(&m), u32(1), span(&gx), u32(34), span(&sc), u32(50))) == u32(0))
  assert(ok_u32(vis(view(&m), u32(1), view(&gx))) == u32(0))
  assert(ok_u32(rd(view(&m), u32(1), view(&gx), span(&out), u32(8))) == u32(0))
  // A one-word index is marked too; an empty one is accepted.
  one: [1]u32
  assert(ok_u32(mrgx(span(&m), span(&mv), span(&one), view(&g), view(&gv), view(&h), view(&gv))) == u32(1))
  assert(one[0] == u32(4294967295))
  assert(ok_u32(mrgx(span(&m), span(&mv), span(&one)[u32(0):u32(0)], view(&g), view(&gv), view(&h), view(&gv))) == u32(1))
  mark(u64(8))
  42
}
`

func crdtSeqGenerated(t *testing.T, name string, replicas, capacity, length, inserts int, tight, full, gossip bool, checkEvery int) {
	random := rand.New(rand.NewSource(int64(7000 + 10*replicas + len(name))))
	cfg := crdtSeqConfig{replicas: replicas, capacity: capacity, full: full}
	syncEvery := 131
	if gossip {
		syncEvery = 0
	}
	ops := crdtSeqTrace(random, cfg, length, inserts, syncEvery, tight, gossip)
	if !tight {
		ops = append(ops, crdtSeqSync(replicas)...)
	}
	model, lines := crdtSeqRun(t, name, cfg, ops, checkEvery)
	deleted := 0
	for _, n := range model.states[0] {
		if n.deleted {
			deleted++
		}
	}
	t.Logf("%d operations, %d deltas, %d Full, %d deltas refused for a missing origin, %d delta inserts next to a sibling, %d duplicates; replica 0 ends with %d nodes, %d deleted", len(ops), len(model.deltas), model.full, model.orphans, model.siblings, model.duplicates, len(model.states[0]), deleted)
	if model.orphans == 0 || model.siblings == 0 || model.duplicates == 0 {
		t.Fatalf("the trace did not exercise refused, sibling and duplicate deltas")
	}
	if gossip && model.siblings < 30 {
		t.Fatalf("the gossip trace placed only %d deltas next to a sibling", model.siblings)
	}
	if tight && model.full == 0 {
		t.Fatalf("tight trace exercised no Full")
	}
	if !tight && model.full != 0 {
		t.Fatalf("roomy trace has %d Full results; convergence would be vacuous", model.full)
	}
	groups := crdtCheckConvergence(t, name, lines, ops, model.seen)
	if !tight && groups != 1 {
		t.Fatalf("after full anti-entropy the replicas form %d groups, want 1", groups)
	}
	if !tight && deleted == 0 {
		t.Fatalf("no tombstone in the final state")
	}
}
