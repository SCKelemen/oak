package prove

import (
	"fmt"
	"math"
	"math/bits"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
)

// Complement-edge ROBDD engine and 128-bit bit-blaster for u128 theorems.
// Every decision is deterministic (fixed variable order sequence: interleaved,
// then blocks), fail-closed on node budget overflow, and every BDD
// counterexample is verified by exact 128-bit concrete evaluation before
// reporting Refuted.

const (
	uBDDFalse       = 0
	uBDDTrue        = 1
	uBDDTerminalVar = math.MaxInt32
	u128NodeBudget  = 500_000

	uBDDInitialCap    = 1 << 14
	uBDDOpCacheMax    = 1 << 21
	uBDDOpCacheProbes = 8

	uOpAnd = 0
	uOpOr  = 1
	uOpXor = 2
)

type uBDDNode struct {
	variable int32
	low      int32
	high     int32
}

type uBDDUniqueSlot struct {
	node1 int32
	hash  uint32
}

type uBDDOpEntry struct {
	op, a, b, result1 int32
}

type uBDD struct {
	nodes    []uBDDNode
	unique   []uBDDUniqueSlot
	uCount   int
	opCache  []uBDDOpEntry
	opCount  int
	budget   int
	exceeded bool
}

func newUBDD(budget int) *uBDD {
	return &uBDD{
		nodes:  []uBDDNode{{variable: uBDDTerminalVar}},
		budget: budget,
	}
}

func uBDDHash(a, b, c uint32) uint32 {
	h := a*0x9E3779B1 ^ b*0x85EBCA77 ^ c*0xC2B2AE3D
	h ^= h >> 15
	h *= 0x2C1B3C6D
	h ^= h >> 12
	return h
}

func (b *uBDD) findNode(variable, low, high int32) (int32, uint32, bool) {
	hash := uBDDHash(uint32(variable), uint32(low), uint32(high))
	if len(b.unique) == 0 {
		return 0, hash, false
	}
	mask := uint32(len(b.unique) - 1)
	for i := hash & mask; ; i = (i + 1) & mask {
		slot := b.unique[i]
		if slot.node1 == 0 {
			return 0, hash, false
		}
		if slot.hash == hash {
			n := &b.nodes[slot.node1-1]
			if n.variable == variable && n.low == low && n.high == high {
				return slot.node1 - 1, hash, true
			}
		}
	}
}

func (b *uBDD) insertNode(node int32, hash uint32) {
	if 2*(b.uCount+1) > len(b.unique) {
		old := b.unique
		capNew := uBDDInitialCap
		if len(old) > 0 {
			capNew = 2 * len(old)
		}
		b.unique = make([]uBDDUniqueSlot, capNew)
		mask := uint32(capNew - 1)
		for _, s := range old {
			if s.node1 == 0 {
				continue
			}
			i := s.hash & mask
			for b.unique[i].node1 != 0 {
				i = (i + 1) & mask
			}
			b.unique[i] = s
		}
	}
	mask := uint32(len(b.unique) - 1)
	i := hash & mask
	for b.unique[i].node1 != 0 {
		i = (i + 1) & mask
	}
	b.unique[i] = uBDDUniqueSlot{node1: node + 1, hash: hash}
	b.uCount++
}

func (b *uBDD) opLookup(op, x, y int32) (int32, bool) {
	if len(b.opCache) == 0 {
		return 0, false
	}
	mask := uint32(len(b.opCache) - 1)
	i := uBDDHash(uint32(op), uint32(x), uint32(y)) & mask
	for range uBDDOpCacheProbes {
		e := &b.opCache[i]
		if e.result1 == 0 {
			return 0, false
		}
		if e.op == op && e.a == x && e.b == y {
			return e.result1 - 1, true
		}
		i = (i + 1) & mask
	}
	return 0, false
}

func (b *uBDD) opInsert(op, x, y, res int32) {
	if 2*(b.opCount+1) > len(b.opCache) && len(b.opCache) < uBDDOpCacheMax {
		old := b.opCache
		capNew := uBDDInitialCap
		if len(old) > 0 {
			capNew = 2 * len(old)
		}
		b.opCache = make([]uBDDOpEntry, capNew)
		b.opCount = 0
		for _, e := range old {
			if e.result1 != 0 {
				b.opPlace(e)
			}
		}
	}
	b.opPlace(uBDDOpEntry{op: op, a: x, b: y, result1: res + 1})
}

func (b *uBDD) opPlace(e uBDDOpEntry) {
	mask := uint32(len(b.opCache) - 1)
	home := uBDDHash(uint32(e.op), uint32(e.a), uint32(e.b)) & mask
	i := home
	for range uBDDOpCacheProbes {
		if b.opCache[i].result1 == 0 {
			b.opCache[i] = e
			b.opCount++
			return
		}
		i = (i + 1) & mask
	}
	b.opCache[home] = e
}

func (b *uBDD) variableOf(e int) int { return int(b.nodes[e>>1].variable) }
func (b *uBDD) low(e int) int        { return int(b.nodes[e>>1].low) ^ (e & 1) }
func (b *uBDD) high(e int) int       { return int(b.nodes[e>>1].high) ^ (e & 1) }
func (b *uBDD) not(e int) int        { return e ^ 1 }

func (b *uBDD) mk(variable, low, high int) int {
	if low == high {
		return low
	}
	flip := high & 1
	low, high = low^flip, high^flip
	if found, hash, ok := b.findNode(int32(variable), int32(low), int32(high)); ok {
		return int(found)<<1 ^ flip
	} else {
		if len(b.nodes) >= b.budget {
			b.exceeded = true
			return uBDDFalse
		}
		b.nodes = append(b.nodes, uBDDNode{variable: int32(variable), low: int32(low), high: int32(high)})
		n := len(b.nodes) - 1
		b.insertNode(int32(n), hash)
		return n<<1 ^ flip
	}
}

func (b *uBDD) variable(v int) int { return b.mk(v, uBDDFalse, uBDDTrue) }

func (b *uBDD) apply(op, x, y int) int {
	if b.exceeded {
		return uBDDFalse
	}
	switch op {
	case uOpAnd:
		if x == uBDDFalse || y == uBDDFalse {
			return uBDDFalse
		}
		if x == uBDDTrue {
			return y
		}
		if y == uBDDTrue {
			return x
		}
		if x == y {
			return x
		}
		if x == y^1 {
			return uBDDFalse
		}
	case uOpOr:
		if x == uBDDTrue || y == uBDDTrue {
			return uBDDTrue
		}
		if x == uBDDFalse {
			return y
		}
		if y == uBDDFalse {
			return x
		}
		if x == y {
			return x
		}
		if x == y^1 {
			return uBDDTrue
		}
	case uOpXor:
		if x == uBDDFalse {
			return y
		}
		if y == uBDDFalse {
			return x
		}
		if x == uBDDTrue {
			return y ^ 1
		}
		if y == uBDDTrue {
			return x ^ 1
		}
		if x == y {
			return uBDDFalse
		}
		if x == y^1 {
			return uBDDTrue
		}
	}
	if x > y {
		x, y = y, x
	}
	if r, ok := b.opLookup(int32(op), int32(x), int32(y)); ok {
		return int(r)
	}
	vx, vy := b.variableOf(x), b.variableOf(y)
	v := min(vx, vy)
	xl, xh := x, x
	if vx == v {
		xl, xh = b.low(x), b.high(x)
	}
	yl, yh := y, y
	if vy == v {
		yl, yh = b.low(y), b.high(y)
	}
	r := b.mk(v, b.apply(op, xl, yl), b.apply(op, xh, yh))
	if !b.exceeded {
		b.opInsert(int32(op), int32(x), int32(y), int32(r))
	}
	return r
}

func (b *uBDD) ite(c, t, e int) int {
	if b.exceeded {
		return uBDDFalse
	}
	if c == uBDDTrue {
		return t
	}
	if c == uBDDFalse || t == e {
		return e
	}
	if t == uBDDTrue && e == uBDDFalse {
		return c
	}
	if t == uBDDFalse && e == uBDDTrue {
		return c ^ 1
	}
	if t == uBDDTrue {
		return b.apply(uOpOr, c, e)
	}
	if e == uBDDFalse {
		return b.apply(uOpAnd, c, t)
	}
	if c&1 != 0 {
		c, t, e = c^1, e, t
	}
	flip := e & 1
	t, e = t^flip, e^flip
	if r, ok := b.opLookup(int32(c+4), int32(t), int32(e)); ok {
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
	r := b.mk(v, lo, hi)
	if !b.exceeded {
		b.opInsert(int32(c+4), int32(t), int32(e), int32(r))
	}
	return r ^ flip
}

// anySat deterministically finds a satisfying variable assignment for edge
// (preferring 0 bits at every branch). Returns false iff edge == uBDDFalse.
func (b *uBDD) anySat(edge int) (map[int]bool, bool) {
	if edge == uBDDFalse {
		return nil, false
	}
	assign := map[int]bool{}
	cur := edge
	for cur != uBDDTrue {
		v := b.variableOf(cur)
		lo := b.low(cur)
		if lo != uBDDFalse {
			assign[v] = false
			cur = lo
		} else {
			assign[v] = true
			cur = b.high(cur)
		}
	}
	return assign, true
}

// --- 128-bit bit-blaster --------------------------------------------------

type u128VarOwner struct {
	name string
	bit  int
}

type u128Blaster struct {
	b             *uBDD
	paramBits     map[string][]int
	varOwners     []u128VarOwner
	nextVar       int
	memo          map[*u128Term][]int
	uninterpCache map[string][]int
	uninterpreted bool
	axioms        int
}

func newU128Blaster(lowered *u128Lowered, order string, budget int) *u128Blaster {
	b := newUBDD(budget)
	bl := &u128Blaster{
		b:             b,
		paramBits:     make(map[string][]int, len(lowered.names)),
		memo:          map[*u128Term][]int{},
		uninterpCache: map[string][]int{},
		axioms:        uBDDTrue,
	}
	for _, name := range lowered.names {
		bl.paramBits[name] = make([]int, lowered.params[name].width)
	}
	allocVar := func(name string, bit int) {
		v := bl.nextVar
		bl.nextVar++
		bl.varOwners = append(bl.varOwners, u128VarOwner{name: name, bit: bit})
		bl.paramBits[name][bit] = b.variable(v)
	}
	if order == "blocks" {
		for _, name := range lowered.names {
			w := lowered.params[name].width
			for bit := range w {
				allocVar(name, bit)
			}
		}
	} else {
		// Interleaved LSB-first ordering keeps 128-bit adders & comparators linear in width.
		maxW := 0
		for _, name := range lowered.names {
			if w := lowered.params[name].width; w > maxW {
				maxW = w
			}
		}
		for bit := range maxW {
			for _, name := range lowered.names {
				if bit < lowered.params[name].width {
					allocVar(name, bit)
				}
			}
		}
	}
	return bl
}

func (bl *u128Blaster) zeroVec(w int) []int {
	out := make([]int, w)
	for i := range out {
		out[i] = uBDDFalse
	}
	return out
}

func (bl *u128Blaster) constVec(v u128Val, w int) []int {
	out := make([]int, w)
	for i := range w {
		if v.bit(i) != 0 {
			out[i] = uBDDTrue
		} else {
			out[i] = uBDDFalse
		}
	}
	return out
}

func (bl *u128Blaster) blast(t *u128Term) []int {
	if bl.b.exceeded {
		return bl.zeroVec(t.width)
	}
	if vec, ok := bl.memo[t]; ok {
		return vec
	}
	vec := bl.computeBlast(t)
	if !bl.b.exceeded {
		bl.memo[t] = vec
	}
	return vec
}

func (bl *u128Blaster) computeBlast(t *u128Term) []int {
	b := bl.b
	w := t.width
	switch t.kind {
	case uTermConst:
		return bl.constVec(t.val, w)

	case uTermParam:
		return bl.paramBits[t.name]

	case uTermUnary:
		a := bl.blast(t.left)
		if b.exceeded {
			return bl.zeroVec(w)
		}
		switch t.op {
		case "not":
			out := make([]int, w)
			for i := range w {
				out[i] = b.not(a[i])
			}
			return out
		case "neg":
			return bl.blastSub(bl.zeroVec(w), a)
		case "zext":
			out := make([]int, w)
			copy(out, a)
			for i := len(a); i < w; i++ {
				out[i] = uBDDFalse
			}
			return out
		case "sext":
			out := make([]int, w)
			copy(out, a)
			sign := a[len(a)-1]
			for i := len(a); i < w; i++ {
				out[i] = sign
			}
			return out
		case "trunc":
			out := make([]int, w)
			copy(out, a[:w])
			return out
		}

	case uTermBinary:
		if t.op == "udiv" || t.op == "urem" || t.op == "sdiv" || t.op == "srem" {
			return bl.blastUninterpretedDiv(t)
		}
		l := bl.blast(t.left)
		r := bl.blast(t.right)
		if b.exceeded {
			return bl.zeroVec(w)
		}
		switch t.op {
		case "and":
			out := make([]int, w)
			for i := range w {
				out[i] = b.apply(uOpAnd, l[i], r[i])
			}
			return out
		case "or":
			out := make([]int, w)
			for i := range w {
				out[i] = b.apply(uOpOr, l[i], r[i])
			}
			return out
		case "xor":
			out := make([]int, w)
			for i := range w {
				out[i] = b.apply(uOpXor, l[i], r[i])
			}
			return out
		case "add":
			return bl.blastAdd(l, r)
		case "sub":
			return bl.blastSub(l, r)
		case "mul":
			return bl.blastMul(l, r, t.left, t.right)
		case "shl":
			if t.right.kind == uTermConst && t.right.val.Hi == 0 {
				return bl.shiftLeftConst(l, int(t.right.val.Lo))
			}
			return bl.blastShl(l, r)
		case "lshr":
			if t.right.kind == uTermConst && t.right.val.Hi == 0 {
				return bl.shiftRightConst(l, int(t.right.val.Lo), uBDDFalse)
			}
			return bl.blastShr(l, r, uBDDFalse)
		case "ashr":
			if t.right.kind == uTermConst && t.right.val.Hi == 0 {
				return bl.shiftRightConst(l, int(t.right.val.Lo), l[w-1])
			}
			return bl.blastShr(l, r, l[w-1])
		}

	case uTermCmp:
		l := bl.blast(t.left)
		r := bl.blast(t.right)
		if b.exceeded {
			return []int{uBDDFalse}
		}
		switch t.op {
		case "eq":
			return []int{bl.blastEq(l, r)}
		case "ne":
			return []int{b.not(bl.blastEq(l, r))}
		case "ult":
			return []int{bl.blastUlt(l, r)}
		case "ule":
			return []int{b.not(bl.blastUlt(r, l))}
		case "ugt":
			return []int{bl.blastUlt(r, l)}
		case "uge":
			return []int{b.not(bl.blastUlt(l, r))}
		case "slt":
			return []int{bl.blastSlt(l, r)}
		case "sle":
			return []int{b.not(bl.blastSlt(r, l))}
		case "sgt":
			return []int{bl.blastSlt(r, l)}
		case "sge":
			return []int{b.not(bl.blastSlt(l, r))}
		}

	case uTermIte:
		c := bl.blast(t.cond)[0]
		if c == uBDDTrue {
			return bl.blast(t.left)
		}
		if c == uBDDFalse {
			return bl.blast(t.right)
		}
		l := bl.blast(t.left)
		r := bl.blast(t.right)
		if b.exceeded {
			return bl.zeroVec(w)
		}
		out := make([]int, w)
		for i := range w {
			out[i] = b.ite(c, l[i], r[i])
		}
		return out
	}
	return bl.zeroVec(w)
}

func (bl *u128Blaster) blastAdd(a, bVec []int) []int {
	b := bl.b
	w := len(a)
	out := make([]int, w)
	carry := uBDDFalse
	for i := range w {
		if b.exceeded {
			return bl.zeroVec(w)
		}
		axb := b.apply(uOpXor, a[i], bVec[i])
		out[i] = b.apply(uOpXor, axb, carry)
		if i+1 < w {
			ab := b.apply(uOpAnd, a[i], bVec[i])
			cAxb := b.apply(uOpAnd, carry, axb)
			carry = b.apply(uOpOr, ab, cAxb)
		}
	}
	return out
}

func (bl *u128Blaster) blastSub(a, bVec []int) []int {
	b := bl.b
	w := len(a)
	out := make([]int, w)
	carry := uBDDTrue // a + ^b + 1
	for i := range w {
		if b.exceeded {
			return bl.zeroVec(w)
		}
		nb := b.not(bVec[i])
		axb := b.apply(uOpXor, a[i], nb)
		out[i] = b.apply(uOpXor, axb, carry)
		if i+1 < w {
			ab := b.apply(uOpAnd, a[i], nb)
			cAxb := b.apply(uOpAnd, carry, axb)
			carry = b.apply(uOpOr, ab, cAxb)
		}
	}
	return out
}

func (bl *u128Blaster) blastMul(a, bVec []int, lt, rt *u128Term) []int {
	b := bl.b
	w := len(a)
	// Put a constant on the right so we only add active bits.
	if lt.kind == uTermConst && rt.kind != uTermConst {
		a, bVec = bVec, a
	}
	acc := bl.zeroVec(w)
	for j := range w {
		if b.exceeded {
			return bl.zeroVec(w)
		}
		if bVec[j] == uBDDFalse {
			continue
		}
		shifted := make([]int, w)
		for i := range j {
			shifted[i] = uBDDFalse
		}
		for i := j; i < w; i++ {
			if bVec[j] == uBDDTrue {
				shifted[i] = a[i-j]
			} else {
				shifted[i] = b.apply(uOpAnd, a[i-j], bVec[j])
			}
		}
		acc = bl.blastAdd(acc, shifted)
	}
	return acc
}

func (bl *u128Blaster) shiftLeftConst(a []int, k int) []int {
	w := len(a)
	out := make([]int, w)
	for i := range w {
		if i < k || i-k >= w {
			out[i] = uBDDFalse
		} else {
			out[i] = a[i-k]
		}
	}
	return out
}

func (bl *u128Blaster) shiftRightConst(a []int, k int, fill int) []int {
	w := len(a)
	out := make([]int, w)
	for i := range w {
		if i+k < w {
			out[i] = a[i+k]
		} else {
			out[i] = fill
		}
	}
	return out
}

func (bl *u128Blaster) blastShl(a, s []int) []int {
	b := bl.b
	w := len(a)
	stages := bits.Len(uint(w - 1))
	cur := a
	for stage := range stages {
		if b.exceeded {
			return bl.zeroVec(w)
		}
		step := 1 << uint(stage)
		sb := s[stage]
		if sb == uBDDFalse {
			continue
		}
		shifted := bl.shiftLeftConst(cur, step)
		if sb == uBDDTrue {
			cur = shifted
			continue
		}
		next := make([]int, w)
		for i := range w {
			next[i] = b.ite(sb, shifted[i], cur[i])
		}
		cur = next
	}
	return cur
}

func (bl *u128Blaster) blastShr(a, s []int, fill int) []int {
	b := bl.b
	w := len(a)
	stages := bits.Len(uint(w - 1))
	cur := a
	for stage := range stages {
		if b.exceeded {
			return bl.zeroVec(w)
		}
		step := 1 << uint(stage)
		sb := s[stage]
		if sb == uBDDFalse {
			continue
		}
		shifted := bl.shiftRightConst(cur, step, fill)
		if sb == uBDDTrue {
			cur = shifted
			continue
		}
		next := make([]int, w)
		for i := range w {
			next[i] = b.ite(sb, shifted[i], cur[i])
		}
		cur = next
	}
	return cur
}

func (bl *u128Blaster) blastEq(a, bVec []int) int {
	b := bl.b
	res := uBDDTrue
	for i := range a {
		if b.exceeded {
			return uBDDFalse
		}
		bitEq := b.not(b.apply(uOpXor, a[i], bVec[i]))
		res = b.apply(uOpAnd, res, bitEq)
		if res == uBDDFalse {
			return uBDDFalse
		}
	}
	return res
}

func (bl *u128Blaster) blastUlt(a, bVec []int) int {
	b := bl.b
	res := uBDDFalse
	for i := range a {
		if b.exceeded {
			return uBDDFalse
		}
		diff := b.apply(uOpXor, a[i], bVec[i])
		res = b.ite(diff, bVec[i], res)
	}
	return res
}

func (bl *u128Blaster) blastSlt(a, bVec []int) int {
	w := len(a)
	la := make([]int, w)
	rb := make([]int, w)
	copy(la, a)
	copy(rb, bVec)
	la[w-1] = bl.b.not(la[w-1])
	rb[w-1] = bl.b.not(rb[w-1])
	return bl.blastUlt(la, rb)
}

func (bl *u128Blaster) blastUninterpretedDiv(t *u128Term) []int {
	b := bl.b
	w := t.width
	bl.uninterpreted = true
	a := bl.blast(t.left)
	d := bl.blast(t.right)
	key := fmt.Sprintf("%s:%d:%v:%v", t.op, w, a, d)
	if vec, ok := bl.uninterpCache[key]; ok {
		return vec
	}
	vec := make([]int, w)
	for i := range w {
		v := bl.nextVar
		bl.nextVar++
		vec[i] = b.variable(v)
	}
	bl.uninterpCache[key] = vec
	// Conjoin universally sound bounds for unsigned division/remainder so
	// range theorems decide without bit-blasting a 128-bit divider.
	if t.op == "udiv" {
		dZero := bl.blastEq(d, bl.zeroVec(w))
		qLeA := b.not(bl.blastUlt(a, vec))
		ax := b.apply(uOpOr, dZero, qLeA)
		bl.axioms = b.apply(uOpAnd, bl.axioms, ax)
	} else if t.op == "urem" {
		dZero := bl.blastEq(d, bl.zeroVec(w))
		rLtD := bl.blastUlt(vec, d)
		rLeA := b.not(bl.blastUlt(a, vec))
		ax := b.apply(uOpOr, dZero, b.apply(uOpAnd, rLtD, rLeA))
		bl.axioms = b.apply(uOpAnd, bl.axioms, ax)
	}
	return vec
}

func (bl *u128Blaster) modelToEnv(assign map[int]bool, lowered *u128Lowered) map[string]u128Val {
	env := make(map[string]u128Val, len(lowered.names))
	for v, set := range assign {
		if !set || v >= len(bl.varOwners) {
			continue
		}
		owner := bl.varOwners[v]
		cur := env[owner.name]
		if owner.bit < 64 {
			cur.Lo |= uint64(1) << uint(owner.bit)
		} else {
			cur.Hi |= uint64(1) << uint(owner.bit-64)
		}
		env[owner.name] = cur
	}
	return env
}

// --- Top-level u128 theorem decider ---------------------------------------

func decideU128WithOrder(lowered, orig *u128Lowered, order string, budget int) (asm.Decision, bool) {
	bl := newU128Blaster(lowered, order, budget)
	b := bl.b

	assumeEdge := uBDDTrue
	if lowered.assume != nil {
		assumeEdge = bl.blast(lowered.assume)[0]
	}

	// Blast traps and claim before reading bl.axioms so all uninterpreted
	// division axioms discovered anywhere in the DAG are included.
	trapEdges := make([]int, len(lowered.traps))
	for i, tr := range lowered.traps {
		trapEdges[i] = bl.blast(tr)[0]
		if b.exceeded {
			return asm.Decision{}, false
		}
	}
	claimEdge := bl.blast(lowered.claim)[0]
	if b.exceeded {
		return asm.Decision{}, false
	}
	assumeEdge = b.apply(uOpAnd, assumeEdge, bl.axioms)
	if b.exceeded {
		return asm.Decision{}, false
	}

	verifyAndRefute := func(edge int) (asm.Decision, bool) {
		assign, sat := b.anySat(edge)
		if !sat {
			return asm.Decision{}, false
		}
		env := bl.modelToEnv(assign, lowered)
		refuted, trapped := orig.checkConcrete(env)
		if !refuted {
			// Path falsified only an uninterpreted division abstraction.
			return asm.Decision{}, false
		}
		if trapped {
			return asm.Decision{Kind: asm.DecisionRefuted, Message: asm.TrapRefutation(orig.describeEnv(env)), Witness: orig.witness(env)}, true
		}
		return asm.Decision{Kind: asm.DecisionRefuted, Message: "counterexample " + orig.describeEnv(env), Witness: orig.witness(env)}, true
	}

	// First verify no trap obligation can fire.
	for _, trEdge := range trapEdges {
		fires := b.apply(uOpAnd, assumeEdge, trEdge)
		if b.exceeded {
			return asm.Decision{}, false
		}
		if fires != uBDDFalse {
			return verifyAndRefute(fires)
		}
	}

	// Check whether !claim is satisfiable under assume.
	bad := b.apply(uOpAnd, assumeEdge, b.not(claimEdge))
	if b.exceeded {
		return asm.Decision{}, false
	}
	if bad != uBDDFalse {
		return verifyAndRefute(bad)
	}

	nodes := len(b.nodes)
	label := ""
	if order == "blocks" {
		label = ", parameters in blocks"
	}
	return asm.Decision{
		Kind:    asm.DecisionProven,
		Message: fmt.Sprintf("at the bit level (%d BDD nodes%s)", nodes, label),
		Order:   order,
		Nodes:   nodes,
	}, true
}

// decideU128Theorem decides or refutes a theorem mentioning u128 using:
//  1. Deterministic concrete witness refutation (catches wrapping & traps immediately)
//  2. 128-bit word-level polynomial & bitwise normalization (0 BDD nodes)
//  3. 128-bit complement-edge ROBDD bit-blasting (interleaved, then blocks)
//
// Returns (decision, true) when settled (Proven or Refuted), or (zero, false)
// to preserve the caller's existing Open diagnostic.
func decideU128Theorem(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, guards map[string]asm.Guard, decls asm.Declarations) (asm.Decision, bool) {
	if !theoremMentionsU128(sig, functions, guards, decls) {
		return asm.Decision{}, false
	}
	lowered, _, ok := lowerU128Theorem(sig, functions, guards, decls)
	if !ok {
		return asm.Decision{}, false
	}

	// 1. Concrete witness pass first (exact 128-bit evaluation).
	if d, refuted := lowered.witnessRefutation(); refuted {
		return d, true
	}

	// 2. Word-level normalization (0 BDD nodes when all traps discharge and claim holds).
	norm := newU128WordNormalizer()
	remainingTraps := norm.simplifyTraps(lowered.traps)
	claimHoldsWord := norm.holdsTerm(lowered.claim, newU128WordFacts())
	if len(remainingTraps) == 0 && claimHoldsWord {
		return asm.Decision{
			Kind:    asm.DecisionProven,
			Message: "by word-level normalization (both sides reduce to one polynomial modulo 2^w)",
			Nodes:   0,
		}, true
	}

	// Build simplified version for BDDs (dropping word-discharged traps/claim).
	target := lowered
	if len(remainingTraps) != len(lowered.traps) || claimHoldsWord {
		claim := lowered.claim
		if claimHoldsWord {
			claim = uBoolConst(true)
		}
		target = &u128Lowered{
			claim:  claim,
			traps:  remainingTraps,
			assume: lowered.assume,
			names:  lowered.names,
			params: lowered.params,
		}
	}

	// 3. Deterministic ROBDD orders: interleaved first, then blocks.
	for _, order := range []string{"interleaved", "blocks"} {
		if d, decided := decideU128WithOrder(target, lowered, order, u128NodeBudget); decided {
			return d, true
		}
	}
	return asm.Decision{}, false
}

// witnessU128Theorem runs only the deterministic concrete witness pass on a u128 theorem.
func witnessU128Theorem(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, guards map[string]asm.Guard, decls asm.Declarations) (asm.Decision, bool) {
	if !theoremMentionsU128(sig, functions, guards, decls) {
		return asm.Decision{}, false
	}
	lowered, _, ok := lowerU128Theorem(sig, functions, guards, decls)
	if !ok {
		return asm.Decision{}, false
	}
	return lowered.witnessRefutation()
}

// u128TotalPredicate reports whether a domain-membership predicate over u128
// lowers cleanly with no trap obligations.
func u128TotalPredicate(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, guards map[string]asm.Guard, decls asm.Declarations) bool {
	if !theoremMentionsU128(sig, functions, guards, decls) {
		return false
	}
	lowered, _, ok := lowerU128Theorem(sig, functions, guards, decls)
	if !ok {
		return false
	}
	norm := newU128WordNormalizer()
	return len(norm.simplifyTraps(lowered.traps)) == 0
}
