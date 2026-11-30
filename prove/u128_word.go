package prove

import (
	"fmt"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
)

// 128-bit word-level normalization: modular polynomial arithmetic over
// Z / 2^w Z (for w in [1, 128]) combined with canonical AC bitwise algebra,
// widening/truncation/constant-shift simplifications, carry-free bit-width
// bounds, and guarded unsigned division facts. Discharges 128-bit algebraic
// and bitwise identities in 0 BDD nodes without ever proving a false or
// trapping theorem (never decides when any trap obligation remains).

const u128WordMaxMonomials = 2048

// u128Poly represents sum_m coeff[m] * m (mod 2^width), where "" is the
// constant monomial and zero coefficients are omitted.
type u128Poly struct {
	width     int
	terms     map[string]u128Val
	cachedKey string
}

func u128ConstPoly(w int, v u128Val) *u128Poly {
	p := &u128Poly{width: w, terms: map[string]u128Val{}}
	v = v.mask(w)
	if !v.isZero() {
		p.terms[""] = v
	}
	return p
}

func (p *u128Poly) isConstant() bool {
	if len(p.terms) == 0 {
		return true
	}
	if len(p.terms) == 1 {
		_, hasConst := p.terms[""]
		return hasConst
	}
	return false
}

func (p *u128Poly) constant() u128Val { return p.terms[""] }

func (p *u128Poly) isConstVal(v u128Val) bool {
	return p.isConstant() && p.constant().eq(v.mask(p.width))
}

func (p *u128Poly) atomName() (string, bool) {
	if len(p.terms) != 1 {
		return "", false
	}
	for mono, c := range p.terms {
		if c.isOne() && mono != "" && !strings.ContainsRune(mono, '*') {
			return mono, true
		}
	}
	return "", false
}

func (p *u128Poly) key() string {
	if p.cachedKey != "" {
		return p.cachedKey
	}
	monos := make([]string, 0, len(p.terms))
	for m := range p.terms {
		monos = append(monos, m)
	}
	sort.Strings(monos)
	var b strings.Builder
	fmt.Fprintf(&b, "w%d", p.width)
	for _, m := range monos {
		c := p.terms[m]
		fmt.Fprintf(&b, "+%x:%x*[%s]", c.Hi, c.Lo, m)
	}
	p.cachedKey = b.String()
	return p.cachedKey
}

func (p *u128Poly) equal(q *u128Poly) bool {
	if p.width != q.width || len(p.terms) != len(q.terms) {
		return false
	}
	for m, c := range p.terms {
		if qc, ok := q.terms[m]; !ok || !qc.eq(c) {
			return false
		}
	}
	return true
}

func (p *u128Poly) add(q *u128Poly) *u128Poly { return p.combine(q, false) }
func (p *u128Poly) sub(q *u128Poly) *u128Poly { return p.combine(q, true) }

func (p *u128Poly) neg() *u128Poly {
	out := &u128Poly{width: p.width, terms: make(map[string]u128Val, len(p.terms))}
	for m, c := range p.terms {
		if v := c.neg(p.width); !v.isZero() {
			out.terms[m] = v
		}
	}
	return out
}

func (p *u128Poly) scale(k u128Val) *u128Poly {
	k = k.mask(p.width)
	out := &u128Poly{width: p.width, terms: make(map[string]u128Val, len(p.terms))}
	if k.isZero() {
		return out
	}
	for m, c := range p.terms {
		if v := c.mul(k, p.width); !v.isZero() {
			out.terms[m] = v
		}
	}
	return out
}

func (p *u128Poly) combine(q *u128Poly, subtract bool) *u128Poly {
	out := &u128Poly{width: p.width, terms: make(map[string]u128Val, len(p.terms)+len(q.terms))}
	for m, c := range p.terms {
		out.terms[m] = c
	}
	for m, c := range q.terms {
		cur := out.terms[m]
		var next u128Val
		if subtract {
			next = cur.sub(c, p.width)
		} else {
			next = cur.add(c, p.width)
		}
		if next.isZero() {
			delete(out.terms, m)
		} else {
			out.terms[m] = next
		}
	}
	return out
}

func u128MulMonomials(a, b string) string {
	switch {
	case a == "":
		return b
	case b == "":
		return a
	}
	atoms := append(strings.Split(a, "*"), strings.Split(b, "*")...)
	sort.Strings(atoms)
	return strings.Join(atoms, "*")
}

func (p *u128Poly) mul(q *u128Poly) (*u128Poly, bool) {
	if len(p.terms)*len(q.terms) > u128WordMaxMonomials {
		return nil, false
	}
	out := &u128Poly{width: p.width, terms: map[string]u128Val{}}
	for ma, ca := range p.terms {
		for mb, cb := range q.terms {
			prod := ca.mul(cb, p.width)
			if prod.isZero() {
				continue
			}
			m := u128MulMonomials(ma, mb)
			sum := out.terms[m].add(prod, p.width)
			if sum.isZero() {
				delete(out.terms, m)
			} else {
				out.terms[m] = sum
			}
		}
	}
	return out, true
}

// --- Sound upper bound on significant unsigned bits -----------------------

// u128KnownBitBound returns B in [0, t.width] such that 0 <= t < 2^B always
// holds for every assignment of parameters.
func u128KnownBitBound(t *u128Term, memo map[*u128Term]int) int {
	if b, ok := memo[t]; ok {
		return b
	}
	b := t.width
	switch t.kind {
	case uTermConst:
		b = t.val.mask(t.width).bitLen()
	case uTermParam:
		b = t.width
	case uTermUnary:
		switch t.op {
		case "zext":
			b = min(t.width, u128KnownBitBound(t.left, memo))
		case "trunc":
			b = min(t.width, u128KnownBitBound(t.left, memo))
		case "sext":
			lb := u128KnownBitBound(t.left, memo)
			if lb < t.left.width {
				// Sign bit is guaranteed 0!
				b = lb
			}
		}
	case uTermBinary:
		switch t.op {
		case "and":
			b = min(u128KnownBitBound(t.left, memo), u128KnownBitBound(t.right, memo))
		case "or", "xor":
			b = max(u128KnownBitBound(t.left, memo), u128KnownBitBound(t.right, memo))
		case "add":
			lb := u128KnownBitBound(t.left, memo)
			rb := u128KnownBitBound(t.right, memo)
			if max(lb, rb) < t.width {
				b = max(lb, rb) + 1
			}
		case "mul":
			lb := u128KnownBitBound(t.left, memo)
			rb := u128KnownBitBound(t.right, memo)
			if lb == 0 || rb == 0 {
				b = 0
			} else if lb+rb <= t.width {
				b = lb + rb
			}
		case "shl":
			if t.right.kind == uTermConst && t.right.val.Hi == 0 && t.right.val.Lo < uint64(t.width) {
				lb := u128KnownBitBound(t.left, memo)
				if lb == 0 {
					b = 0
				} else {
					b = min(t.width, lb+int(t.right.val.Lo))
				}
			}
		case "lshr":
			lb := u128KnownBitBound(t.left, memo)
			if t.right.kind == uTermConst && t.right.val.Hi == 0 {
				k := int(t.right.val.Lo)
				if k >= lb {
					b = 0
				} else {
					b = lb - k
				}
			} else {
				b = lb
			}
		case "udiv":
			b = u128KnownBitBound(t.left, memo)
		case "urem":
			b = min(u128KnownBitBound(t.left, memo), u128KnownBitBound(t.right, memo))
		}
	case uTermCmp:
		b = 1
	case uTermIte:
		b = max(u128KnownBitBound(t.left, memo), u128KnownBitBound(t.right, memo))
	}
	memo[t] = b
	return b
}

// --- Word-level normalizer ------------------------------------------------

type u128BitOp struct {
	op       string // "and", "or", "xor"
	width    int
	constVal u128Val
	operands []*u128Poly
}

type u128MemoKey struct {
	t *u128Term
	w int
}

type u128WordNormalizer struct {
	memo      map[u128MemoKey]*u128Poly
	bitBounds map[*u128Term]int
	intern    map[string]int
	bitOps    map[string]u128BitOp
}

func newU128WordNormalizer() *u128WordNormalizer {
	return &u128WordNormalizer{
		memo:      map[u128MemoKey]*u128Poly{},
		bitBounds: map[*u128Term]int{},
		intern:    map[string]int{},
		bitOps:    map[string]u128BitOp{},
	}
}

func (n *u128WordNormalizer) atom(key string, w int) *u128Poly {
	id, ok := n.intern[key]
	if !ok {
		id = len(n.intern) + 1
		n.intern[key] = id
	}
	return &u128Poly{width: w, terms: map[string]u128Val{fmt.Sprintf("a%d", id): {Lo: 1}}}
}

func (n *u128WordNormalizer) singleBitOp(f *u128Poly, op string, w int) (u128BitOp, bool) {
	if f.width != w {
		return u128BitOp{}, false
	}
	name, ok := f.atomName()
	if !ok {
		return u128BitOp{}, false
	}
	bo, ok := n.bitOps[name]
	if !ok || bo.op != op || bo.width != w {
		return u128BitOp{}, false
	}
	return bo, true
}

func (n *u128WordNormalizer) areComplements(f, g *u128Poly, w int) bool {
	if f.width != w || g.width != w {
		return false
	}
	// In Z / 2^w Z, ^x == mask(w) - x, so f and g are bitwise complements
	// whenever f + g == mask(w) identically!
	if f.add(g).isConstVal(u128Mask(w)) {
		return true
	}
	m := u128Mask(w)
	bf, okF := n.singleBitOp(f, "xor", w)
	bg, okG := n.singleBitOp(g, "xor", w)
	if okF && okG && bf.constVal.xor(bg.constVal, w).eq(m) && len(bf.operands) == len(bg.operands) {
		for i := range bf.operands {
			if !bf.operands[i].equal(bg.operands[i]) {
				return false
			}
		}
		return true
	}
	return false
}

// simplifyLshr rewrites sound constant logical right shifts so identities like
// `((u128(a) << 64) | u128(b)) >> 64 == u128(a)` reduce directly at word level.
func (n *u128WordNormalizer) simplifyLshr(t *u128Term, k int) *u128Term {
	w := t.width
	if k == 0 {
		return t
	}
	if k >= w || u128KnownBitBound(t, n.bitBounds) <= k {
		return uConstU64(0, w)
	}
	switch t.kind {
	case uTermConst:
		return uConst(t.val.lshr(uint(k), w), w)
	case uTermBinary:
		switch t.op {
		case "lshr":
			if t.right.kind == uTermConst && t.right.val.Hi == 0 {
				total := int(t.right.val.Lo) + k
				if total >= w {
					return uConstU64(0, w)
				}
				return n.simplifyLshr(t.left, total)
			}
		case "shl":
			if t.right.kind == uTermConst && t.right.val.Hi == 0 && int(t.right.val.Lo) == k {
				if u128KnownBitBound(t.left, n.bitBounds) <= w-k {
					return t.left
				}
			}
		case "or", "xor", "and":
			// Bitwise |, ^, & distribute over constant logical right shift.
			l := n.simplifyLshr(t.left, k)
			r := n.simplifyLshr(t.right, k)
			return uBin(t.op, l, r)
		case "add":
			// ((hi << k) + lo) >> k == hi when lo < 2^k and hi < 2^(w-k).
			if u128KnownBitBound(t.right, n.bitBounds) <= k {
				if t.left.kind == uTermBinary && t.left.op == "shl" &&
					t.left.right.kind == uTermConst && t.left.right.val.Hi == 0 &&
					int(t.left.right.val.Lo) == k && u128KnownBitBound(t.left.left, n.bitBounds) <= w-k {
					return t.left.left
				}
			}
			if u128KnownBitBound(t.left, n.bitBounds) <= k {
				if t.right.kind == uTermBinary && t.right.op == "shl" &&
					t.right.right.kind == uTermConst && t.right.right.val.Hi == 0 &&
					int(t.right.right.val.Lo) == k && u128KnownBitBound(t.right.left, n.bitBounds) <= w-k {
					return t.right.left
				}
			}
		}
	}
	return uBin("lshr", t, uConstU64(uint64(k), w))
}

func (n *u128WordNormalizer) form(t *u128Term, w int) *u128Poly {
	key := u128MemoKey{t: t, w: w}
	if cached, ok := n.memo[key]; ok {
		return cached
	}
	res := n.computeForm(t, w)
	n.memo[key] = res
	return res
}

func (n *u128WordNormalizer) computeForm(t *u128Term, w int) *u128Poly {
	switch t.kind {
	case uTermConst:
		return u128ConstPoly(w, t.val)

	case uTermParam:
		if w == t.width {
			return n.atom("param:"+t.name, w)
		}
		return n.atom(fmt.Sprintf("trunc:%d:param:%s", w, t.name), w)

	case uTermUnary:
		switch t.op {
		case "trunc":
			return n.form(t.left, w)
		case "zext":
			if w <= t.left.width {
				return n.form(t.left, w)
			}
			src := t.left
			for src.kind == uTermUnary && src.op == "zext" {
				src = src.left
			}
			if src.kind == uTermConst {
				return u128ConstPoly(w, src.val.zext(src.width, w))
			}
			// If src is a truncation whose inner term is already known to fit
			// inside src.width, unwrap it!
			sf := n.form(src, src.width)
			if sf.isConstant() {
				return u128ConstPoly(w, sf.constant().zext(src.width, w))
			}
			return n.atom(fmt.Sprintf("zext:%d:%s", src.width, sf.key()), w)
		case "sext":
			if w <= t.left.width {
				return n.form(t.left, w)
			}
			sf := n.form(t.left, t.left.width)
			if sf.isConstant() {
				return u128ConstPoly(w, sf.constant().sext(t.left.width, w))
			}
			return n.atom(fmt.Sprintf("sext:%d:%s", t.left.width, sf.key()), w)
		case "neg":
			return n.form(t.left, w).neg()
		case "not":
			// Bitwise complement modulo 2^w: ^x == (2^w - 1) - x.
			return u128ConstPoly(w, u128Mask(w)).sub(n.form(t.left, w))
		}

	case uTermBinary:
		switch t.op {
		case "add":
			return n.form(t.left, w).add(n.form(t.right, w))
		case "sub":
			return n.form(t.left, w).sub(n.form(t.right, w))
		case "mul":
			lf := n.form(t.left, w)
			rf := n.form(t.right, w)
			if prod, ok := lf.mul(rf); ok {
				return prod
			}
			lk, rk := lf.key(), rf.key()
			if lk > rk {
				lk, rk = rk, lk
			}
			return n.atom(fmt.Sprintf("mul:%d:%s:%s", w, lk, rk), w)
		case "and", "or", "xor":
			return n.bitForm(t.op, n.form(t.left, w), n.form(t.right, w), w)
		case "shl":
			rf := n.form(t.right, t.width)
			if rf.isConstant() {
				k := rf.constant()
				if k.Hi != 0 || k.Lo >= uint64(w) {
					return u128ConstPoly(w, u128Val{})
				}
				return n.form(t.left, w).scale(u128Val{Lo: 1}.shl(uint(k.Lo), w))
			}
			if w == t.width {
				return n.atom(fmt.Sprintf("shl:%d:%s:%s", w, n.form(t.left, w).key(), rf.key()), w)
			}
			return n.atom(fmt.Sprintf("trunc:%d:%s", w, n.form(t, t.width).key()), w)
		case "lshr":
			rf := n.form(t.right, t.width)
			if rf.isConstant() && rf.constant().Hi == 0 && rf.constant().Lo < uint64(t.width) {
				simplified := n.simplifyLshr(t.left, int(rf.constant().Lo))
				if simplified != t && !(simplified.kind == uTermBinary && simplified.op == "lshr" && simplified.left == t.left && simplified.right.kind == uTermConst && simplified.right.val.eq(rf.constant())) {
					return n.form(simplified, w)
				}
			}
			if w == t.width {
				return n.atom(fmt.Sprintf("lshr:%d:%s:%s", w, n.form(t.left, w).key(), rf.key()), w)
			}
			return n.atom(fmt.Sprintf("trunc:%d:%s", w, n.form(t, t.width).key()), w)
		case "ashr":
			rf := n.form(t.right, t.width)
			if rf.isConstant() && rf.constant().isZero() {
				return n.form(t.left, w)
			}
			if w == t.width {
				return n.atom(fmt.Sprintf("ashr:%d:%s:%s", w, n.form(t.left, w).key(), rf.key()), w)
			}
			return n.atom(fmt.Sprintf("trunc:%d:%s", w, n.form(t, t.width).key()), w)
		case "urem":
			// a % b == a - (a / b) * b modulo 2^w whenever b != 0 (and b == 0
			// is tracked as a trap obligation).
			q := n.form(uBin("udiv", t.left, t.right), w)
			b := n.form(t.right, w)
			if prod, ok := q.mul(b); ok {
				return n.form(t.left, w).sub(prod)
			}
			if w == t.width {
				return n.atom(fmt.Sprintf("urem:%d:%s:%s", w, n.form(t.left, w).key(), b.key()), w)
			}
			return n.atom(fmt.Sprintf("trunc:%d:%s", w, n.form(t, t.width).key()), w)
		case "udiv":
			rf := n.form(t.right, t.width)
			if rf.isConstant() {
				if k, isPow2 := rf.constant().pow2Log(t.width); isPow2 {
					return n.form(uBin("lshr", t.left, uConstU64(uint64(k), t.width)), w)
				}
			}
			if w == t.width {
				return n.atom(fmt.Sprintf("udiv:%d:%s:%s", w, n.form(t.left, w).key(), rf.key()), w)
			}
			return n.atom(fmt.Sprintf("trunc:%d:%s", w, n.form(t, t.width).key()), w)
		case "sdiv", "srem":
			if w == t.width {
				return n.atom(fmt.Sprintf("%s:%d:%s:%s", t.op, w, n.form(t.left, w).key(), n.form(t.right, w).key()), w)
			}
			return n.atom(fmt.Sprintf("trunc:%d:%s", w, n.form(t, t.width).key()), w)
		}

	case uTermCmp:
		lk := n.form(t.left, t.left.width).key()
		rk := n.form(t.right, t.right.width).key()
		op := t.op
		if (op == "eq" || op == "ne") && lk > rk {
			lk, rk = rk, lk
		}
		return n.atom(fmt.Sprintf("cmp:%s:%d:%s:%s", op, t.left.width, lk, rk), w)

	case uTermIte:
		ck := n.form(t.cond, 1).key()
		tk := n.form(t.left, w).key()
		ek := n.form(t.right, w).key()
		if tk == ek {
			return n.form(t.left, w)
		}
		return n.atom(fmt.Sprintf("ite:%d:%s:%s:%s", w, ck, tk, ek), w)
	}
	return n.atom(fmt.Sprintf("term:%p:%d", t, w), w)
}

func (n *u128WordNormalizer) bitForm(op string, lf, rf *u128Poly, w int) *u128Poly {
	m := u128Mask(w)
	var constVal u128Val
	switch op {
	case "and":
		constVal = m
	case "or", "xor":
		constVal = u128Val{}
	}
	var raw []*u128Poly
	collect := func(f *u128Poly) {
		if f.isConstant() {
			c := f.constant()
			switch op {
			case "and":
				constVal = constVal.and(c, w)
			case "or":
				constVal = constVal.or(c, w)
			case "xor":
				constVal = constVal.xor(c, w)
			}
			return
		}
		if bo, ok := n.singleBitOp(f, op, w); ok {
			switch op {
			case "and":
				constVal = constVal.and(bo.constVal, w)
			case "or":
				constVal = constVal.or(bo.constVal, w)
			case "xor":
				constVal = constVal.xor(bo.constVal, w)
			}
			raw = append(raw, bo.operands...)
			return
		}
		raw = append(raw, f)
	}
	collect(lf)
	collect(rf)

	// Short-circuit absorbing constants.
	if op == "and" && constVal.isZero() {
		return u128ConstPoly(w, u128Val{})
	}
	if op == "or" && constVal.eq(m) {
		return u128ConstPoly(w, m)
	}

	sort.Slice(raw, func(i, j int) bool { return raw[i].key() < raw[j].key() })

	var operands []*u128Poly
	switch op {
	case "xor":
		// Cancel duplicate pairs: x ^ x == 0.
		for i := 0; i < len(raw); {
			if i+1 < len(raw) && raw[i].equal(raw[i+1]) {
				i += 2
				continue
			}
			operands = append(operands, raw[i])
			i++
		}
		// Cancel complement pairs: x ^ ^x == mask(w).
		used := make([]bool, len(operands))
		var kept []*u128Poly
		for i := 0; i < len(operands); i++ {
			if used[i] {
				continue
			}
			paired := false
			for j := i + 1; j < len(operands); j++ {
				if !used[j] && n.areComplements(operands[i], operands[j], w) {
					used[i], used[j] = true, true
					constVal = constVal.xor(m, w)
					paired = true
					break
				}
			}
			if !paired {
				kept = append(kept, operands[i])
			}
		}
		operands = kept
		if len(operands) == 0 {
			return u128ConstPoly(w, constVal)
		}
		if len(operands) == 1 {
			if constVal.isZero() {
				return operands[0]
			}
			if constVal.eq(m) {
				// x ^ mask(w) == mask(w) - x (unified with unary ^x).
				return u128ConstPoly(w, m).sub(operands[0])
			}
		}

	case "and", "or":
		// Deduplicate idempotent operands: x & x == x, x | x == x.
		for _, f := range raw {
			if len(operands) > 0 && operands[len(operands)-1].equal(f) {
				continue
			}
			operands = append(operands, f)
		}
		// Complement cancellation: x & ^x == 0, x | ^x == mask(w).
		for i := 0; i < len(operands); i++ {
			for j := i + 1; j < len(operands); j++ {
				if n.areComplements(operands[i], operands[j], w) {
					if op == "and" {
						return u128ConstPoly(w, u128Val{})
					}
					return u128ConstPoly(w, m)
				}
			}
		}
		if len(operands) == 0 {
			return u128ConstPoly(w, constVal)
		}
		if len(operands) == 1 {
			if op == "and" && constVal.eq(m) {
				return operands[0]
			}
			if op == "or" && constVal.isZero() {
				return operands[0]
			}
		}
	}

	var b strings.Builder
	fmt.Fprintf(&b, "%s:%d:%x:%x", op, w, constVal.Hi, constVal.Lo)
	for _, f := range operands {
		b.WriteByte(':')
		b.WriteString(f.key())
	}
	atom := n.atom(b.String(), w)
	if name, ok := atom.atomName(); ok {
		n.bitOps[name] = u128BitOp{op: op, width: w, constVal: constVal, operands: operands}
	}
	return atom
}

// --- Path facts for word-level proof & trap simplification ----------------

type u128WordFacts struct {
	nonzero  map[string]bool      // key of form known != 0 at its width
	eqs      map[string]bool      // sorted "k1=k2" known equal
	nes      map[string]bool      // sorted "k1=k2" known not equal
	trueKey  map[string]bool      // 1-bit comparison keys known true
	falseKey map[string]bool      // 1-bit comparison keys known false
	paramEqs map[string]*u128Term // acyclic parameter equality substitutions
}

func newU128WordFacts() *u128WordFacts {
	return &u128WordFacts{
		nonzero:  map[string]bool{},
		eqs:      map[string]bool{},
		nes:      map[string]bool{},
		trueKey:  map[string]bool{},
		falseKey: map[string]bool{},
		paramEqs: map[string]*u128Term{},
	}
}

func (f *u128WordFacts) clone() *u128WordFacts {
	out := newU128WordFacts()
	for k, v := range f.nonzero {
		out.nonzero[k] = v
	}
	for k, v := range f.eqs {
		out.eqs[k] = v
	}
	for k, v := range f.nes {
		out.nes[k] = v
	}
	for k, v := range f.trueKey {
		out.trueKey[k] = v
	}
	for k, v := range f.falseKey {
		out.falseKey[k] = v
	}
	for k, v := range f.paramEqs {
		out.paramEqs[k] = v
	}
	return out
}

func u128TermMentionsParam(t *u128Term, name string, seen map[*u128Term]bool) bool {
	if t == nil || seen[t] {
		return false
	}
	seen[t] = true
	if t.kind == uTermParam {
		return t.name == name
	}
	return u128TermMentionsParam(t.cond, name, seen) ||
		u128TermMentionsParam(t.left, name, seen) ||
		u128TermMentionsParam(t.right, name, seen)
}

func u128SubstParams(t *u128Term, subst map[string]*u128Term, memo map[*u128Term]*u128Term) *u128Term {
	if t == nil || len(subst) == 0 {
		return t
	}
	if cached, ok := memo[t]; ok {
		return cached
	}
	var out *u128Term
	switch t.kind {
	case uTermConst:
		out = t
	case uTermParam:
		if repl, ok := subst[t.name]; ok && repl.width == t.width {
			out = repl
		} else {
			out = t
		}
	case uTermUnary:
		l := u128SubstParams(t.left, subst, memo)
		if l == t.left {
			out = t
		} else {
			switch t.op {
			case "not":
				out = uNot(l)
			case "neg":
				out = uNeg(l)
			case "zext":
				out = uZext(l, t.width)
			case "sext":
				out = uSext(l, t.width)
			case "trunc":
				out = uTrunc(l, t.width)
			default:
				out = t
			}
		}
	case uTermBinary:
		l := u128SubstParams(t.left, subst, memo)
		r := u128SubstParams(t.right, subst, memo)
		if l == t.left && r == t.right {
			out = t
		} else {
			out = uBin(t.op, l, r)
		}
	case uTermCmp:
		l := u128SubstParams(t.left, subst, memo)
		r := u128SubstParams(t.right, subst, memo)
		if l == t.left && r == t.right {
			out = t
		} else {
			out = uCmp(t.op, l, r)
		}
	case uTermIte:
		c := u128SubstParams(t.cond, subst, memo)
		l := u128SubstParams(t.left, subst, memo)
		r := u128SubstParams(t.right, subst, memo)
		if c == t.cond && l == t.left && r == t.right {
			out = t
		} else {
			out = uIte(c, l, r)
		}
	default:
		out = t
	}
	memo[t] = out
	return out
}

func pairKey(a, b string) string {
	if a > b {
		a, b = b, a
	}
	return a + "=" + b
}

func (n *u128WordNormalizer) recordTruth(facts *u128WordFacts, t *u128Term, truth bool) {
	if t == nil {
		return
	}
	if t.kind == uTermUnary && t.op == "not" {
		n.recordTruth(facts, t.left, !truth)
		return
	}
	if t.kind == uTermBinary && t.width == 1 {
		if t.op == "and" && truth {
			n.recordTruth(facts, t.left, true)
			n.recordTruth(facts, t.right, true)
			return
		}
		if t.op == "or" && !truth {
			n.recordTruth(facts, t.left, false)
			n.recordTruth(facts, t.right, false)
			return
		}
	}
	if t.kind == uTermCmp {
		lf := n.form(t.left, t.left.width)
		rf := n.form(t.right, t.right.width)
		op := t.op
		if !truth {
			op = invertCmpOp(op)
		}
		k := canonicalCmpKey(op, t.left.width, lf.key(), rf.key())
		facts.trueKey[k] = true
		facts.falseKey[canonicalCmpKey(invertCmpOp(op), t.left.width, lf.key(), rf.key())] = true
		switch op {
		case "eq":
			facts.eqs[pairKey(lf.key(), rf.key())] = true
			if t.left.kind == uTermParam && facts.paramEqs[t.left.name] == nil && !u128TermMentionsParam(t.right, t.left.name, map[*u128Term]bool{}) {
				facts.paramEqs[t.left.name] = t.right
			} else if t.right.kind == uTermParam && facts.paramEqs[t.right.name] == nil && !u128TermMentionsParam(t.left, t.right.name, map[*u128Term]bool{}) {
				facts.paramEqs[t.right.name] = t.left
			}
			if lf.isConstant() && !lf.constant().isZero() {
				facts.nonzero[rf.key()] = true
			}
			if rf.isConstant() && !rf.constant().isZero() {
				facts.nonzero[lf.key()] = true
			}
		case "ne":
			facts.nes[pairKey(lf.key(), rf.key())] = true
			if lf.isConstant() && lf.constant().isZero() {
				facts.nonzero[rf.key()] = true
			}
			if rf.isConstant() && rf.constant().isZero() {
				facts.nonzero[lf.key()] = true
			}
		case "ugt":
			// lf >_u rf implies lf != 0.
			facts.nonzero[lf.key()] = true
		case "ult":
			// lf <_u rf implies rf != 0.
			facts.nonzero[rf.key()] = true
		}
	}
}

func invertCmpOp(op string) string {
	switch op {
	case "eq":
		return "ne"
	case "ne":
		return "eq"
	case "ult":
		return "uge"
	case "uge":
		return "ult"
	case "ule":
		return "ugt"
	case "ugt":
		return "ule"
	case "slt":
		return "sge"
	case "sge":
		return "slt"
	case "sle":
		return "sgt"
	case "sgt":
		return "sle"
	}
	return op
}

func canonicalCmpKey(op string, w int, lk, rk string) string {
	switch op {
	case "eq", "ne":
		if lk > rk {
			lk, rk = rk, lk
		}
	case "ugt":
		op, lk, rk = "ult", rk, lk
	case "uge":
		op, lk, rk = "ule", rk, lk
	case "sgt":
		op, lk, rk = "slt", rk, lk
	case "sge":
		op, lk, rk = "sle", rk, lk
	}
	return fmt.Sprintf("%s:%d:%s:%s", op, w, lk, rk)
}

func (n *u128WordNormalizer) isNonzero(f *u128Poly, facts *u128WordFacts) bool {
	if f.isConstant() {
		return !f.constant().isZero()
	}
	return facts != nil && facts.nonzero[f.key()]
}

// isFalseTerm reports whether a 1-bit term is proved identically false under facts.
func (n *u128WordNormalizer) isFalseTerm(t *u128Term, facts *u128WordFacts) bool {
	if t == nil {
		return false
	}
	switch t.kind {
	case uTermConst:
		return t.val.Lo&1 == 0
	case uTermUnary:
		if t.op == "not" {
			return n.holdsTerm(t.left, facts)
		}
	case uTermBinary:
		if t.width == 1 {
			switch t.op {
			case "and":
				if n.isFalseTerm(t.left, facts) {
					return true
				}
				f2 := facts.clone()
				n.recordTruth(f2, t.left, true)
				return n.isFalseTerm(t.right, f2)
			case "or":
				if !n.isFalseTerm(t.left, facts) {
					return false
				}
				f2 := facts.clone()
				n.recordTruth(f2, t.left, false)
				return n.isFalseTerm(t.right, f2)
			}
		}
	case uTermIte:
		if t.width == 1 {
			fTrue := facts.clone()
			n.recordTruth(fTrue, t.cond, true)
			fFalse := facts.clone()
			n.recordTruth(fFalse, t.cond, false)
			return n.isFalseTerm(t.left, fTrue) && n.isFalseTerm(t.right, fFalse)
		}
	case uTermCmp:
		return n.holdsCmp(invertCmpOp(t.op), t.left, t.right, facts)
	}
	return false
}

// holdsTerm reports whether a 1-bit term is proved identically true under facts.
func (n *u128WordNormalizer) holdsTerm(t *u128Term, facts *u128WordFacts) bool {
	if t == nil {
		return false
	}
	switch t.kind {
	case uTermConst:
		return t.val.Lo&1 != 0
	case uTermUnary:
		if t.op == "not" {
			return n.isFalseTerm(t.left, facts)
		}
	case uTermBinary:
		if t.width == 1 {
			switch t.op {
			case "and":
				if !n.holdsTerm(t.left, facts) {
					return false
				}
				f2 := facts.clone()
				n.recordTruth(f2, t.left, true)
				return n.holdsTerm(t.right, f2)
			case "or":
				if n.holdsTerm(t.left, facts) {
					return true
				}
				f2 := facts.clone()
				n.recordTruth(f2, t.left, false)
				return n.holdsTerm(t.right, f2)
			}
		}
	case uTermIte:
		if t.width == 1 {
			fTrue := facts.clone()
			n.recordTruth(fTrue, t.cond, true)
			fFalse := facts.clone()
			n.recordTruth(fFalse, t.cond, false)
			return n.holdsTerm(t.left, fTrue) && n.holdsTerm(t.right, fFalse)
		}
	case uTermCmp:
		return n.holdsCmp(t.op, t.left, t.right, facts)
	}
	return false
}

func (n *u128WordNormalizer) holdsCmp(op string, left, right *u128Term, facts *u128WordFacts) bool {
	if facts != nil && len(facts.paramEqs) > 0 {
		memo := map[*u128Term]*u128Term{}
		left = u128SubstParams(left, facts.paramEqs, memo)
		right = u128SubstParams(right, facts.paramEqs, memo)
	}
	w := left.width
	lf := n.form(left, w)
	rf := n.form(right, w)

	if facts != nil && facts.trueKey[canonicalCmpKey(op, w, lf.key(), rf.key())] {
		return true
	}
	if lf.isConstant() && rf.isConstant() {
		lv, rv := lf.constant(), rf.constant()
		switch op {
		case "eq":
			return lv.eq(rv)
		case "ne":
			return !lv.eq(rv)
		case "ult":
			return lv.lt(rv)
		case "ule":
			return lv.ule(rv)
		case "ugt":
			return rv.lt(lv)
		case "uge":
			return rv.ule(lv)
		case "slt":
			return lv.slt(rv, w)
		case "sle":
			return !rv.slt(lv, w)
		case "sgt":
			return rv.slt(lv, w)
		case "sge":
			return !lv.slt(rv, w)
		}
	}

	switch op {
	case "eq":
		return lf.equal(rf) || (facts != nil && facts.eqs[pairKey(lf.key(), rf.key())])
	case "ne":
		diff := lf.sub(rf)
		if diff.isConstant() && !diff.constant().isZero() {
			return true
		}
		if facts != nil && facts.nes[pairKey(lf.key(), rf.key())] {
			return true
		}
		if lf.isConstant() && lf.constant().isZero() && n.isNonzero(rf, facts) {
			return true
		}
		if rf.isConstant() && rf.constant().isZero() && n.isNonzero(lf, facts) {
			return true
		}
		return false
	case "ule", "uge", "sle", "sge":
		if lf.equal(rf) || (facts != nil && facts.eqs[pairKey(lf.key(), rf.key())]) {
			return true
		}
	}

	// Unsigned order bounds.
	if op == "ult" || op == "ule" || op == "ugt" || op == "uge" {
		return n.holdsUnsignedBound(op, w, left, right, lf, rf, facts)
	}
	return false
}

func (n *u128WordNormalizer) holdsUnsignedBound(op string, w int, left, right *u128Term, lf, rf *u128Poly, facts *u128WordFacts) bool {
	strict := false
	switch op {
	case "ule":
		strict = false
	case "uge":
		strict = false
		left, right = right, left
		lf, rf = rf, lf
	case "ult":
		strict = true
	case "ugt":
		strict = true
		left, right = right, left
		lf, rf = rf, lf
	default:
		return false
	}

	// Now checking lf <=_u rf (if !strict) or lf <_u rf (if strict).
	if !strict {
		// 0 <=_u anything, anything <=_u mask(w).
		if lf.isConstant() && lf.constant().isZero() {
			return true
		}
		if rf.isConstant() && rf.constant().eq(u128Mask(w)) {
			return true
		}
		// Upper bit-width bound against a constant: if left < 2^B and 2^B - 1 <= right.
		if rf.isConstant() {
			lb := u128KnownBitBound(left, n.bitBounds)
			if lb < w && u128Mask(lb).ule(rf.constant()) {
				return true
			}
		}
		// Logical right shift bound: (a >> s) <=_u a.
		if left.kind == uTermBinary && left.op == "lshr" && left.width == w {
			if n.form(left.left, w).equal(rf) {
				return true
			}
		}
		// Bitwise bounds: (a & b) <=_u a and a <=_u (a | b).
		if bo, ok := n.singleBitOp(lf, "and", w); ok {
			for _, u := range bo.operands {
				if u.equal(rf) {
					return true
				}
			}
			if rf.isConstant() && bo.constVal.ule(rf.constant()) {
				return true
			}
		}
		if bo, ok := n.singleBitOp(rf, "or", w); ok {
			for _, u := range bo.operands {
				if u.equal(lf) {
					return true
				}
			}
			if lf.isConstant() && lf.constant().ule(bo.constVal) {
				return true
			}
		}
		// Carry-free unsigned addition: if right = a + b with max(bitBound(a), bitBound(b)) < w,
		// then a + b cannot overflow w bits, so a <=_u a + b and b <=_u a + b!
		if right.kind == uTermBinary && right.op == "add" && right.width == w {
			al := u128KnownBitBound(right.left, n.bitBounds)
			ar := u128KnownBitBound(right.right, n.bitBounds)
			if max(al, ar) < w {
				if n.form(right.left, w).equal(lf) || n.form(right.right, w).equal(lf) {
					return true
				}
			}
		}
	} else {
		// Strict upper bit-width bound against a constant: if left < 2^B <= right.
		if rf.isConstant() {
			lb := u128KnownBitBound(left, n.bitBounds)
			if lb < w && u128Mask(lb).lt(rf.constant()) {
				return true
			}
		}
	}

	// Guarded unsigned division / remainder bounds under b != 0.
	seen := map[*u128Term]bool{}
	found := false
	var walk func(*u128Term)
	walk = func(node *u128Term) {
		if node == nil || found || seen[node] {
			return
		}
		seen[node] = true
		if node.kind == uTermBinary && (node.op == "udiv" || node.op == "urem") && node.width == w {
			bForm := n.form(node.right, w)
			if n.isNonzero(bForm, facts) {
				aForm := n.form(node.left, w)
				qTerm := node
				if node.op == "urem" {
					qTerm = uBin("udiv", node.left, node.right)
				}
				qForm := n.form(qTerm, w)
				prodForm, okProd := qForm.mul(bForm)
				var remForm *u128Poly
				if okProd {
					remForm = aForm.sub(prodForm)
				}
				if strict {
					if okProd && lf.equal(remForm) && rf.equal(bForm) {
						found = true
						return
					}
				} else {
					if lf.equal(qForm) && rf.equal(aForm) {
						found = true
						return
					}
					if okProd && lf.equal(prodForm) && rf.equal(aForm) {
						found = true
						return
					}
					if okProd && lf.equal(remForm) && (rf.equal(bForm) || rf.equal(aForm)) {
						found = true
						return
					}
				}
			}
		}
		walk(node.left)
		walk(node.right)
		walk(node.cond)
	}
	walk(left)
	walk(right)
	return found
}

// simplifyU128Traps drops traps proved identically false at word level.
func (n *u128WordNormalizer) simplifyTraps(traps []*u128Term) []*u128Term {
	var remaining []*u128Term
	facts := newU128WordFacts()
	for _, tr := range traps {
		if n.isFalseTerm(tr, facts) {
			continue
		}
		remaining = append(remaining, tr)
	}
	return remaining
}

// wordLevelU128Decision decides a u128 theorem in 0 BDD nodes when every trap
// obligation simplifies to false and the claim reduces to true by sound 128-bit
// word-level algebra. Never refutes; returns false to fall through to BDDs.
func wordLevelU128Decision(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, guards map[string]asm.Guard, decls asm.Declarations) (asm.Decision, bool) {
	if !theoremMentionsU128(sig, functions, guards, decls) {
		return asm.Decision{}, false
	}
	lowered, _, ok := lowerU128Theorem(sig, functions, guards, decls)
	if !ok {
		return asm.Decision{}, false
	}
	return wordLevelU128Lowered(lowered)
}

func wordLevelU128Lowered(lowered *u128Lowered) (asm.Decision, bool) {
	norm := newU128WordNormalizer()
	remainingTraps := norm.simplifyTraps(lowered.traps)
	if len(remainingTraps) != 0 {
		return asm.Decision{}, false
	}
	if !norm.holdsTerm(lowered.claim, newU128WordFacts()) {
		return asm.Decision{}, false
	}
	return asm.Decision{
		Kind:    asm.DecisionProven,
		Message: "by word-level normalization (both sides reduce to one polynomial modulo 2^w)",
		Nodes:   0,
	}, true
}
