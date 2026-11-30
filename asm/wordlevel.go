package asm

import (
	"fmt"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
)

// The word-level layer of the theorem decider (docs/spec/125-verification.md
// section 3): before any diagram, equality hypotheses are propagated into
// the guarded claim and trap obligations, and a claim's comparisons are
// normalized at their operands' width. An equality whose two sides reduce
// to the same normal form, or an inequality established directly by modular
// arithmetic or guarded unsigned division facts, holds for every input in
// zero BDD nodes. The bit level blasts a 64-bit product before it can
// compare anything, so `x * y == x * y` and `y == 0 || (x / y) * y + x % y == x`
// exceeded every node budget and came back open; the forms decide them,
// sums of many operands, unrolled counted loops, bitwise AC identities, and
// constant-pinned arithmetic in time linear in the term DAG.
//
// A form is a term's value modulo 2^w as a polynomial over atoms:
// Σ coefficient·monomial, a monomial a product of atoms (the empty one is
// the constant), coefficients reduced modulo 2^w. An atom is a parameter,
// a memory read, a canonical flattened bitwise expression (^, &, |), or a
// subterm the form does not open (a shift right, a division, a comparison,
// a conditional, a narrower operation's wrapped result), identified by an
// interned key built from its operation, width, and its operands' forms,
// the operands of a commutative operation sorted. Equal keys are the same
// function of the inputs; equal formal polynomials over the integers modulo
// 2^w are equal functions; so equal forms are equal values. Every rewrite
// is a sound identity modulo 2^w (ring identities, Boolean algebra on fixed
// bit-widths, and total unsigned division bounds under a nonzero divisor).
// The converse fails (x·x - x is even, though its polynomial is not zero),
// which costs only completeness.

// wordMaxMonomials bounds a product's expansion: past it the product is
// an atom over its operands' forms, so a deep chain of products cannot
// blow up the forms.
const wordMaxMonomials = 2048

// wordForm is Σ terms[monomial]·monomial modulo 2^width; the monomial ""
// is the constant, and zero coefficients are dropped.
type wordForm struct {
	width     int
	terms     map[string]uint64
	cachedKey string
}

type wordBitOp struct {
	op       string // "xor", "and", "or"
	width    int
	constVal uint64
	operands []*wordForm
}

type wordNormalizer struct {
	proofWork hypothesisWork
	memo      map[wordMemoKey]*wordForm
	intern    map[string]int
	bitOps    map[string]wordBitOp
}

type wordMemoKey struct {
	t *term
	w int
}

func newWordNormalizer() *wordNormalizer {
	return &wordNormalizer{
		proofWork: hypothesisWork{remaining: hypothesisVisitLimit},
		memo:      map[wordMemoKey]*wordForm{},
		intern:    map[string]int{},
		bitOps:    map[string]wordBitOp{},
	}
}

func constantForm(w int, v uint64) *wordForm {
	f := &wordForm{width: w, terms: map[string]uint64{}}
	if v &= mask(w); v != 0 {
		f.terms[""] = v
	}
	return f
}

// atom interns a key and returns the one-atom form.
func (n *wordNormalizer) atom(key string, w int) *wordForm {
	id, ok := n.intern[key]
	if !ok {
		id = len(n.intern) + 1
		n.intern[key] = id
	}
	return &wordForm{width: w, terms: map[string]uint64{fmt.Sprintf("a%d", id): 1}}
}

// atomName returns the single atom identifier ("aK") when f is 1·aK.
func (f *wordForm) atomName() (string, bool) {
	if len(f.terms) != 1 {
		return "", false
	}
	for mono, c := range f.terms {
		if c == 1 && mono != "" && !strings.ContainsRune(mono, '*') {
			return mono, true
		}
	}
	return "", false
}

// key spells a form canonically: its monomials in order with their
// coefficients, and the width.
func (f *wordForm) key() string {
	if f.cachedKey != "" {
		return f.cachedKey
	}
	monomials := make([]string, 0, len(f.terms))
	for mono := range f.terms {
		monomials = append(monomials, mono)
	}
	sort.Strings(monomials)
	var b strings.Builder
	fmt.Fprintf(&b, "w%d", f.width)
	for _, mono := range monomials {
		fmt.Fprintf(&b, "+%d*[%s]", f.terms[mono], mono)
	}
	f.cachedKey = b.String()
	return f.cachedKey
}

func (f *wordForm) constant() uint64 { return f.terms[""] }
func (f *wordForm) isConstant() bool {
	_, hasConstant := f.terms[""]
	return len(f.terms) == 0 || (len(f.terms) == 1 && hasConstant)
}

func (f *wordForm) equal(g *wordForm) bool {
	if f.width != g.width || len(f.terms) != len(g.terms) {
		return false
	}
	for mono, c := range f.terms {
		if g.terms[mono] != c {
			return false
		}
	}
	return true
}

func (f *wordForm) scale(k uint64) *wordForm {
	m := mask(f.width)
	out := &wordForm{width: f.width, terms: map[string]uint64{}}
	for mono, c := range f.terms {
		if v := (c * k) & m; v != 0 {
			out.terms[mono] = v
		}
	}
	return out
}

func (f *wordForm) combine(g *wordForm, subtract bool) *wordForm {
	m := mask(f.width)
	out := &wordForm{width: f.width, terms: map[string]uint64{}}
	for mono, c := range f.terms {
		out.terms[mono] = c
	}
	for mono, c := range g.terms {
		if subtract {
			out.terms[mono] = (out.terms[mono] - c) & m
		} else {
			out.terms[mono] = (out.terms[mono] + c) & m
		}
		if out.terms[mono] == 0 {
			delete(out.terms, mono)
		}
	}
	return out
}

// multiplyMonomials is the product of two monomials: their atoms merged
// in order.
func multiplyMonomials(a, b string) string {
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

// multiply distributes a product, reporting false when the expansion would
// pass wordMaxMonomials.
func (f *wordForm) multiply(g *wordForm) (*wordForm, bool) {
	if len(f.terms)*len(g.terms) > wordMaxMonomials {
		return nil, false
	}
	m := mask(f.width)
	out := &wordForm{width: f.width, terms: map[string]uint64{}}
	for a, ca := range f.terms {
		for b, cb := range g.terms {
			mono := multiplyMonomials(a, b)
			out.terms[mono] = (out.terms[mono] + ca*cb) & m
			if out.terms[mono] == 0 {
				delete(out.terms, mono)
			}
		}
	}
	return out, true
}

func (n *wordNormalizer) singleBitOp(f *wordForm, op string, w int) (wordBitOp, bool) {
	if f.width != w {
		return wordBitOp{}, false
	}
	name, ok := f.atomName()
	if !ok {
		return wordBitOp{}, false
	}
	bo, ok := n.bitOps[name]
	if !ok || bo.op != op || bo.width != w {
		return wordBitOp{}, false
	}
	return bo, true
}

// formsAreBitComplements reports whether f and g are bitwise complements
// modulo 2^w (f ^ g == mask(w)): either one is ^other, or both are xor
// atoms over the exact same non-constant operands with complementary
// constant masks.
func (n *wordNormalizer) formsAreBitComplements(f, g *wordForm, w int) bool {
	m := mask(w)
	if bo, ok := n.singleBitOp(f, "xor", w); ok && bo.constVal == m && len(bo.operands) == 1 && bo.operands[0].equal(g) {
		return true
	}
	if bo, ok := n.singleBitOp(g, "xor", w); ok && bo.constVal == m && len(bo.operands) == 1 && bo.operands[0].equal(f) {
		return true
	}
	bf, okF := n.singleBitOp(f, "xor", w)
	bg, okG := n.singleBitOp(g, "xor", w)
	if !okF || !okG || (bf.constVal^bg.constVal)&m != m || len(bf.operands) != len(bg.operands) {
		return false
	}
	for i := range bf.operands {
		if !bf.operands[i].equal(bg.operands[i]) {
			return false
		}
	}
	return true
}

// flattenBitTerms collects the operands of a nested associative bitwise
// chain (`op` at width >= w), peeling identity low-bit masks/extensions.
func flattenBitTerms(root *term, op string, w int) []*term {
	var leaves []*term
	seen := make(map[*term]bool)
	stack := []*term{root}
	for len(stack) > 0 {
		t := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if t == nil {
			continue
		}
		if t.width >= w {
			t = stripLowMask(t, w)
		}
		if t != nil && t.kind == termBinary && t.op == op && t.width >= w && t.left != nil && t.right != nil {
			if seen[t] {
				// A repeated AND or OR adds nothing. A repeated XOR
				// operand still counts: consume its memoized form as a
				// whole instead of expanding every path through it.
				if op == "xor" {
					leaves = append(leaves, t)
				}
				continue
			}
			seen[t] = true
			stack = append(stack, t.right, t.left)
			continue
		}
		leaves = append(leaves, t)
	}
	return leaves
}

func (n *wordNormalizer) normalizeXor(t *term, w int) *wordForm {
	m := mask(w)
	constAcc := uint64(0)
	parity := map[string]*wordForm{}
	addForm := func(f *wordForm) {
		if f.isConstant() {
			constAcc = (constAcc ^ f.constant()) & m
			return
		}
		k := f.key()
		if _, exists := parity[k]; exists {
			delete(parity, k)
		} else {
			parity[k] = f
		}
	}
	for _, leaf := range flattenBitTerms(t, "xor", w) {
		f := n.form(leaf, w)
		if bo, ok := n.singleBitOp(f, "xor", w); ok {
			constAcc = (constAcc ^ bo.constVal) & m
			for _, opnd := range bo.operands {
				addForm(opnd)
			}
			continue
		}
		addForm(f)
	}
	if len(parity) == 0 {
		return constantForm(w, constAcc)
	}
	if len(parity) == 1 && constAcc == 0 {
		for _, only := range parity {
			return only
		}
	}
	keys := make([]string, 0, len(parity))
	for k := range parity {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	operands := make([]*wordForm, len(keys))
	for i, k := range keys {
		operands[i] = parity[k]
	}
	var key string
	if constAcc == 0 {
		key = fmt.Sprintf("xor:%d(%s)", w, strings.Join(keys, ","))
	} else {
		key = fmt.Sprintf("xor:%d(#%d,%s)", w, constAcc, strings.Join(keys, ","))
	}
	out := n.atom(key, w)
	if name, ok := out.atomName(); ok {
		n.bitOps[name] = wordBitOp{op: "xor", width: w, constVal: constAcc, operands: operands}
	}
	return out
}

func (n *wordNormalizer) normalizeAnd(t *term, w int) *wordForm {
	m := mask(w)
	constAcc := m
	set := map[string]*wordForm{}
	addForm := func(f *wordForm) bool {
		if f.isConstant() {
			constAcc &= f.constant()
			return constAcc != 0
		}
		set[f.key()] = f
		return true
	}
	for _, leaf := range flattenBitTerms(t, "and", w) {
		f := n.form(leaf, w)
		if bo, ok := n.singleBitOp(f, "and", w); ok {
			constAcc &= bo.constVal
			if constAcc == 0 {
				return constantForm(w, 0)
			}
			for _, opnd := range bo.operands {
				if !addForm(opnd) {
					return constantForm(w, 0)
				}
			}
			continue
		}
		if !addForm(f) {
			return constantForm(w, 0)
		}
	}
	// Complement cancellation: x & ^x == 0.
	if len(set) > 1 {
		for _, f := range set {
			for _, g := range set {
				if f != g && n.formsAreBitComplements(f, g, w) {
					return constantForm(w, 0)
				}
			}
		}
	}
	// Absorption: x & (x | y) == x, and c & (c_or | y) == c when every bit of c is set in c_or.
	var absorbed []string
	for k, g := range set {
		bo, ok := n.singleBitOp(g, "or", w)
		if !ok {
			continue
		}
		if (constAcc &^ bo.constVal & m) == 0 {
			absorbed = append(absorbed, k)
			continue
		}
		for _, u := range bo.operands {
			if _, present := set[u.key()]; present {
				absorbed = append(absorbed, k)
				break
			}
		}
	}
	for _, k := range absorbed {
		delete(set, k)
	}
	if len(set) == 0 {
		return constantForm(w, constAcc)
	}
	if len(set) == 1 && constAcc == m {
		for _, only := range set {
			return only
		}
	}
	keys := make([]string, 0, len(set))
	for k := range set {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	operands := make([]*wordForm, len(keys))
	for i, k := range keys {
		operands[i] = set[k]
	}
	var key string
	if constAcc == m {
		key = fmt.Sprintf("and:%d(%s)", w, strings.Join(keys, ","))
	} else {
		key = fmt.Sprintf("and:%d(#%d,%s)", w, constAcc, strings.Join(keys, ","))
	}
	out := n.atom(key, w)
	if name, ok := out.atomName(); ok {
		n.bitOps[name] = wordBitOp{op: "and", width: w, constVal: constAcc, operands: operands}
	}
	return out
}

func (n *wordNormalizer) normalizeOr(t *term, w int) *wordForm {
	m := mask(w)
	constAcc := uint64(0)
	set := map[string]*wordForm{}
	addForm := func(f *wordForm) bool {
		if f.isConstant() {
			constAcc = (constAcc | f.constant()) & m
			return constAcc != m
		}
		set[f.key()] = f
		return true
	}
	for _, leaf := range flattenBitTerms(t, "or", w) {
		f := n.form(leaf, w)
		if bo, ok := n.singleBitOp(f, "or", w); ok {
			constAcc = (constAcc | bo.constVal) & m
			if constAcc == m {
				return constantForm(w, m)
			}
			for _, opnd := range bo.operands {
				if !addForm(opnd) {
					return constantForm(w, m)
				}
			}
			continue
		}
		if !addForm(f) {
			return constantForm(w, m)
		}
	}
	// Complement law: x | ^x == mask(w).
	if len(set) > 1 {
		for _, f := range set {
			for _, g := range set {
				if f != g && n.formsAreBitComplements(f, g, w) {
					return constantForm(w, m)
				}
			}
		}
	}
	// Absorption: x | (x & y) == x, and c | (c_and & y) == c when every bit of c_and is set in c.
	var absorbed []string
	for k, g := range set {
		bo, ok := n.singleBitOp(g, "and", w)
		if !ok {
			continue
		}
		if (bo.constVal &^ constAcc & m) == 0 {
			absorbed = append(absorbed, k)
			continue
		}
		for _, u := range bo.operands {
			if _, present := set[u.key()]; present {
				absorbed = append(absorbed, k)
				break
			}
		}
	}
	for _, k := range absorbed {
		delete(set, k)
	}
	if len(set) == 0 {
		return constantForm(w, constAcc)
	}
	if len(set) == 1 && constAcc == 0 {
		for _, only := range set {
			return only
		}
	}
	keys := make([]string, 0, len(set))
	for k := range set {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	operands := make([]*wordForm, len(keys))
	for i, k := range keys {
		operands[i] = set[k]
	}
	var key string
	if constAcc == 0 {
		key = fmt.Sprintf("or:%d(%s)", w, strings.Join(keys, ","))
	} else {
		key = fmt.Sprintf("or:%d(#%d,%s)", w, constAcc, strings.Join(keys, ","))
	}
	out := n.atom(key, w)
	if name, ok := out.atomName(); ok {
		n.bitOps[name] = wordBitOp{op: "or", width: w, constVal: constAcc, operands: operands}
	}
	return out
}

// form normalizes t's value modulo 2^w. A term narrower than w keeps its
// own wrap: it is normalized at its width and, unless constant, is an atom
// of the wider form.
func (n *wordNormalizer) form(t *term, w int) *wordForm {
	key := wordMemoKey{t, w}
	if f, done := n.memo[key]; done {
		return f
	}
	f := n.formUncached(t, w)
	n.memo[key] = f
	return f
}

func (n *wordNormalizer) formUncached(t *term, w int) *wordForm {
	if t == nil {
		return n.atom("nil", max(w, 1))
	}
	if w <= 0 || w > 64 || t.width <= 0 || t.width > 64 {
		// Outside the 1..64-bit algebra: an atom of its own identity.
		return n.atom(fmt.Sprintf("opaque:%p:%d", t, w), max(w, 1))
	}
	m := mask(w)
	switch t.kind {
	case termConst:
		return constantForm(w, t.value&mask(t.width)&m)
	case termParam:
		// The parameter's value at its view: the same name at another view
		// width is another atom (a truncated view is a different function).
		return n.atom(fmt.Sprintf("p:%s:%d:%d", t.name, t.width, t.declaredWidth()), w)
	}
	if t.width < w {
		// A narrower term wraps at its own width before it is read wider.
		inner := n.form(t, t.width)
		if inner.isConstant() {
			return constantForm(w, inner.constant())
		}
		return n.atom("narrow:"+inner.key(), w)
	}
	switch t.kind {
	case termBinary:
		// Look through sign/zero extension idioms `(x shl k) sar k` /
		// `(x shl k) shr k` when the low w bits sit below k (including
		// signed identity `extendTerm(..., w, w, true)` where k == 0).
		if (t.op == "sar" || t.op == "shr") && t.right != nil && t.right.kind == termConst &&
			t.left != nil && t.left.kind == termBinary && t.left.width == t.width &&
			t.left.op == "shl" && t.left.right != nil && t.left.right.kind == termConst &&
			t.left.right.value == t.right.value && t.right.value < uint64(t.width) &&
			w <= t.width-int(t.right.value) && t.left.left != nil {
			return n.form(t.left.left, w)
		}
		switch t.op {
		case "add", "sub":
			// The low w bits of a sum or difference are those of its
			// operands' low w bits.
			return n.form(t.left, w).combine(n.form(t.right, w), t.op == "sub")
		case "mul":
			// The low w bits of a product are those of its operands' low w
			// bits: the polynomials multiply modulo 2^w.
			l, r := n.form(t.left, w), n.form(t.right, w)
			if product, ok := l.multiply(r); ok {
				return product
			}
			return n.atom(n.commutative("mul", w, l, r), w)
		case "shl":
			if t.right != nil {
				if r := n.form(t.right, t.width); r.isConstant() {
					// A shift by a constant is a multiplication by 2^(k mod
					// width), the algebra's shift (asm/verify.go linearAt).
					shift := r.constant() % uint64(t.width)
					return n.form(t.left, w).scale(uint64(1) << shift)
				}
			}
		case "and":
			return n.normalizeAnd(t, w)
		case "or":
			return n.normalizeOr(t, w)
		case "xor":
			return n.normalizeXor(t, w)
		}
		if t.left != nil && t.right != nil {
			l, r := n.form(t.left, t.width), n.form(t.right, t.width)
			if l.isConstant() && r.isConstant() {
				return constantForm(w, evalBinary(t.op, l.constant(), r.constant(), t.width)&m)
			}
		}
	case termFloat:
		var vals []uint64
		var widths []int
		allConst := true
		for _, arg := range []*term{t.left, t.right, t.cond} {
			if arg == nil {
				continue
			}
			f := n.form(arg, arg.width)
			if !f.isConstant() {
				allConst = false
				break
			}
			vals = append(vals, f.constant())
			widths = append(widths, arg.width)
		}
		if allConst && len(vals) > 0 {
			return constantForm(w, floatEval(t.op, t.width, vals, widths)&m)
		}
	case termIte:
		if t.cond != nil && t.left != nil && t.right != nil {
			if cf := n.form(t.cond, t.cond.width); cf.isConstant() {
				if cf.constant() != 0 {
					return n.form(t.left, w)
				}
				return n.form(t.right, w)
			}
			lf, rf := n.form(t.left, w), n.form(t.right, w)
			if lf.equal(rf) {
				return lf
			}
		}
	case termCmp:
		if kind, _ := splitFlagsKind(t.op); kind == "" && t.left != nil && t.right != nil && t.left.width > 0 && t.left.width <= 64 {
			lf, rf := n.form(t.left, t.left.width), n.form(t.right, t.left.width)
			if lf.isConstant() && rf.isConstant() {
				if conditionHolds(t.op, lf.constant(), rf.constant(), t.left.width) {
					return constantForm(w, 1)
				}
				return constantForm(w, 0)
			}
			if lf.equal(rf) {
				if conditionHolds(t.op, 0, 0, t.left.width) {
					return constantForm(w, 1)
				}
				return constantForm(w, 0)
			}
		}
	}
	// Anything else is an atom over its operands at their own widths: a
	// shift right or a division reads bits above w, a comparison or a
	// conditional is not arithmetic. Its value is taken modulo 2^w as a
	// whole, so equal keys still mean equal low bits.
	return n.atom(n.structural(t), w)
}

// commutative keys a commutative operation at width w over two operand
// forms, the operands sorted.
func (n *wordNormalizer) commutative(op string, w int, l, r *wordForm) string {
	a, b := l.key(), r.key()
	if b < a {
		a, b = b, a
	}
	return fmt.Sprintf("%s:%d(%s,%s)", op, w, a, b)
}

// structural keys a term the forms do not open: its kind, operation,
// width, name, and its operands' forms at their own widths. Only an
// equality or inequality with equal operand widths is symmetric.
func (n *wordNormalizer) structural(t *term) string {
	operand := func(c *term) string {
		if c == nil {
			return "-"
		}
		return n.form(c, c.width).key()
	}
	switch t.kind {
	case termCmp:
		op := normalizeCmpOp(t.op)
		l, r := operand(t.left), operand(t.right)
		if (op == "eq" || op == "ne") && t.left != nil && t.right != nil && t.left.width == t.right.width && r < l {
			l, r = r, l
		}
		return fmt.Sprintf("cmp:%s:%d(%s,%s)", op, t.width, l, r)
	case termIte:
		cond, swapped := canonicalIteCond(t.cond)
		l, r := t.left, t.right
		if swapped {
			l, r = r, l
		}
		return fmt.Sprintf("ite:%d(%s,%s,%s)", t.width, operand(cond), operand(l), operand(r))
	case termApply:
		parts := make([]string, len(t.args))
		for i, a := range t.args {
			parts[i] = operand(a)
		}
		return fmt.Sprintf("apply:%s:%d(%s)", t.name, t.width, strings.Join(parts, ","))
	case termSelect:
		if t.left == nil {
			return fmt.Sprintf("select:%d:%s(-)", t.width, t.name)
		}
		return fmt.Sprintf("select:%d:%s(%s)", t.width, t.name, n.form(t.left, 32).key())
	case termQuant:
		return fmt.Sprintf("quant:%s:%d:%s:%d(%s)", t.op, t.width, t.name, t.value, operand(t.left))
	}
	return fmt.Sprintf("%d:%s:%d:%s(%s,%s,%s)", t.kind, t.op, t.width, t.name, operand(t.left), operand(t.right), operand(t.cond))
}

// wordsEqual reports two terms equal in their low w bits by polynomial
// word-level normalization modulo 2^w. False means only that the forms do
// not decide the equality.
func wordsEqual(a, b *term, w int) bool {
	if a == nil || b == nil || w <= 0 || w > 64 {
		return false
	}
	n := newWordNormalizer()
	return n.form(a, w).equal(n.form(b, w))
}

// --- equality-hypothesis propagation ---------------------------------------

// paramSubst records a consistent conjunction of parameter equalities
// (`param == const` and acyclic `param1 == param2` at equal declared widths).
// Every substitution performed under a paramSubst preserves exact Boolean
// equivalence of the enclosing disjunction, conjunction, or conditional.
type paramSubst struct {
	consts        map[string]uint64
	alias         map[string]string
	widths        map[string]int
	contradiction bool
}

func newParamSubst() *paramSubst {
	return &paramSubst{
		consts: map[string]uint64{},
		alias:  map[string]string{},
		widths: map[string]int{},
	}
}

func (s *paramSubst) empty() bool {
	return !s.contradiction && len(s.consts) == 0 && len(s.alias) == 0
}

func (s *paramSubst) resolve(name string) (root string, val uint64, isConst bool) {
	root = name
	for next, ok := s.alias[root]; ok; next, ok = s.alias[root] {
		root = next
	}
	val, isConst = s.consts[root]
	return root, val, isConst
}

func (s *paramSubst) bindConst(name string, width int, val uint64) bool {
	val &= mask(width)
	root, curVal, isConst := s.resolve(name)
	if isConst {
		if curVal != val {
			s.contradiction = true
			return true
		}
		return false
	}
	s.consts[root] = val
	s.widths[root] = width
	return true
}

func (s *paramSubst) bindEqual(a, b string, width int) bool {
	ra, va, ca := s.resolve(a)
	rb, vb, cb := s.resolve(b)
	if ra == rb {
		return false
	}
	if ca && cb {
		if va != vb {
			s.contradiction = true
			return true
		}
		return false
	}
	if ca {
		s.alias[rb] = ra
		s.widths[rb] = width
		return true
	}
	if cb {
		s.alias[ra] = rb
		s.widths[ra] = width
		return true
	}
	if ra < rb {
		s.alias[rb] = ra
	} else {
		s.alias[ra] = rb
	}
	s.widths[ra] = width
	s.widths[rb] = width
	return true
}

// without returns a substitution that does not reference boundName (for
// quantifier scope safety).
func (s *paramSubst) without(boundName string) *paramSubst {
	_, inC := s.consts[boundName]
	_, inA := s.alias[boundName]
	_, inW := s.widths[boundName]
	if !inC && !inA && !inW {
		return s
	}
	out := newParamSubst()
	// Group non-bound names by their root in s.
	groups := map[string][]string{}
	for name := range s.widths {
		if name == boundName {
			continue
		}
		root, _, _ := s.resolve(name)
		groups[root] = append(groups[root], name)
	}
	for root, members := range groups {
		sort.Strings(members)
		if val, isConst := s.consts[root]; isConst {
			for _, name := range members {
				out.bindConst(name, s.widths[name], val)
			}
		} else if len(members) > 1 {
			first := members[0]
			for _, name := range members[1:] {
				out.bindEqual(first, name, s.widths[first])
			}
		}
	}
	return out
}

// A branch can specialize a shared child differently for every path to it.
// Bound the speculative pass before it turns a small term DAG into a tree.
// Exhaustion discards the entire attempt and hands the original root to the
// decision engines. The limit charges visits, including substitution walks.
const hypothesisVisitLimit = 16 * 1024

type hypothesisWork struct {
	remaining int
}

func (work *hypothesisWork) visit() bool {
	if work.remaining > 0 {
		work.remaining--
		return true
	}
	work.remaining = -1
	return false
}

func propagateHypotheses(root *term) *term {
	work := hypothesisWork{remaining: hypothesisVisitLimit}
	result := work.propagateHypothesesBool(root, 32)
	if work.remaining < 0 {
		return root
	}
	return result
}

// unwrapFullParam recognizes an injective view of a parameter at cmpWidth:
// the parameter itself (not truncated below its declared width), a mask
// covering all of its declared bits, or a sign extension from its declared
// width to cmpWidth. Truncated views (`u32_trunc_u64(x)`) are rejected so
// a narrow comparison never constrains high bits of a wider parameter.
func unwrapFullParam(t *term, cmpWidth int) (name string, declaredWidth int, signedExt bool, ok bool) {
	if t == nil {
		return "", 0, false, false
	}
	t = stripLowMask(t, cmpWidth)
	if t == nil {
		return "", 0, false, false
	}
	switch t.kind {
	case termParam:
		d := t.declaredWidth()
		if d <= 0 || d > 64 || t.width < d || cmpWidth < d {
			return "", 0, false, false
		}
		return t.name, d, false, true
	case termBinary:
		if t.op == "and" && t.left != nil && t.right != nil {
			for _, pair := range [2][2]*term{{t.left, t.right}, {t.right, t.left}} {
				p, c := pair[0], pair[1]
				if p.kind == termParam && c.kind == termConst {
					d := p.declaredWidth()
					if d > 0 && d <= 64 && p.width >= d && cmpWidth >= d && c.value&mask(d) == mask(d) {
						return p.name, d, false, true
					}
				}
			}
		}
		if t.op == "sar" && t.width == cmpWidth && t.right != nil && t.right.kind == termConst &&
			t.left != nil && t.left.kind == termBinary && t.left.width == cmpWidth &&
			t.left.op == "shl" && t.left.right != nil && t.left.right.kind == termConst &&
			t.left.right.value == t.right.value && t.right.value < uint64(cmpWidth) {
			d := cmpWidth - int(t.right.value)
			if innerName, innerDecl, innerSigned, innerOK := unwrapFullParam(t.left.left, cmpWidth); innerOK && !innerSigned && innerDecl == d {
				return innerName, d, true, true
			}
		}
	}
	return "", 0, false, false
}

func (work *hypothesisWork) extractComparisonEquality(left, right *term, s *paramSubst) bool {
	if left == nil || right == nil || left.width != right.width || left.width <= 0 || left.width > 64 {
		return false
	}
	w := left.width
	l, r := left, right
	if !s.empty() {
		l = work.substituteParams(l, s)
		r = work.substituteParams(r, s)
	}
	if l.kind == termConst && r.kind == termConst {
		if l.value&mask(w) != r.value&mask(w) {
			s.contradiction = true
			return true
		}
		return false
	}
	bindParamConst := func(p, c *term) (bool, bool) {
		if c.kind != termConst {
			return false, false
		}
		name, declW, signedExt, ok := unwrapFullParam(p, w)
		if !ok {
			return false, false
		}
		cval := c.value & mask(w)
		if !signedExt {
			if cval&^mask(declW) != 0 {
				s.contradiction = true
				return true, true
			}
			return s.bindConst(name, declW, cval), true
		}
		low := cval & mask(declW)
		if signExtendBits(low, declW)&mask(w) != cval {
			s.contradiction = true
			return true, true
		}
		return s.bindConst(name, declW, low), true
	}
	if added, matched := bindParamConst(l, r); matched {
		return added
	}
	if added, matched := bindParamConst(r, l); matched {
		return added
	}
	n1, d1, s1, ok1 := unwrapFullParam(l, w)
	n2, d2, s2, ok2 := unwrapFullParam(r, w)
	if ok1 && ok2 && d1 == d2 && s1 == s2 {
		return s.bindEqual(n1, n2, d1)
	}
	return false
}

// extractParamEqualities collects conjunctive parameter equalities implied
// by requiring the 1-bit term t to equal wantTrue. Returns true when at
// least one new binding or contradiction is recorded in s.
func isBoolCond(cond *term) bool {
	if cond == nil {
		return false
	}
	return cond.width == 1 || cond.kind == termCmp || booleanValued(cond, map[*term]bool{})
}

func (work *hypothesisWork) extractParamEqualities(t *term, wantTrue bool, s *paramSubst, depth int) bool {
	if t == nil || depth <= 0 || s.contradiction || !work.visit() {
		return false
	}
	t = stripLowMask(t, 1)
	if t == nil {
		return false
	}
	switch t.kind {
	case termConst:
		if (t.value&1 == 1) != wantTrue {
			s.contradiction = true
			return true
		}
		return false
	case termParam:
		if t.declaredWidth() == 1 {
			val := uint64(0)
			if wantTrue {
				val = 1
			}
			return s.bindConst(t.name, 1, val)
		}
	case termBinary:
		switch t.op {
		case "xor":
			if t.right != nil && t.right.kind == termConst {
				if t.right.value&1 == 1 {
					return work.extractParamEqualities(t.left, !wantTrue, s, depth-1)
				}
				return work.extractParamEqualities(t.left, wantTrue, s, depth-1)
			}
			if t.left != nil && t.left.kind == termConst {
				if t.left.value&1 == 1 {
					return work.extractParamEqualities(t.right, !wantTrue, s, depth-1)
				}
				return work.extractParamEqualities(t.right, wantTrue, s, depth-1)
			}
		case "and":
			if wantTrue {
				a := work.extractParamEqualities(t.left, true, s, depth-1)
				b := work.extractParamEqualities(t.right, true, s, depth-1)
				return a || b
			}
		case "or":
			if !wantTrue {
				a := work.extractParamEqualities(t.left, false, s, depth-1)
				b := work.extractParamEqualities(t.right, false, s, depth-1)
				return a || b
			}
		}
	case termIte:
		if isBoolCond(t.cond) && t.left != nil && t.right != nil {
			if t.left.kind == termConst && (t.left.value&1 == 1) != wantTrue {
				a := work.extractParamEqualities(t.cond, false, s, depth-1)
				b := work.extractParamEqualities(t.right, wantTrue, s, depth-1)
				return a || b
			}
			if t.right.kind == termConst && (t.right.value&1 == 1) != wantTrue {
				a := work.extractParamEqualities(t.cond, true, s, depth-1)
				b := work.extractParamEqualities(t.left, wantTrue, s, depth-1)
				return a || b
			}
		}
	case termCmp:
		if (t.op == "eq" && wantTrue) || (t.op == "ne" && !wantTrue) {
			return work.extractComparisonEquality(t.left, t.right, s)
		}
		if ((t.op == "ne" && wantTrue) || (t.op == "eq" && !wantTrue)) && t.left != nil && t.right != nil && t.left.width == t.right.width {
			l, r := t.left, t.right
			if !s.empty() {
				l = work.substituteParams(l, s)
				r = work.substituteParams(r, s)
			}
			if l.kind == termConst && r.kind == termConst && l.value&mask(l.width) == r.value&mask(l.width) {
				s.contradiction = true
				return true
			}
		}
	}
	return false
}

func rebuildBinary(op string, width int, l, r *term) *term {
	m := mask(width)
	if l.kind == termConst && r.kind == termConst {
		return constTerm(evalBinary(op, l.value&m, r.value&m, width), width)
	}
	switch op {
	case "and":
		if (l.kind == termConst && l.value&m == 0) || (r.kind == termConst && r.value&m == 0) {
			return constTerm(0, width)
		}
		if r.kind == termConst && r.value&m == m && l.width == width {
			return l
		}
		if l.kind == termConst && l.value&m == m && r.width == width {
			return r
		}
	case "or":
		if (l.kind == termConst && l.value&m == m) || (r.kind == termConst && r.value&m == m) {
			return constTerm(m, width)
		}
		if r.kind == termConst && r.value&m == 0 && l.width == width {
			return l
		}
		if l.kind == termConst && l.value&m == 0 && r.width == width {
			return r
		}
	case "xor":
		if r.kind == termConst && r.value&m == 0 && l.width == width {
			return l
		}
		if l.kind == termConst && l.value&m == 0 && r.width == width {
			return r
		}
	case "mul":
		if (l.kind == termConst && l.value&m == 0) || (r.kind == termConst && r.value&m == 0) {
			return constTerm(0, width)
		}
		if r.kind == termConst && r.value&m == 1 && l.width == width {
			return l
		}
		if l.kind == termConst && l.value&m == 1 && r.width == width {
			return r
		}
	case "shl", "shr", "sar":
		if r.kind == termConst && (r.value&m)%uint64(width) == 0 && l.width == width {
			return l
		}
		if l.kind == termConst && l.value&m == 0 {
			return constTerm(0, width)
		}
	}
	if l.width == width && r.width == width {
		return binaryTerm(op, l, r)
	}
	return &term{kind: termBinary, width: width, op: op, left: l, right: r}
}

// substituteParams applies s to a term DAG, memoized per node, folding
// constants through arithmetic, comparisons, conditionals, and udiv/sdiv.
func (work *hypothesisWork) substituteParams(root *term, s *paramSubst) *term {
	if root == nil || s == nil || s.empty() {
		return root
	}
	return work.substituteParamsMemo(root, s, map[*term]*term{})
}

func (work *hypothesisWork) substituteParamsMemo(t *term, s *paramSubst, memo map[*term]*term) *term {
	if t == nil {
		return nil
	}
	if cached, ok := memo[t]; ok {
		return cached
	}
	if !work.visit() {
		return t
	}
	var out *term
	switch t.kind {
	case termConst:
		out = t
	case termParam:
		root, val, isConst := s.resolve(t.name)
		switch {
		case isConst:
			out = constTerm(val, t.width)
		case root != t.name:
			out = &term{kind: termParam, width: t.width, name: root, declared: t.declaredWidth()}
		default:
			out = t
		}
	case termBinary:
		l := work.substituteParamsMemo(t.left, s, memo)
		r := work.substituteParamsMemo(t.right, s, memo)
		if l == t.left && r == t.right {
			out = t
		} else {
			out = rebuildBinary(t.op, t.width, l, r)
		}
	case termCmp:
		l := work.substituteParamsMemo(t.left, s, memo)
		r := work.substituteParamsMemo(t.right, s, memo)
		if l == t.left && r == t.right {
			out = t
		} else {
			c := cmpTerm(t.op, l, r)
			if c.width != t.width {
				if c.kind == termConst {
					c = constTerm(c.value, t.width)
				} else {
					c = truncate(c, t.width)
				}
			}
			out = c
		}
	case termIte:
		c := work.substituteParamsMemo(t.cond, s, memo)
		l := work.substituteParamsMemo(t.left, s, memo)
		r := work.substituteParamsMemo(t.right, s, memo)
		switch {
		case c.kind == termConst:
			if c.value != 0 {
				out = adaptWidth(l, t.width)
			} else {
				out = adaptWidth(r, t.width)
			}
		case l.kind == termConst && r.kind == termConst && l.value&mask(t.width) == r.value&mask(t.width):
			out = constTerm(l.value, t.width)
		case c == t.cond && l == t.left && r == t.right:
			out = t
		default:
			out = iteTerm(c, l, r)
			if out.width != t.width {
				out = adaptWidth(out, t.width)
			}
		}
	case termFloat:
		var args []*term
		changed := false
		for _, arg := range []*term{t.left, t.right, t.cond} {
			if arg == nil {
				continue
			}
			sub := work.substituteParamsMemo(arg, s, memo)
			if sub != arg {
				changed = true
			}
			args = append(args, sub)
		}
		if !changed {
			out = t
		} else {
			out = floatTerm(t.op, t.width, args...)
		}
	case termSelect:
		idx := work.substituteParamsMemo(t.left, s, memo)
		if idx == t.left {
			out = t
		} else {
			out = &term{kind: termSelect, width: t.width, name: t.name, left: idx}
		}
	case termApply:
		changed := false
		args := make([]*term, len(t.args))
		for i, a := range t.args {
			args[i] = work.substituteParamsMemo(a, s, memo)
			if args[i] != a {
				changed = true
			}
		}
		if !changed {
			out = t
		} else {
			out = &term{kind: termApply, width: t.width, name: t.name, args: args}
		}
	case termQuant:
		inner := s.without(t.name)
		if inner.empty() {
			out = t
		} else {
			var body *term
			if inner == s {
				body = work.substituteParamsMemo(t.left, s, memo)
			} else {
				body = work.substituteParams(t.left, inner)
			}
			if body == t.left {
				out = t
			} else {
				out = &term{kind: termQuant, width: t.width, op: t.op, name: t.name, value: t.value, left: body}
			}
		}
	default:
		out = t
	}
	memo[t] = out
	return out
}

func flattenBoolOp(root *term, op string, work *hypothesisWork) []*term {
	type entry struct {
		t      *term
		negate bool
	}
	// AND and OR are idempotent. A node reached in the same polarity
	// contributes the same literal(s), including through a De Morgan edge.
	seen := make(map[entry]bool)
	var items []*term
	stack := []entry{{t: root, negate: false}}
	for len(stack) > 0 {
		cur := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if cur.t == nil || seen[cur] {
			continue
		}
		if !work.visit() {
			return nil
		}
		seen[cur] = true
		inner := stripLowMask(cur.t, 1)
		if inner == nil {
			continue
		}
		if inner.kind == termBinary && inner.op == "xor" {
			if inner.right != nil && inner.right.kind == termConst {
				if inner.right.value&1 == 1 {
					stack = append(stack, entry{t: inner.left, negate: !cur.negate})
					continue
				}
				stack = append(stack, entry{t: inner.left, negate: cur.negate})
				continue
			}
			if inner.left != nil && inner.left.kind == termConst {
				if inner.left.value&1 == 1 {
					stack = append(stack, entry{t: inner.right, negate: !cur.negate})
					continue
				}
				stack = append(stack, entry{t: inner.right, negate: cur.negate})
				continue
			}
		}
		// Direct flattening for `op`, plus De Morgan dual under negation:
		// !(A || B) == !A && !B, !(A && B) == !A || !B.
		if inner.kind == termBinary && inner.left != nil && inner.right != nil {
			if (!cur.negate && inner.op == op) || (cur.negate && ((op == "and" && inner.op == "or") || (op == "or" && inner.op == "and"))) {
				stack = append(stack,
					entry{t: inner.right, negate: cur.negate},
					entry{t: inner.left, negate: cur.negate},
				)
				continue
			}
		}
		leaf := truncate(cur.t, 1)
		if cur.negate {
			if inner.kind == termConst {
				leaf = constTerm((inner.value&1)^1, 1)
			} else if inner.kind == termCmp {
				if neg := negatedCmp(truncate(inner, 1)); neg != nil {
					leaf = neg
				} else {
					leaf = rebuildBinary("xor", 1, truncate(inner, 1), constTerm(1, 1))
				}
			} else {
				leaf = rebuildBinary("xor", 1, truncate(inner, 1), constTerm(1, 1))
			}
		}
		items = append(items, leaf)
	}
	return items
}

// propagateHypothesesFlat simplifies a flat 1-bit disjunction ("or") or
// conjunction ("and") by harvesting parameter equalities implied by defining
// guards and substituting them into all other items. Defining guards are
// never rewritten by their own bindings, preserving exact truth-table
// equivalence on every assignment.
func (work *hypothesisWork) propagateHypothesesFlat(root *term, items []*term, op string, depth int) *term {
	wantTrue := op == "and"
	absorbing := uint64(1)
	identity := uint64(0)
	if op == "and" {
		absorbing = 0
		identity = 1
	}

	s := newParamSubst()
	definedBy := make([]bool, len(items))
	dropped := make([]bool, len(items))
	changed := false
	substitute := func(i int) {
		next := work.substituteParams(items[i], s)
		if next != items[i] {
			items[i] = next
			changed = true
		}
	}

	harvestAndSub := func() (done bool, absorbed bool) {
		for round := 0; round < 8; round++ {
			progress := false
			for i := range items {
				if dropped[i] || definedBy[i] {
					continue
				}
				if !s.empty() {
					substitute(i)
				}
				if v := stripLowMask(items[i], 1); v != nil && v.kind == termConst {
					if v.value&1 == absorbing {
						return true, true
					}
					dropped[i] = true
					changed = true
					continue
				}
				if work.extractParamEqualities(items[i], wantTrue, s, 32) {
					if s.contradiction {
						return true, true
					}
					definedBy[i] = true
					progress = true
				}
			}
			if !progress {
				break
			}
		}
		if !s.empty() {
			for i := range items {
				if dropped[i] || definedBy[i] {
					continue
				}
				substitute(i)
				if v := stripLowMask(items[i], 1); v != nil && v.kind == termConst {
					if v.value&1 == absorbing {
						return true, true
					}
					dropped[i] = true
					changed = true
				}
			}
		}
		return false, false
	}

	if _, absorbed := harvestAndSub(); absorbed {
		return constTerm(absorbing, 1)
	}

	// Recursively simplify non-defining items (e.g., an ite branch that
	// collapses to a guard `xor(H, 1)`), and if any item changed, run one
	// more harvest pass so new guards can simplify sibling terms (such as
	// unsignedDivisionFacts).
	if depth > 1 {
		childrenChanged := false
		for i := range items {
			if dropped[i] || definedBy[i] {
				continue
			}
			next := work.propagateHypothesesBool(items[i], depth-1)
			if next != items[i] {
				items[i] = next
				childrenChanged = true
			}
			if v := stripLowMask(items[i], 1); v != nil && v.kind == termConst {
				if v.value&1 == absorbing {
					return constTerm(absorbing, 1)
				}
				dropped[i] = true
				changed = true
			}
		}
		if childrenChanged {
			changed = true
			if _, absorbed := harvestAndSub(); absorbed {
				return constTerm(absorbing, 1)
			}
		}
	}

	if !changed {
		return root
	}
	var acc *term
	for i, item := range items {
		if dropped[i] {
			continue
		}
		item = truncate(item, 1)
		if acc == nil {
			acc = item
		} else {
			acc = rebuildBinary(op, 1, acc, item)
		}
	}
	if acc == nil {
		return constTerm(identity, 1)
	}
	return acc
}

// propagateHypothesesBool simplifies a 1-bit Boolean term by propagating
// conjunctive parameter equalities across implications (`!H || C`,
// `H ? C | true`), guarded conjunctions (including guarded trap roots
// `H && trap`), and negated conjunctions (`!(H && !C)`). The returned term
// is logically equivalent to t on every parameter assignment.
func (work *hypothesisWork) propagateHypothesesBool(t *term, depth int) *term {
	if t == nil || depth <= 0 || !work.visit() {
		return t
	}
	inner := stripLowMask(t, 1)
	if inner == nil {
		return t
	}
	switch inner.kind {
	case termConst:
		return truncate(inner, 1)
	case termBinary:
		switch inner.op {
		case "or", "and":
			items := flattenBoolOp(inner, inner.op, work)
			if len(items) > 1 {
				return work.propagateHypothesesFlat(t, items, inner.op, depth)
			}
		case "xor":
			var body *term
			if inner.right != nil && inner.right.kind == termConst && inner.right.value&1 == 1 {
				body = inner.left
			} else if inner.left != nil && inner.left.kind == termConst && inner.left.value&1 == 1 {
				body = inner.right
			}
			if body != nil {
				next := work.propagateHypothesesBool(body, depth-1)
				if v := stripLowMask(next, 1); v != nil && v.kind == termConst {
					return constTerm((v.value&1)^1, 1)
				}
				if next == body {
					return truncate(t, 1)
				}
				return rebuildBinary("xor", 1, truncate(next, 1), constTerm(1, 1))
			}
		}
	case termIte:
		if !isBoolCond(inner.cond) || inner.left == nil || inner.right == nil {
			return t
		}
		cond := work.propagateHypothesesBool(inner.cond, depth-1)
		if c := stripLowMask(cond, 1); c != nil && c.kind == termConst {
			if c.value&1 == 1 {
				return work.propagateHypothesesBool(truncate(inner.left, 1), depth-1)
			}
			return work.propagateHypothesesBool(truncate(inner.right, 1), depth-1)
		}
		sThen := newParamSubst()
		work.extractParamEqualities(cond, true, sThen, 32)
		if sThen.contradiction {
			return work.propagateHypothesesBool(truncate(inner.right, 1), depth-1)
		}
		sElse := newParamSubst()
		work.extractParamEqualities(cond, false, sElse, 32)
		if sElse.contradiction {
			return work.propagateHypothesesBool(truncate(inner.left, 1), depth-1)
		}
		thenBranch := truncate(inner.left, 1)
		if !sThen.empty() {
			thenBranch = work.substituteParams(thenBranch, sThen)
		}
		thenBranch = work.propagateHypothesesBool(thenBranch, depth-1)

		elseBranch := truncate(inner.right, 1)
		if !sElse.empty() {
			elseBranch = work.substituteParams(elseBranch, sElse)
		}
		elseBranch = work.propagateHypothesesBool(elseBranch, depth-1)

		tb := stripLowMask(thenBranch, 1)
		eb := stripLowMask(elseBranch, 1)
		if tb != nil && eb != nil && tb.kind == termConst && eb.kind == termConst {
			tv, ev := tb.value&1, eb.value&1
			switch {
			case tv == ev:
				return constTerm(tv, 1)
			case tv == 1 && ev == 0:
				return truncate(cond, 1)
			case tv == 0 && ev == 1:
				return rebuildBinary("xor", 1, truncate(cond, 1), constTerm(1, 1))
			}
		}
		if cond == inner.cond && thenBranch == inner.left && elseBranch == inner.right {
			return truncate(t, 1)
		}
		return truncate(iteTerm(cond, thenBranch, elseBranch), 1)
	}
	return t
}

// simplifyLowered applies sound equality-hypothesis propagation to a
// lowered theorem's claim and trap obligations, dropping traps proved
// impossible by hypothesis propagation or word-level reasoning, and
// folding a claim proved tautological at the word level to constant true
// so the diagrams and clause engine check only remaining trap obligations.
func simplifyLowered(lowered *loweredTheorem) *loweredTheorem {
	claim := propagateHypotheses(lowered.claim)
	if holdsWordLevel(claim) {
		claim = constTerm(1, 1)
	}
	var traps []*term
	for _, trap := range lowered.traps {
		simplified := propagateHypotheses(trap)
		if v := stripLowMask(simplified, 1); v != nil && v.kind == termConst && v.value&1 == 0 {
			continue
		}
		if trapImpossibleWordLevel(simplified) {
			continue
		}
		traps = append(traps, simplified)
	}
	return lowered.withRoots(claim, traps)
}

// --- word-level facts and claim discharge ----------------------------------

type wordFacts struct {
	nonzero       map[int]map[string]bool
	trueForms     map[string]bool
	falseForms    map[string]bool
	contradiction bool
}

func newWordFacts() *wordFacts {
	return &wordFacts{
		nonzero:    map[int]map[string]bool{},
		trueForms:  map[string]bool{},
		falseForms: map[string]bool{},
	}
}

func (f *wordFacts) clone() *wordFacts {
	out := &wordFacts{
		nonzero:       make(map[int]map[string]bool, len(f.nonzero)),
		trueForms:     make(map[string]bool, len(f.trueForms)),
		falseForms:    make(map[string]bool, len(f.falseForms)),
		contradiction: f.contradiction,
	}
	for w, set := range f.nonzero {
		copySet := make(map[string]bool, len(set))
		for k := range set {
			copySet[k] = true
		}
		out.nonzero[w] = copySet
	}
	for k := range f.trueForms {
		out.trueForms[k] = true
	}
	for k := range f.falseForms {
		out.falseForms[k] = true
	}
	return out
}

func (f *wordFacts) markNonzero(w int, form *wordForm) {
	if form.isConstant() {
		if form.constant() == 0 {
			f.contradiction = true
		}
		return
	}
	set := f.nonzero[w]
	if set == nil {
		set = map[string]bool{}
		f.nonzero[w] = set
	}
	set[form.key()] = true
}

func (f *wordFacts) isNonzero(w int, form *wordForm) bool {
	if form.isConstant() {
		return form.constant() != 0
	}
	return f.nonzero[w][form.key()]
}

func (f *wordFacts) markBoolKey(key string, val bool) {
	if val {
		if f.falseForms[key] {
			f.contradiction = true
		}
		f.trueForms[key] = true
	} else {
		if f.trueForms[key] {
			f.contradiction = true
		}
		f.falseForms[key] = true
	}
}

// canonicalCmpKey names a flagless comparison canonically so symmetric
// spellings (`a == b` vs `b == a`, `a >= b` vs `b <= a`, `a > b` vs `b < a`)
// share one key.
func canonicalCmpKey(op string, lf, rf *wordForm) string {
	l, r := lf.key(), rf.key()
	switch op {
	case "eq", "ne":
		if r < l {
			l, r = r, l
		}
	case "hs", "cs":
		op = "ls"
		l, r = r, l
	case "hi":
		op = "lo"
		l, r = r, l
	case "cc":
		op = "lo"
	case "ge":
		op = "le"
		l, r = r, l
	case "gt":
		op = "lt"
		l, r = r, l
	}
	return fmt.Sprintf("cmp:%s(%s,%s)", op, l, r)
}

func (f *wordFacts) record(n *wordNormalizer, t *term, wantTrue bool, depth int) {
	if t == nil || depth <= 0 || f.contradiction || !n.proofWork.visit() {
		return
	}
	t = stripLowMask(t, 1)
	if t == nil {
		return
	}
	if t.kind == termConst {
		if (t.value&1 == 1) != wantTrue {
			f.contradiction = true
		}
		return
	}
	f.markBoolKey(n.form(t, 1).key(), wantTrue)
	switch t.kind {
	case termBinary:
		switch t.op {
		case "xor":
			if t.right != nil && t.right.kind == termConst {
				if t.right.value&1 == 1 {
					f.record(n, t.left, !wantTrue, depth-1)
				} else {
					f.record(n, t.left, wantTrue, depth-1)
				}
			} else if t.left != nil && t.left.kind == termConst {
				if t.left.value&1 == 1 {
					f.record(n, t.right, !wantTrue, depth-1)
				} else {
					f.record(n, t.right, wantTrue, depth-1)
				}
			}
		case "and":
			if wantTrue {
				f.record(n, t.left, true, depth-1)
				f.record(n, t.right, true, depth-1)
			}
		case "or":
			if !wantTrue {
				f.record(n, t.left, false, depth-1)
				f.record(n, t.right, false, depth-1)
			}
		}
	case termCmp:
		if kind, _ := splitFlagsKind(t.op); kind != "" || t.left == nil || t.right == nil || t.left.width <= 0 || t.left.width > 64 {
			return
		}
		effOp := t.op
		if !wantTrue {
			neg, ok := negatedCondition[effOp]
			if !ok {
				return
			}
			effOp = neg
		}
		w := t.left.width
		lf, rf := n.form(t.left, w), n.form(t.right, w)
		f.markBoolKey(canonicalCmpKey(effOp, lf, rf), true)
		if neg, ok := negatedCondition[effOp]; ok {
			f.markBoolKey(canonicalCmpKey(neg, lf, rf), false)
		}
		if lf.isConstant() && rf.isConstant() && !conditionHolds(effOp, lf.constant(), rf.constant(), w) {
			f.contradiction = true
			return
		}
		if lf.equal(rf) && !conditionHolds(effOp, 0, 0, w) {
			f.contradiction = true
			return
		}
		signBit := uint64(1) << uint(w-1)
		switch effOp {
		case "ne":
			if rf.isConstant() && rf.constant() == 0 {
				f.markNonzero(w, lf)
			}
			if lf.isConstant() && lf.constant() == 0 {
				f.markNonzero(w, rf)
			}
		case "eq":
			if rf.isConstant() && rf.constant() != 0 {
				f.markNonzero(w, lf)
			}
			if lf.isConstant() && lf.constant() != 0 {
				f.markNonzero(w, rf)
			}
		case "hi":
			f.markNonzero(w, lf)
		case "lo", "cc":
			f.markNonzero(w, rf)
		case "hs", "cs":
			if rf.isConstant() && rf.constant() != 0 {
				f.markNonzero(w, lf)
			}
		case "ls":
			if lf.isConstant() && lf.constant() != 0 {
				f.markNonzero(w, rf)
			}
		case "gt":
			if rf.isConstant() && rf.constant()&signBit == 0 {
				f.markNonzero(w, lf)
			}
		case "lt":
			if rf.isConstant() && (rf.constant() == 0 || rf.constant()&signBit != 0) {
				f.markNonzero(w, lf)
			}
		case "ge":
			if rf.isConstant() && rf.constant() != 0 && rf.constant()&signBit == 0 {
				f.markNonzero(w, lf)
			}
		case "le":
			if rf.isConstant() && rf.constant()&signBit != 0 {
				f.markNonzero(w, lf)
			}
		}
	}
}

// holdsWordLevel reports a 1-bit claim true for every input by its normal
// forms and guarded word-level facts. False means only that the forms do
// not decide it.
func holdsWordLevel(claim *term) bool {
	return newWordNormalizer().holds(claim, true, newWordFacts(), 64)
}

// trapImpossibleWordLevel reports a 1-bit trap root provably false for
// every input by word-level reasoning (e.g. `y != 0 && y == 0` or
// `n < 64 && n >= 64`).
func trapImpossibleWordLevel(trap *term) bool {
	return newWordNormalizer().holds(trap, false, newWordFacts(), 64)
}

func (n *wordNormalizer) holds(t *term, wantTrue bool, facts *wordFacts, depth int) bool {
	if t == nil || depth <= 0 || !n.proofWork.visit() {
		return false
	}
	if facts.contradiction {
		return true
	}
	t = stripLowMask(t, 1)
	if t == nil {
		return false
	}
	key := n.form(t, 1).key()
	if wantTrue && facts.trueForms[key] {
		return true
	}
	if !wantTrue && facts.falseForms[key] {
		return true
	}
	switch t.kind {
	case termConst:
		return (t.value&1 == 1) == wantTrue
	case termBinary:
		switch t.op {
		case "xor":
			if t.right != nil && t.right.kind == termConst {
				if t.right.value&1 == 1 {
					return n.holds(t.left, !wantTrue, facts, depth-1)
				}
				return n.holds(t.left, wantTrue, facts, depth-1)
			}
			if t.left != nil && t.left.kind == termConst {
				if t.left.value&1 == 1 {
					return n.holds(t.right, !wantTrue, facts, depth-1)
				}
				return n.holds(t.right, wantTrue, facts, depth-1)
			}
		case "and":
			if t.left == t.right {
				return n.holds(t.left, wantTrue, facts, depth-1)
			}
			if wantTrue {
				return n.holds(t.left, true, facts, depth-1) && n.holds(t.right, true, facts, depth-1)
			}
			// Proving a conjunction always false: assume every conjunct true;
			// a contradiction or any conjunct forced false establishes it.
			items := flattenBoolOp(t, "and", &n.proofWork)
			local := facts.clone()
			for _, item := range items {
				local.record(n, item, true, 16)
				if local.contradiction {
					return true
				}
			}
			for _, item := range items {
				if n.holds(item, false, local, depth-1) {
					return true
				}
			}
			return false
		case "or":
			if t.left == t.right {
				return n.holds(t.left, wantTrue, facts, depth-1)
			}
			if !wantTrue {
				return n.holds(t.left, false, facts, depth-1) && n.holds(t.right, false, facts, depth-1)
			}
			// Proving a disjunction always true: assume every disjunct false;
			// a contradiction or any disjunct forced true establishes it.
			items := flattenBoolOp(t, "or", &n.proofWork)
			local := facts.clone()
			for _, item := range items {
				local.record(n, item, false, 16)
				if local.contradiction {
					return true
				}
			}
			for _, item := range items {
				if n.holds(item, true, local, depth-1) {
					return true
				}
			}
			return false
		}
	case termIte:
		if !isBoolCond(t.cond) || t.left == nil || t.right == nil {
			return false
		}
		thenFacts := facts.clone()
		thenFacts.record(n, t.cond, true, 16)
		if !thenFacts.contradiction && !n.holds(t.left, wantTrue, thenFacts, depth-1) {
			return false
		}
		elseFacts := facts.clone()
		elseFacts.record(n, t.cond, false, 16)
		if !elseFacts.contradiction && !n.holds(t.right, wantTrue, elseFacts, depth-1) {
			return false
		}
		return true
	case termCmp:
		return n.holdsCmp(t, wantTrue, facts)
	}
	return false
}

func (n *wordNormalizer) holdsCmp(t *term, wantTrue bool, facts *wordFacts) bool {
	if kind, _ := splitFlagsKind(t.op); kind != "" || t.left == nil || t.right == nil {
		return false
	}
	effOp := t.op
	if !wantTrue {
		neg, ok := negatedCondition[effOp]
		if !ok {
			return false
		}
		effOp = neg
	}
	// A comparison compares at its left operand's width
	// (mapMemo.eval, conditionHolds).
	w := t.left.width
	if w <= 0 || w > 64 {
		return false
	}
	lf, rf := n.form(t.left, w), n.form(t.right, w)
	if facts.trueForms[canonicalCmpKey(effOp, lf, rf)] {
		return true
	}
	if lf.isConstant() && rf.isConstant() {
		return conditionHolds(effOp, lf.constant(), rf.constant(), w)
	}
	if lf.equal(rf) {
		return conditionHolds(effOp, 0, 0, w)
	}
	if effOp == "eq" || effOp == "ne" {
		diff := lf.combine(rf, true)
		if diff.isConstant() && diff.constant() != 0 {
			return effOp == "ne"
		}
		if effOp == "ne" {
			if (rf.isConstant() && rf.constant() == 0 && facts.isNonzero(w, lf)) ||
				(lf.isConstant() && lf.constant() == 0 && facts.isNonzero(w, rf)) {
				return true
			}
		}
		return false
	}
	m := mask(w)
	minSigned := uint64(1) << uint(w-1)
	maxSigned := minSigned - 1
	switch effOp {
	case "ls":
		if (lf.isConstant() && lf.constant() == 0) || (rf.isConstant() && rf.constant() == m) {
			return true
		}
	case "hs", "cs":
		if (rf.isConstant() && rf.constant() == 0) || (lf.isConstant() && lf.constant() == m) {
			return true
		}
	case "hi":
		if rf.isConstant() && rf.constant() == 0 && facts.isNonzero(w, lf) {
			return true
		}
	case "lo", "cc":
		if lf.isConstant() && lf.constant() == 0 && facts.isNonzero(w, rf) {
			return true
		}
	case "le":
		if (lf.isConstant() && lf.constant() == minSigned) || (rf.isConstant() && rf.constant() == maxSigned) {
			return true
		}
	case "ge":
		if (rf.isConstant() && rf.constant() == minSigned) || (lf.isConstant() && lf.constant() == maxSigned) {
			return true
		}
	}
	if t.right.width == w {
		return n.holdsUnsignedBound(effOp, w, t.left, t.right, lf, rf, facts)
	}
	return false
}

// holdsUnsignedBound decides direct unsigned order facts over total
// unsigned division (`udiv(a, b) <= a`, `udiv(a, b) * b <= a`,
// `a - udiv(a, b) * b < b`, `a - udiv(a, b) * b <= a`, under `b != 0`),
// unsigned right shift (`a >> k <= a`), and bitwise masking/joining
// (`(a & b) <= a`, `a <= (a | b)`).
func (n *wordNormalizer) holdsUnsignedBound(op string, w int, left, right *term, lf, rf *wordForm, facts *wordFacts) bool {
	// Normalize comparison direction so low <= high or low < high.
	strict := false
	switch op {
	case "ls":
		strict = false
	case "hs", "cs":
		strict = false
		left, right = right, left
		lf, rf = rf, lf
	case "lo", "cc":
		strict = true
	case "hi":
		strict = true
		left, right = right, left
		lf, rf = rf, lf
	default:
		return false
	}
	if !strict {
		// Unsigned right shift: floor(a / 2^(k mod w)) <= a.
		if s := stripLowMask(left, w); s != nil && s.kind == termBinary && s.op == "shr" && s.width == w && s.left != nil {
			if n.form(s.left, w).equal(rf) {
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
		}
		if bo, ok := n.singleBitOp(rf, "or", w); ok {
			for _, u := range bo.operands {
				if u.equal(lf) {
					return true
				}
			}
		}
	}
	// Unsigned division facts under a known-nonzero divisor b != 0.
	seen := map[*term]bool{}
	var found bool
	var walk func(*term)
	walk = func(node *term) {
		if node == nil || found || seen[node] {
			return
		}
		seen[node] = true
		if node.kind == termFloat && (node.op == "udiv" || node.op == "rv.udiv") && node.width == w && node.left != nil && node.right != nil && node.cond == nil {
			bForm := n.form(node.right, w)
			if facts.isNonzero(w, bForm) {
				aForm := n.form(node.left, w)
				qForm := n.form(node, w)
				prodForm, okProd := qForm.multiply(bForm)
				var remForm *wordForm
				if okProd {
					remForm = aForm.combine(prodForm, true)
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
		for _, arg := range node.args {
			walk(arg)
		}
	}
	walk(left)
	walk(right)
	return found
}

// WordLevelDecision decides a theorem by its normal forms alone, before
// any diagram or solver process: proven when, after sound equality-hypothesis
// propagation, every trap obligation is proved impossible and the claim
// holds word-level (holdsWordLevel). False leaves the theorem to the bit
// level, which a word-level proof would only have spared: the forms never
// refute.
func WordLevelDecision(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, guards map[string]Guard, decls Declarations) (Decision, bool) {
	lowered, undecided := lowerTheorem(sig, functions, guards, decls)
	if undecided != nil {
		return Decision{}, false
	}
	simplified := simplifyLowered(lowered)
	if len(simplified.traps) != 0 {
		return Decision{}, false
	}
	if !holdsWordLevel(simplified.claim) {
		return Decision{}, false
	}
	return Decision{Kind: DecisionProven, Message: "by word-level normalization (both sides reduce to one polynomial modulo 2^w)"}, true
}
