package asm

import (
	"fmt"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
)

// The word-level layer of the theorem decider (docs/spec/125-verification.md
// section 3): before any diagram, a claim's comparison is normalized at
// its operands' width, and an equality whose two sides reduce to the same
// normal form holds for every input. The bit level blasts a 64-bit product
// before it can compare anything, so `x * y == x * y` exceeded every node
// budget and came back open; the forms decide it, and sums of many
// operands and unrolled counted loops, in time linear in the term DAG.
//
// A form is a term's value modulo 2^w as a polynomial over atoms:
// Σ coefficient·monomial, a monomial a product of atoms (the empty one is
// the constant), coefficients reduced modulo 2^w. An atom is a parameter,
// a memory read, or a subterm the form does not open (a bitwise operation,
// a shift right, a comparison, a conditional, a narrower operation's
// wrapped result), identified by an interned key built from its operation,
// width, and its operands' forms, the operands of a commutative operation
// sorted. Equal keys are the same function of the inputs; equal formal
// polynomials over the integers modulo 2^w are equal functions; so equal
// forms are equal values. Every rewrite is a ring identity modulo 2^w (the
// linear normal form of the native validator, verify.go linearAt,
// extended with atoms and products), and nothing is trusted beyond that
// arithmetic. The converse fails (x·x - x is even, though its polynomial
// is not zero), which costs only completeness.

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

type wordNormalizer struct {
	memo   map[wordMemoKey]*wordForm
	intern map[string]int
}

type wordMemoKey struct {
	t *term
	w int
}

func newWordNormalizer() *wordNormalizer {
	return &wordNormalizer{memo: map[wordMemoKey]*wordForm{}, intern: map[string]int{}}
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
	if t.kind == termBinary {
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
			if t.right.kind == termConst {
				// A shift by a constant is a multiplication by 2^(k mod
				// width), the algebra's shift (asm/verify.go linearAt).
				shift := (t.right.value & mask(t.right.width)) % uint64(t.width)
				return n.form(t.left, w).scale(uint64(1) << shift)
			}
		case "and":
			// A mask keeping every bit below w is transparent modulo 2^w.
			for _, sides := range [2][2]*term{{t.left, t.right}, {t.right, t.left}} {
				if sides[1].kind == termConst && sides[1].width >= w && (sides[1].value&mask(sides[1].width))&m == m {
					return n.form(sides[0], w)
				}
			}
			l, r := n.form(t.left, w), n.form(t.right, w)
			return n.atom(n.commutative("and", w, l, r), w)
		case "or", "xor":
			// Bitwise at w: the low w bits are those of the operands' low
			// w bits.
			l, r := n.form(t.left, w), n.form(t.right, w)
			return n.atom(n.commutative(t.op, w, l, r), w)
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
		l, r := operand(t.left), operand(t.right)
		if (t.op == "eq" || t.op == "ne") && t.left != nil && t.right != nil && t.left.width == t.right.width && r < l {
			l, r = r, l
		}
		return fmt.Sprintf("cmp:%s:%d(%s,%s)", t.op, t.width, l, r)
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

// holdsWordLevel reports a 1-bit claim true for every input by its normal
// forms: a conjunction of such claims, an equality whose sides have equal
// forms, an inequality whose sides differ by a nonzero constant, or the
// constant 1. False means only that the forms do not decide it.
func holdsWordLevel(claim *term) bool {
	return newWordNormalizer().holds(claim, 64)
}

func (n *wordNormalizer) holds(t *term, depth int) bool {
	if t == nil || depth == 0 {
		return false
	}
	t = stripLowMask(t, 1)
	switch {
	case t.kind == termConst:
		return t.value&1 == 1
	case t.kind == termBinary && t.op == "and":
		return n.holds(t.left, depth-1) && n.holds(t.right, depth-1)
	case t.kind == termCmp && (t.op == "eq" || t.op == "ne"):
		// A comparison compares at its left operand's width
		// (mapMemo.eval, conditionHolds).
		w := t.left.width
		if w <= 0 || w > 64 {
			return false
		}
		l, r := n.form(t.left, w), n.form(t.right, w)
		if t.op == "eq" {
			return l.equal(r)
		}
		difference := l.combine(r, true)
		return difference.isConstant() && difference.constant() != 0
	}
	return false
}

// WordLevelDecision decides a theorem by its normal forms alone, before
// any diagram or solver process: proven when the Go lowering's claim holds
// word-level (holdsWordLevel) and the body records no trap obligation that
// is not constantly false. False leaves the theorem to the bit level,
// which a word-level proof would only have spared: the forms never
// refute.
func WordLevelDecision(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, guards map[string]Guard, decls Declarations) (Decision, bool) {
	lowered, undecided := lowerTheorem(sig, functions, guards, decls)
	if undecided != nil {
		return Decision{}, false
	}
	for _, trap := range lowered.traps {
		if trap.kind != termConst || trap.value != 0 {
			return Decision{}, false
		}
	}
	if !holdsWordLevel(lowered.claim) {
		return Decision{}, false
	}
	return Decision{Kind: DecisionProven, Message: "by word-level normalization (both sides reduce to one polynomial modulo 2^w)"}, true
}
