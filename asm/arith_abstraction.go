package asm

import "fmt"

// Arithmetic abstraction for the converse trap-domain obligation
// (docs/spec/94-assembler.md §8, "Two-way trap-domain admission", "Bounds
// through division and scaling").
//
// A bound the typechecker proves through a quotient is not a bit-level
// fact the diagrams reach. `mid = lo + (hi - lo) / 3` stays below `hi`
// because a quotient by three is below its dividend; `keys[mid * 512]` is
// in range under `mid < len(keys) / 512` because a number below a quotient,
// scaled back, is below the dividend. The diagrams do not model `udiv` at
// all (asm/blast.go), and a comparison of a word with another shifted nine
// bits has no small diagram under any variable order: the adder carries
// nine bits of one operand past every bit of the other.
//
// abstractArithmetic replaces every unsigned quotient by a constant — a
// `udiv`, or a logical right shift by a constant, which is the quotient by
// a power of two — and every scaling by the same constant of a quotient
// that occurs (a multiplication, or a left shift) by an unknown of its
// width, and conjoins what unsigned division gives about each unknown.
// Every fact is a theorem of unsigned arithmetic at the term's width w,
// for a quotient q = floor(a / c) with c >= 1
// (Oak.TrapDomainAdmission.quotient_le, quotient_lt, remainder_lt,
// quotient_bound, scaled_below_quotient, scaled_at_most_quotient):
//
//	q <= a
//	c >= 2 and a != 0  implies  q < a
//	a - q*c < c                       (the remainder; q*c does not wrap)
//	q <= floor((2^w - 1) / c)
//	x <  q  implies  x*c <  a         (x*c does not wrap)
//	x <= q  implies  x*c <= a
//
// and for a `udiv` by a divisor b that is not a constant, `b != 0 implies
// q <= a`, with AArch64's `b == 0 implies q == 0`.
//
// The implication over the unknowns is a generalization of the original:
// every valuation of the original's parameters extends to the unknowns by
// giving each the value its term has, and that extension satisfies the
// facts because they are theorems. So an abstraction that holds for every
// valuation satisfying the facts holds for the original. It proves and
// never refutes: an abstraction that fails says nothing.
//
// Terms under a quantifier are left alone (the quotient may mention the
// bound parameter).

const (
	quotientUnknownPrefix = "quot#"
	scaledUnknownPrefix   = "scaled#"
)

type arithAbstraction struct {
	terms []*term // the given terms over the unknowns, in order
	facts *term   // the theorems about the unknowns, a conjunction
	// remainders are the remainder theorems `a - q*c < c`, kept apart: each
	// sets a quotient scaled back against its dividend, the comparison of
	// misaligned words the abstraction exists to avoid, so they are
	// assumed only when the other facts do not decide.
	remainders *term
	widths     map[string]int // each unknown's width
}

type quotientNode struct {
	node     *term
	dividend *term
	divisor  *term  // the divisor term of a udiv; nil for a shift
	constant uint64 // the divisor when it is a constant, else 0
	unknown  *term
}

type scaledNode struct {
	node     *term
	operand  *term
	constant uint64
	unknown  *term
}

// quotientOf reads an unsigned quotient: udiv(a, b), or a logical right
// shift by a constant below the width.
func quotientOf(t *term) (dividend, divisor *term, constant uint64, ok bool) {
	if t == nil || t.width < 1 || t.width > 64 || t.left == nil || t.right == nil {
		return nil, nil, 0, false
	}
	switch {
	case t.kind == termFloat && (t.op == "udiv" || t.op == "rv.udiv") && t.cond == nil && t.left.width == t.width && t.right.width == t.width:
		if t.right.kind == termConst {
			c := t.right.value & mask(t.width)
			if c == 0 {
				return nil, nil, 0, false
			}
			return t.left, t.right, c, true
		}
		return t.left, t.right, 0, true
	case t.kind == termBinary && t.op == "shr" && t.right.kind == termConst && t.left.width == t.width:
		k := t.right.value
		if k == 0 || k >= uint64(t.width) {
			return nil, nil, 0, false
		}
		return t.left, nil, uint64(1) << k, true
	}
	return nil, nil, 0, false
}

// scalingOf reads a scaling by a constant: a multiplication by one, or a
// left shift by a constant below the width.
func scalingOf(t *term) (operand *term, constant uint64, ok bool) {
	if t == nil || t.kind != termBinary || t.width < 1 || t.width > 64 || t.left == nil || t.right == nil {
		return nil, 0, false
	}
	switch t.op {
	case "shl":
		if t.right.kind != termConst || t.left.width != t.width {
			return nil, 0, false
		}
		k := t.right.value
		if k == 0 || k >= uint64(t.width) {
			return nil, 0, false
		}
		return t.left, uint64(1) << k, true
	case "mul":
		if t.left.width != t.width || t.right.width != t.width {
			return nil, 0, false
		}
		if t.right.kind == termConst && t.left.kind != termConst {
			if c := t.right.value & mask(t.width); c >= 2 {
				return t.left, c, true
			}
		}
		if t.left.kind == termConst && t.right.kind != termConst {
			if c := t.left.value & mask(t.width); c >= 2 {
				return t.right, c, true
			}
		}
	}
	return nil, 0, false
}

// abstractArithmetic rewrites the terms with their quotients, and the
// scalings that undo one of them, as unknowns. ok is false when there is
// no quotient, a quantifier, or a parameter already spelled like an
// unknown.
func abstractArithmetic(terms ...*term) (out arithAbstraction, ok bool) {
	var quotients []*quotientNode
	var scalings []*scaledNode
	refused := false
	seen := map[*term]bool{}
	var collect func(t *term)
	collect = func(t *term) {
		if t == nil || refused || seen[t] {
			return
		}
		seen[t] = true
		switch t.kind {
		case termQuant:
			refused = true
			return
		case termParam:
			if len(t.name) > 0 && (hasPrefix(t.name, quotientUnknownPrefix) || hasPrefix(t.name, scaledUnknownPrefix)) {
				refused = true
			}
			return
		}
		if dividend, divisor, constant, isQuotient := quotientOf(t); isQuotient {
			known := false
			for _, q := range quotients {
				if equalTerms(q.node, t) {
					known = true
					break
				}
			}
			if !known {
				quotients = append(quotients, &quotientNode{node: t, dividend: dividend, divisor: divisor, constant: constant})
			}
		}
		if operand, constant, isScaling := scalingOf(t); isScaling {
			known := false
			for _, s := range scalings {
				if equalTerms(s.node, t) {
					known = true
					break
				}
			}
			if !known {
				scalings = append(scalings, &scaledNode{node: t, operand: operand, constant: constant})
			}
		}
		collect(t.left)
		collect(t.right)
		collect(t.cond)
		for _, arg := range t.args {
			collect(arg)
		}
	}
	for _, t := range terms {
		collect(t)
	}
	if refused || len(quotients) == 0 || len(quotients) > 32 || len(scalings) > 64 {
		return arithAbstraction{}, false
	}
	out.widths = map[string]int{}
	for i, q := range quotients {
		name := fmt.Sprintf("%s%d.%d", quotientUnknownPrefix, q.node.width, i)
		q.unknown = paramTerm(name, q.node.width)
		out.widths[name] = q.node.width
	}
	// A scaling is abstracted only where it undoes a quotient that occurs:
	// the same constant at the same width. Any other keeps its arithmetic.
	type pairing struct {
		scaled   *scaledNode
		quotient *quotientNode
	}
	var pairs []pairing
	for _, s := range scalings {
		for _, q := range quotients {
			if q.constant != 0 && q.constant == s.constant && q.node.width == s.node.width {
				if s.unknown == nil {
					name := fmt.Sprintf("%s%d.%d", scaledUnknownPrefix, s.node.width, len(pairs))
					s.unknown = paramTerm(name, s.node.width)
					out.widths[name] = s.node.width
				}
				pairs = append(pairs, pairing{scaled: s, quotient: q})
			}
		}
	}
	memo := map[*term]*term{}
	var rewrite func(t *term) *term
	rewrite = func(t *term) *term {
		if t == nil {
			return nil
		}
		if done, known := memo[t]; known {
			return done
		}
		var result *term
		switch t.kind {
		case termConst, termParam:
			result = t
		case termApply:
			args, changed := rewriteTermArgs(t.args, rewrite)
			if changed {
				result = applyTerm(t.name, t.width, args...)
			} else {
				result = t
			}
		default:
			for _, q := range quotients {
				if q.node == t || equalTerms(q.node, t) {
					result = q.unknown
					break
				}
			}
			if result == nil {
				for _, s := range scalings {
					if s.unknown != nil && (s.node == t || equalTerms(s.node, t)) {
						result = s.unknown
						break
					}
				}
			}
			if result != nil {
				break
			}
			left, right, cond := rewrite(t.left), rewrite(t.right), rewrite(t.cond)
			if left == t.left && right == t.right && cond == t.cond {
				result = t
			} else {
				copied := t.copyForRewrite()
				copied.left, copied.right, copied.cond = left, right, cond
				result = &copied
			}
		}
		memo[t] = result
		return result
	}
	one := constTerm(1, 1)
	implies := func(a, b *term) *term { return binaryTerm("or", notTerm(truncate(a, 1)), truncate(b, 1)) }
	facts, remainders := one, one
	add := func(fact *term) { facts = binaryTerm("and", facts, truncate(fact, 1)) }
	for _, q := range quotients {
		w := q.node.width
		a := rewrite(q.dividend)
		zero := constTerm(0, w)
		if q.constant == 0 {
			// A divisor that is not a constant: the quotient is at most the
			// dividend where the divisor is not zero, and AArch64's udiv
			// yields zero where it is.
			b := rewrite(q.divisor)
			add(implies(cmpTerm("ne", b, zero), cmpTerm("ls", q.unknown, a)))
			if q.node.op == "udiv" {
				add(implies(cmpTerm("eq", b, zero), cmpTerm("eq", q.unknown, zero)))
			}
			continue
		}
		c := constTerm(q.constant, w)
		add(cmpTerm("ls", q.unknown, a))
		if q.constant >= 2 {
			add(implies(cmpTerm("ne", a, zero), cmpTerm("lo", q.unknown, a)))
		}
		remainders = binaryTerm("and", remainders, truncate(cmpTerm("lo", binaryTerm("sub", a, binaryTerm("mul", q.unknown, c)), c), 1))
		add(cmpTerm("ls", q.unknown, constTerm(mask(w)/q.constant, w)))
	}
	for _, p := range pairs {
		x := rewrite(p.scaled.operand)
		a := rewrite(p.quotient.dividend)
		add(implies(cmpTerm("lo", x, p.quotient.unknown), cmpTerm("lo", p.scaled.unknown, a)))
		add(implies(cmpTerm("ls", x, p.quotient.unknown), cmpTerm("ls", p.scaled.unknown, a)))
	}
	out.terms = make([]*term, len(terms))
	for i, t := range terms {
		out.terms[i] = rewrite(t)
	}
	out.facts, out.remainders = facts, remainders
	return out, true
}

func hasPrefix(s, prefix string) bool { return len(s) >= len(prefix) && s[:len(prefix)] == prefix }
