package asm

import "strconv"

// A common subexpression on the two sides can be universally quantified.
// Every original valuation extends to the fresh parameters by assigning
// them the expressions' actual values. Failure under this stronger claim
// leaves the original obligation undecided.
func decideAbstractingShared(premise, left, right *term, widthOf func(string) int, implication bool) bool {
	const minSize = 12
	if _, large := dagNodes(128, left, right); !large {
		return false
	}
	table, boolean := newCanonicalTable(), map[*term]bool{}
	norm := func(t *term) *term { return respell(canonicalMemo(t, table, boolean)) }
	premise, left, right = norm(premise), norm(left), norm(right)
	ids := newTrapFacts(nil)
	occur := make(map[int]uint8)
	names := map[string]bool{}
	var collect func(*term, uint8)
	collect = func(t *term, side uint8) {
		if t == nil {
			return
		}
		id := ids.id(t)
		if occur[id]&side != 0 {
			return
		}
		occur[id] |= side
		if t.kind == termParam {
			names[t.name] = true
		}
		collect(t.left, side)
		collect(t.right, side)
		collect(t.cond, side)
		for _, arg := range t.args {
			collect(arg, side)
		}
	}
	collect(left, 1)
	collect(right, 2)
	collect(premise, 4)
	sizes := map[*term]int{}
	memo := map[*term]*term{}
	fresh := map[int]*term{}
	widths := map[string]int{}
	next := 0
	var rewrite func(*term) *term
	rewrite = func(t *term) *term {
		if t == nil {
			return nil
		}
		if out, ok := memo[t]; ok {
			return out
		}
		if t.kind == termQuant {
			return t
		}
		id := ids.id(t)
		if occur[id]&3 == 3 && termSize(t, sizes) >= minSize {
			out := fresh[id]
			if out == nil {
				name := ""
				for name == "" || names[name] {
					next++
					name = "guard#" + strconv.Itoa(next)
				}
				widths[name] = t.width
				out = paramTerm(name, t.width)
				fresh[id] = out
			}
			memo[t] = out
			return out
		}
		copy := t.copyForRewrite()
		copy.left, copy.right, copy.cond = rewrite(t.left), rewrite(t.right), rewrite(t.cond)
		args, changed := rewriteTermArgs(t.args, rewrite)
		if changed {
			copy.args = args
		}
		if !changed && copy.left == t.left && copy.right == t.right && copy.cond == t.cond {
			memo[t] = t
			return t
		}
		memo[t] = &copy
		return &copy
	}
	premise, left, right = rewrite(premise), rewrite(left), rewrite(right)
	if len(fresh) == 0 {
		return false
	}
	lookup := func(name string) int {
		if w, ok := widths[name]; ok {
			return w
		}
		return widthOf(name)
	}
	// Equal domains are a sufficient cover. The symmetric query often
	// reduces to the same guard on each side before either implication
	// spends its budget on unrelated disjuncts.
	hold, decided := impliesEqualWithin(premise, left, right, lookup, &nodeBudget{remaining: blastNodeBudget, loop: true})
	if hold && decided {
		return true
	}
	if !implication {
		return false
	}
	hold, decided = impliesEqualWithin(conjoin(premise, left), right, constTerm(1, 1), lookup, &nodeBudget{remaining: blastNodeBudget, loop: true})
	return hold && decided
}
