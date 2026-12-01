package asm

import "fmt"

// controlSkeleton rewrites a lowered theorem over the outcomes of its data
// comparisons: every comparison with an operand that carries a parameter's
// value (other than through a condition) becomes a fresh one-bit
// parameter, and the rest of the terms are rebuilt over them. What is left
// is the theorem's control: loop counters, indices and results chosen
// among constants by those outcomes. A claim that holds over the skeleton,
// with trap obligations that cannot fire there, holds for every input,
// since each comparison's real outcome is one value of its fresh parameter
// (the same comparison term, one parameter). A failure there says nothing,
// so only a proof is taken from it. A binary search exits within its
// iterations whatever its comparisons say, and its result is one of its
// midpoints: the skeleton decides both in a few hundred nodes where the
// concrete diagram over the array's bits exceeds the budget.
//
// Nil when no comparison is abstracted, or the theorem has the NaN leaves
// of floating-point operations (left to the concrete decision).
func controlSkeleton(lowered *loweredTheorem) *loweredTheorem {
	if lowered.nans != nil && lowered.nans.count > 0 {
		return nil
	}
	carries := map[*term]bool{}
	var carry func(t *term) bool
	carry = func(t *term) bool {
		if t == nil {
			return false
		}
		if c, seen := carries[t]; seen {
			return c
		}
		var c bool
		switch t.kind {
		case termParam:
			c = true
		case termConst, termCmp:
			// A comparison's value is an outcome, not data.
		case termBinary:
			c = carry(t.left) || carry(t.right)
		case termIte:
			c = carry(t.left) || carry(t.right)
		default:
			c = true // a span element, a float operation, an application
		}
		carries[t] = c
		return c
	}
	var names []string
	widths := map[string]int{}
	for name, width := range lowered.widths {
		widths[name] = width
	}
	// Structurally equal comparisons are one outcome: the lowering builds
	// a comparison anew where it reads it again (a condition and the merge
	// it guards), and two parameters for one comparison would lose that
	// they agree.
	type termKey struct {
		kind            termKind
		op, name, args  string
		value           uint64
		width, declared int
		left, right, c  int
	}
	ids := map[*term]int{}
	interned := map[termKey]int{}
	var id func(t *term) int
	id = func(t *term) int {
		if t == nil {
			return 0
		}
		if n, seen := ids[t]; seen {
			return n
		}
		key := termKey{kind: t.kind, op: t.op, name: t.name, value: t.value, width: t.width, declared: t.declared, left: id(t.left), right: id(t.right), c: id(t.cond)}
		for _, arg := range t.args {
			key.args += fmt.Sprintf("%d,", id(arg))
		}
		n, known := interned[key]
		if !known {
			n = len(interned) + 1
			interned[key] = n
		}
		ids[t] = n
		return n
	}
	outcomes := map[int]*term{}
	memo := map[*term]*term{}
	var rewrite func(t *term) *term
	rewrite = func(t *term) *term {
		if t == nil {
			return nil
		}
		if r, done := memo[t]; done {
			return r
		}
		r := t
		switch t.kind {
		case termCmp:
			if carry(t.left) || carry(t.right) {
				outcome, known := outcomes[id(t)]
				if !known {
					name := fmt.Sprintf("outcome@%d", len(names))
					names = append(names, name)
					widths[name] = 1
					outcome = paramTerm(name, 1)
					outcomes[id(t)] = outcome
				}
				r = outcome
				if t.width > 1 {
					r = extendTerm(r, 1, t.width, false)
				}
			} else {
				r = cmpTerm(t.op, rewrite(t.left), rewrite(t.right))
			}
		case termIte:
			r = iteTerm(rewrite(t.cond), rewrite(t.left), rewrite(t.right))
		case termBinary:
			if t.right != nil {
				r = binaryTerm(t.op, rewrite(t.left), rewrite(t.right))
			}
		}
		memo[t] = r
		return r
	}
	claim := rewrite(lowered.claim)
	traps := make([]*term, len(lowered.traps))
	for i, trap := range lowered.traps {
		traps[i] = rewrite(trap)
	}
	if len(names) == 0 {
		return nil
	}
	return &loweredTheorem{
		claim:   claim,
		traps:   traps,
		names:   append(append([]string{}, lowered.names...), names...),
		widths:  widths,
		formats: lowered.formats,
	}
}
