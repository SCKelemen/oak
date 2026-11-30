package asm

import (
	"fmt"
	"os"
	"strings"
)

// Read abstraction (docs/spec/94-assembler.md §9 "Loop invariants", "Reads
// as unknowns").
//
// A loop proof's implication often turns on what a comparison of two
// element reads decides and not on which elements were read: a binary
// search's step `k == target ? a : (k < target ? m + 1 : a)` against the
// machine's `k >= target ? a : m + 1`, with `k` the one read `keys[(lo -
// 1) * 512 + m]` on both sides. The diagrams nevertheless build the read's
// index — the decider tells reads apart by their index bits — and an index
// that adds a shifted word to another (`(lo - 1) << 9` to `a + (b - a) / 2`)
// has no small diagram under any of the orders tried: the adder carries
// nine bits of one operand past every bit of the other.
//
// abstractReads replaces every element read by an unknown of the read's
// width, one unknown for each (span, width, index term), the index compared
// structurally. The implication over the unknowns is a generalization of
// the implication over the reads: every valuation of the original's
// parameters and memory gives a valuation of the abstraction's (each
// unknown takes the value its read has), so an abstraction that holds for
// every valuation holds for those. Two reads of structurally different
// indices get two unknowns, which only weakens what is known (they may be
// one element); two reads share an unknown only when they are one term.
// The rule therefore proves and never refutes: an abstraction that does
// not hold says nothing about the original, which then goes to the
// diagrams as before.
//
// A read beneath a quantifier may mention the bound parameter and has no
// single value, so terms with quantifiers are left alone.
//
// The rule is tried on small sides only (smallSides, the bound of the
// premise-free shortcut): in the standard library's string functions every
// attempt that proved but two had sides within it, and every attempt that
// ran to its bound undecided — half an implication's nodes for nothing —
// had sides well past it.

// readUnknownPrefix names the unknowns standing for element reads.
const readUnknownPrefix = "read#"

// readAbstraction is the result of abstractReads.
type readAbstraction struct {
	terms  []*term        // the given terms over the unknowns, in order
	widths map[string]int // each unknown's width
}

// abstractReads rewrites the terms with every element read replaced by an
// unknown. ok is false when the rule does not apply: no read to abstract,
// a quantifier, a read wider than a word, or a parameter already spelled
// like an unknown.
func abstractReads(terms ...*term) (out readAbstraction, ok bool) {
	type read struct {
		span    string
		width   int
		index   *term
		unknown *term
	}
	var reads []read
	refused := false
	memo := map[*term]*term{}
	var rewrite func(t *term) *term
	rewrite = func(t *term) *term {
		if t == nil || refused {
			return t
		}
		if done, seen := memo[t]; seen {
			return done
		}
		var result *term
		switch t.kind {
		case termConst:
			result = t
		case termParam:
			if strings.HasPrefix(t.name, readUnknownPrefix) {
				refused = true
			}
			result = t
		case termQuant:
			refused = true
			result = t
		case termSelect:
			if t.width < 1 || t.width > 64 || t.left == nil {
				refused = true
				result = t
				break
			}
			for _, known := range reads {
				if known.span == t.name && known.width == t.width && equalTerms(known.index, t.left) {
					result = known.unknown
					break
				}
			}
			if result == nil {
				unknown := paramTerm(fmt.Sprintf("%s%d", readUnknownPrefix, len(reads)), t.width)
				reads = append(reads, read{span: t.name, width: t.width, index: t.left, unknown: unknown})
				result = unknown
			}
		case termApply:
			args, changed := rewriteTermArgs(t.args, rewrite)
			if changed {
				result = applyTerm(t.name, t.width, args...)
			} else {
				result = t
			}
		default:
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
	out.terms = make([]*term, len(terms))
	for i, t := range terms {
		out.terms[i] = rewrite(t)
	}
	if refused || len(reads) == 0 {
		return readAbstraction{}, false
	}
	out.widths = make(map[string]int, len(reads))
	for _, r := range reads {
		out.widths[r.unknown.name] = r.width
	}
	return out, true
}

// readAbstractionNodeBudget is one loop proof's allowance for its attempts
// with reads as unknowns, in diagram nodes: two implications' worth. The
// attempts spend from it and never from the proof's own nodes or calls,
// so an implication the rule does not prove is decided afterwards under
// exactly the budget it would have had without the rule, and the diagrams
// a proof builds grow by at most this allowance.
const readAbstractionNodeBudget = 2 * loopDecisionNodeBudget

// readAllowance is the proof's allowance for the read abstraction: nil for
// a budget that is not a loop proof's, and otherwise the one meter the
// proof's budget and the shortcuts under it share.
func (budget *nodeBudget) readAllowance() *int {
	if budget == nil || !budget.loop {
		return nil
	}
	if budget.reads == nil {
		allowance := readAbstractionNodeBudget
		budget.reads = &allowance
	}
	return budget.reads
}

// impliesEqualReadsAbstracted tries premise → (a = b) with the element
// reads as unknowns, for a loop proof's implication over small sides. It
// answers only a proof: holds is true when the abstraction holds, and
// false means "not shown this way".
// An attempt is bounded like a shortcut (optimisticNodeBudget) and by
// what is left of the proof's allowance for the rule, which it is charged
// to (readAbstractionNodeBudget); the proof's nodes and calls are left as
// they were, whatever the attempt comes to.
func impliesEqualReadsAbstracted(premise, a, b *term, widthOf func(string) int, budget *nodeBudget, depth int) (holds bool) {
	allowance := budget.readAllowance()
	if allowance == nil || *allowance <= 0 || verifyOff("reads") {
		return false
	}
	if termSize(a, map[*term]int{})+termSize(b, map[*term]int{}) > smallSides {
		return false
	}
	abstracted, ok := abstractReads(premise, a, b)
	if !ok {
		return false
	}
	widths := func(name string) int {
		if w, isUnknown := abstracted.widths[name]; isUnknown {
			return w
		}
		return widthOf(name)
	}
	limit := optimisticNodeBudget
	if limit > *allowance {
		limit = *allowance
	}
	if budget.decided == nil {
		budget.decided = map[decisionKey]decisionResult{}
	}
	attempt := &nodeBudget{remaining: limit, calls: budget.calls, decided: budget.decided, loop: true, optimistic: true, reads: allowance}
	proven, decided := impliesEqualDepth(abstracted.terms[0], abstracted.terms[1], abstracted.terms[2], widths, attempt, depth)
	*allowance -= limit - attempt.remaining
	if os.Getenv("OAK_VERIFY_TRACE") != "" {
		fmt.Fprintf(os.Stderr, "verify: reads as unknowns (%d of them): holds=%v decided=%v, %d of %d nodes, %d of the rule's allowance left; sides %d term nodes, premise %d\n", len(abstracted.widths), proven, decided, limit-attempt.remaining, limit, *allowance, termSize(a, map[*term]int{})+termSize(b, map[*term]int{}), termSize(premise, map[*term]int{}))
	}
	return decided && proven
}
