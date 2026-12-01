package asm

import "sync/atomic"

// The trap-domain decisions of a scope with many trapping ends
// (docs/spec/94-assembler.md §8, "Trap-domain decision cost").
//
// decideLoopTrapDomains decides a scope's obligation one machine end, or
// one source trap, at a time. Each such decision spells its path and the
// whole other side again (sourceTrapProof.onPath, guardChainCovers,
// coveredByCases), so a scope with n ends over terms of m nodes costs n
// times m, and the ends' paths share their terms: the prover's le_init
// holds 1053 trapping ends over 124 thousand nodes after its three fill
// loops, the summaries of the calls that follow them, and did not finish.
//
// Two things bound that work. trapsCoveredBySpelling decides a whole scope
// in one spelling of each side, and trapWork is a deterministic allowance
// for the decisions made one end at a time, which fails closed.

// trapWork counts the term nodes handed to the decisions of one
// decideLoopTrapDomains call past the spelling: a scope's two sides for
// each decision of the whole scope, and a path and the other side for each
// decision of one end or one source trap. The count is of distinct
// DAG nodes, so it does not depend on scheduling, on wall-clock time, or
// on the order a map is read in. A nil *trapWork is unlimited.
type trapWork struct {
	limit, spent int
	exhausted    bool
}

// trapWorkLimit is the allowance of one decideLoopTrapDomains call, in
// term nodes. Past it, nothing more is decided: the obligation is reported
// not proven, so the verdict is evidence (never proof, never a mismatch).
// A variable only so that a test can lower it.
var trapWorkLimit = 1 << 22

// trapWorkSpent is the term nodes charged by every decideLoopTrapDomains
// call so far: what a test reads to hold a body to the spelling alone.
var trapWorkSpent atomic.Int64

// charge spends the distinct nodes of the terms and reports whether the
// allowance still stands. Once it is exhausted every charge fails.
func (w *trapWork) charge(terms ...*term) bool {
	if w == nil {
		return true
	}
	if w.exhausted {
		return false
	}
	// One node past what is left is enough to know.
	n, _ := dagNodes(w.limit-w.spent, terms...)
	return w.chargeNodes(n)
}

func (w *trapWork) chargeNodes(n int) bool {
	if w == nil {
		return true
	}
	if w.exhausted {
		return false
	}
	w.spent += n
	if w.spent > w.limit {
		w.exhausted = true
		return false
	}
	return true
}

// spelledTrap is one disjunct of a trap condition in the common spelling:
// its conjuncts and their predicates (trapFacts.predicate, in an interner
// shared by both sides of the obligation).
type spelledTrap struct {
	parts []*term
	ids   []int
}

// spelledTrapParts is the flat list of a trap condition's disjuncts in the
// spelling given, each as its non-constant conjuncts. A disjunct that is
// one disjunction (`(a or b) and 1`, a callee's projected ends) is its
// disjuncts; a disjunct with a false conjunct holds nowhere and is left
// out. Every step is an identity of Boolean algebra, so the disjunction of
// the conjunctions returned is the term.
func spelledTrapParts(t *term, interner *trapFacts) []spelledTrap {
	var out []spelledTrap
	seen := map[*term]bool{}
	var walk func(t *term)
	walk = func(t *term) {
		for _, d := range disjunctsOf(t) {
			if seen[d] {
				continue // a repeated disjunct adds nothing to a disjunction
			}
			seen[d] = true
			var parts []*term
			never := false
			for _, c := range conjunctsOf(d) {
				if c.kind == termConst {
					if c.value&1 == 0 {
						never = true
						break
					}
					continue
				}
				parts = append(parts, c)
			}
			if never {
				continue
			}
			if len(parts) == 1 && parts[0] != d {
				// The conjunction of one term is that term.
				walk(parts[0])
				continue
			}
			trap := spelledTrap{parts: parts, ids: make([]int, len(parts))}
			for i, part := range parts {
				trap.ids[i] = interner.predicate(part)
			}
			out = append(out, trap)
		}
	}
	walk(t)
	return out
}

// trapsCoveredBySpelling decides `premise and from implies to` for two
// trap conditions by spelling alone: each side is spelled once (canonical,
// then respell: both are identities on every assignment), and every
// disjunct of `from` must hold, among its own conjuncts and the premise's,
// every conjunct of one disjunct of `to`, or hold a conjunct together with
// its negation. A conjunction that holds every conjunct of another implies
// it, and one that holds a fact and its negation holds nowhere, so a
// disjunction whose every disjunct is so covered implies `to`. It is the
// last step of sourceTrapProof.onPath (a source trap holds on a path when
// each of its conjuncts does) without the pruning before it, taken over
// the whole scope at once: the cost is the two sides' nodes and their
// conjuncts, where the decisions made one end at a time cost the other
// side's nodes for every end.
//
// With chain set, a conjunct of `to`'s disjunct may also be escaped as
// guardChainCovers reads a chain of machine guards: it is the exact
// negation of the last conjunct of another disjunct of `to` whose earlier
// conjuncts are this one's earlier conjuncts. By induction along the
// conjuncts, either that other disjunct holds or every conjunct so far
// does.
//
// It answers only a proof. Anything else is left to the other decisions.
func trapsCoveredBySpelling(premise, from, to *term, chain bool) bool {
	table, boolean := newCanonicalTable(), map[*term]bool{}
	spell := func(t *term) *term { return respell(canonicalMemo(truncate(t, 1), table, boolean)) }
	interner := newTrapFacts(nil)
	sources := spelledTrapParts(spell(from), interner)
	if len(sources) == 0 {
		return true // `from` holds nowhere
	}
	targets := spelledTrapParts(spell(to), interner)
	// A fact holds; a comparison's negation and a negation's operand are
	// refuted (newTrapFacts).
	note := func(holds, refuted map[int]bool, fact *term, id int) {
		holds[id] = true
		if fact.kind == termBinary && fact.op == "xor" && fact.right.kind == termConst && fact.right.value == 1 {
			refuted[interner.predicate(fact.left)] = true
		}
		if neg := negatedCmp(fact); neg != nil {
			refuted[interner.predicate(neg)] = true
		}
	}
	given, givenRefuted := map[int]bool{}, map[int]bool{}
	for _, fact := range conjunctsOf(spell(premise)) {
		if fact.kind == termConst {
			if fact.value&1 == 0 {
				return true // the premise holds nowhere
			}
			continue
		}
		note(given, givenRefuted, fact, interner.predicate(fact))
	}
	// required[k] is the conjuncts of target k that must hold on a path:
	// all of them, or with chain those no other target escapes.
	required := make([][]int, len(targets))
	if chain {
		// prefix[k][i] names the conjuncts before i of target k, so that
		// two targets with the same earlier conjuncts have the same name.
		type step struct{ prefix, id int }
		names := map[step]int{}
		prefixes := make([][]int, len(targets))
		lasts := map[int][]*term{} // by the name of the conjuncts before a target's last
		for k, target := range targets {
			prefixes[k] = make([]int, len(target.ids)+1)
			for i, id := range target.ids {
				key := step{prefixes[k][i], id}
				name, known := names[key]
				if !known {
					name = len(names) + 1
					names[key] = name
				}
				prefixes[k][i+1] = name
			}
			if n := len(target.parts); n > 0 {
				lasts[prefixes[k][n-1]] = append(lasts[prefixes[k][n-1]], target.parts[n-1])
			}
		}
		negates := func(a, b *term) bool {
			if a.kind == termBinary && a.op == "xor" && a.right.kind == termConst && a.right.value == 1 && interner.predicate(a.left) == interner.predicate(b) {
				return true
			}
			if b.kind == termBinary && b.op == "xor" && b.right.kind == termConst && b.right.value == 1 && interner.predicate(b.left) == interner.predicate(a) {
				return true
			}
			if neg := negatedCmp(a); neg != nil && interner.predicate(neg) == interner.predicate(b) {
				return true
			}
			return false
		}
		for k, target := range targets {
			for i, part := range target.parts {
				escaped := false
				for _, last := range lasts[prefixes[k][i]] {
					if negates(part, last) {
						escaped = true
						break
					}
				}
				if !escaped {
					required[k] = append(required[k], target.ids[i])
				}
			}
		}
	} else {
		for k, target := range targets {
			required[k] = target.ids
		}
	}
	// A target is looked up by its last required conjunct, which a path
	// covering it holds.
	byLast := map[int][]int{}
	for k, ids := range required {
		if len(ids) == 0 {
			return true // a target that holds everywhere
		}
		byLast[ids[len(ids)-1]] = append(byLast[ids[len(ids)-1]], k)
	}
	for _, source := range sources {
		holds, refuted := map[int]bool{}, map[int]bool{}
		for i, part := range source.parts {
			note(holds, refuted, part, source.ids[i])
		}
		on := func(id int) bool { return holds[id] || given[id] }
		covered := false
		for id := range refuted {
			if on(id) {
				covered = true // a fact and its negation: the path holds nowhere
				break
			}
		}
		for id := range givenRefuted {
			if covered {
				break
			}
			covered = holds[id]
		}
		// The candidates in the order of the source's own conjuncts, then
		// the premise's facts in the order of the targets.
		try := func(k int) bool {
			for _, id := range required[k] {
				if !on(id) {
					return false
				}
			}
			return true
		}
		for i := 0; i < len(source.ids) && !covered; i++ {
			for _, k := range byLast[source.ids[i]] {
				if try(k) {
					covered = true
					break
				}
			}
		}
		if !covered && len(given) != 0 {
			for k, ids := range required {
				if given[ids[len(ids)-1]] && try(k) {
					covered = true
					break
				}
			}
		}
		if !covered {
			return false
		}
	}
	return true
}
