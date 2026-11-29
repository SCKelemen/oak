package asm

// positiveTrapCases distributes the low bit of a trap predicate into
// disjunctions of conjunctions. The empty set is false. An empty conjunction
// is true. Limits bound formula traversal and expansion independently.
func positiveTrapCases(root *term) ([][]*term, bool) {
	const maxTerms = 512
	const maxCases = 32
	const maxAtoms = 96
	work := 0
	var visit func(*term) ([][]*term, bool)
	visit = func(t *term) ([][]*term, bool) {
		work++
		if work > maxTerms {
			return nil, false
		}
		if t.kind == termConst {
			if t.value&1 == 0 {
				return nil, true
			}
			return [][]*term{nil}, true
		}
		if t.kind != termBinary || (t.op != "and" && t.op != "or") {
			return [][]*term{{t}}, true
		}
		left, ok := visit(t.left)
		if !ok {
			return nil, false
		}
		right, ok := visit(t.right)
		if !ok {
			return nil, false
		}
		if t.op == "or" {
			if len(left)+len(right) > maxCases {
				return nil, false
			}
			return append(left, right...), true
		}
		if len(left)*len(right) > maxCases {
			return nil, false
		}
		product := make([][]*term, 0, len(left)*len(right))
		for _, l := range left {
			for _, r := range right {
				if len(l)+len(r) > maxAtoms {
					return nil, false
				}
				row := make([]*term, 0, len(l)+len(r))
				row = append(row, l...)
				product = append(product, append(row, r...))
			}
		}
		return product, true
	}
	return visit(root)
}

// A callee groups its possible traps under one call guard. The source
// may attach that same guard to each trapping operation separately. Under
// the entry facts every feasible machine case must entail at least one
// source case (Oak.TrapDomainAdmission.guard_coverage). Unmatched atoms
// must be proven equal at bit zero before they count as the same fact.
func guardedTrapsImply(premise, machine, oak *term, implies func(*term, *term, *term) (bool, bool)) bool {
	if machine.kind == termConst && machine.value&1 == 0 {
		return true
	}
	canonicalTerms, boolean := newCanonicalTable(), map[*term]bool{}
	normalize := func(t *term) *term { return respell(canonicalMemo(truncate(t, 1), canonicalTerms, boolean)) }
	entry := conjunctsOf(normalize(premise))
	// Settling already-reached guards before distribution avoids expanding
	// the parent's path again for each nested call.
	entryFacts := newTrapFacts(entry)
	cases := func(t *term) ([][]*term, bool) {
		return positiveTrapCases(normalize(entryFacts.settle(normalize(t))))
	}
	from, ok := cases(machine)
	if !ok {
		return false
	}
	to, ok := cases(oak)
	if !ok {
		return false
	}
	one := constTerm(1, 1)
	compared := make(map[[2]*term]bool)
	matches := func(fact, target *term) bool {
		if fact.kind != target.kind || fact.op != target.op {
			return false
		}
		pair := [2]*term{fact, target}
		if result, seen := compared[pair]; seen {
			return result
		}
		// Preserve the fallback's budget on unrelated large formulas.
		if len(compared) >= 64 {
			return false
		}
		equal, decided := implies(one, truncate(fact, 1), truncate(target, 1))
		compared[pair] = decided && equal
		return compared[pair]
	}
	for _, row := range from {
		facts := append(append([]*term{}, entry...), row...)
		known := newTrapFacts(facts)
		if known.contradictory() {
			continue
		}
		var candidates [][]*term
		for _, source := range to {
			var missing []*term
			for _, atom := range source {
				if !known.onPath(atom) {
					missing = append(missing, atom)
				}
			}
			if len(missing) == 0 {
				candidates = [][]*term{nil}
				break
			}
			if len(missing) <= 2 {
				candidates = append(candidates, missing)
			}
		}
		covered := false
		for _, missing := range candidates {
			covered = true
			for _, target := range missing {
				match := false
				for _, fact := range row {
					if matches(fact, target) {
						match = true
						break
					}
				}
				if !match {
					covered = false
					break
				}
			}
			if covered {
				break
			}
		}
		if !covered {
			return false
		}
	}
	return true
}
