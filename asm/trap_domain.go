package asm

import (
	"encoding/binary"
	"fmt"
	"os"
	"strings"

	"github.com/SCKelemen/oak/ast"
)

func trapOrFalse(trap *term) *term {
	if trap == nil {
		return constTerm(0, 1)
	}
	return truncate(trap, 1)
}

func disjoinTraps(traps []*term) *term {
	var result *term
	for _, trap := range traps {
		if result == nil {
			result = truncate(trap, 1)
		} else {
			result = binaryTerm("or", result, truncate(trap, 1))
		}
	}
	return result
}

// nil sink is used only for the frame-slot discovery probe, whose traps
// are collected afresh during the actual symbolic iteration.
func recordLoopTrap(sink **term, path, taken *term) {
	if sink == nil {
		return
	}
	trap := binaryTerm("and", truncate(path, 1), truncate(taken, 1))
	if *sink == nil {
		*sink = trap
	} else {
		*sink = binaryTerm("or", *sink, trap)
	}
}

// firstIterationTrap projects only a reached loop's first header/body to
// the surrounding source scope. Body predicates require source entry.
// A residual state of this loop or a nested loop is not an entry fact.
func firstIterationTrap(ev *loopEvent, lastLoop int) (*term, bool) {
	trap := binaryTerm("or", trapOrFalse(ev.headerTrap), binaryTerm("and", truncate(ev.cond, 1), trapOrFalse(ev.bodyTrap)))
	entry, known := ev.entryPredicate(trap)
	if !known {
		return nil, false
	}
	seen := map[*term]bool{}
	var closed func(*term) bool
	closed = func(t *term) bool {
		if t == nil || seen[t] {
			return true
		}
		seen[t] = true
		if t.kind == termParam || t.kind == termSelect {
			for k := ev.index; k <= lastLoop; k++ {
				prefix := fmt.Sprintf("loop%d", k)
				if strings.HasPrefix(t.name, prefix+".") || strings.HasPrefix(t.name, prefix+"[") {
					return false
				}
			}
		}
		for _, arg := range t.args {
			if !closed(arg) {
				return false
			}
		}
		return closed(t.cond) && closed(t.left) && closed(t.right)
	}
	if !closed(entry) {
		return nil, false
	}
	return entry, true
}

// omitProjectedTraps drops optional disjuncts from the source trap domain.
// Conjunctions, negations, and other atoms remain intact. Covering this
// subset is sufficient. A hoisted guard may still require the full domain.
func omitProjectedTraps(t *term, projected map[*term]bool, memo map[*term]*term) *term {
	if t == nil || projected[t] {
		return nil
	}
	if t.kind != termBinary || t.op != "or" {
		return t
	}
	if prior, seen := memo[t]; seen {
		return prior
	}
	l := omitProjectedTraps(t.left, projected, memo)
	r := omitProjectedTraps(t.right, projected, memo)
	out := t
	switch {
	case l == nil:
		out = r
	case r == nil:
		out = l
	case l != t.left || r != t.right:
		out = binaryTerm("or", l, r)
	}
	memo[t] = out
	return out
}

// decideLoopTrapDomains uses the selected coupling, but no machine path
// condition, no !machineTrap premise, and no loop exit premise. Its
// deliberately stronger source-only premises avoid circular admission.
func decideLoopTrapDomains(exec *pathExecutor, source *oakLowering, sigma map[string]*term, widthOf func(string) int, newImplies func() func(*term, *term, *term) (bool, bool)) (string, bool) {
	if !source.trapDomainTracked {
		return "source loop traps were not collected", false
	}
	// The only input-domain restriction here is well-typed source tags.
	domainSource := *source
	domainSource.machineTrap = nil
	typed := domainSource.domainCondition()
	if typed == nil {
		typed = constTerm(1, 1)
	}
	trace := os.Getenv("OAK_VERIFY_TRACE") != ""
	// smallTraps is the disjunction of a trap term's disjuncts of at most
	// smallTrapNodes nodes: implying it implies the whole, and a machine
	// end is usually one of them (`len(tables) < 16` against `16 >
	// len(tables)`), where one large source trap (a path through a nest of
	// loops, four million nodes in literals.oak's count) ran the diagram out.
	smallTraps := func(t *term) (*term, bool) {
		all := disjunctsOf(t)
		var out *term
		for _, d := range all {
			if termSize(d, map[*term]int{}) > smallTrapNodes {
				continue
			}
			if out == nil {
				out = d
			} else {
				out = binaryTerm("or", out, d)
			}
		}
		return out, out != nil && len(all) > 1
	}
	// The shared allowance decides the obligations as before; an end's
	// first try against the small source traps decides under an allowance
	// of its own, since those terms are small and the shared one may be
	// spent by a large source trap met earlier (a ninety-node end of
	// literals.oak's count came back undecided with nothing left).
	implies := newImplies()
	// One allowance for every decision made an end, or a source trap, at a
	// time (trapWork): past it the obligation in hand is not proven.
	work := &trapWork{limit: trapWorkLimit}
	defer func() {
		trapWorkSpent.Add(int64(work.spent))
		if work.spent != 0 && os.Getenv("OAK_VERIFY_TRACE_TRAP_WORK") != "" {
			fmt.Fprintf(os.Stderr, "verify loop trap domain: %d of %d term nodes of the work allowance spent (exhausted=%v)\n", work.spent, work.limit, work.exhausted)
		}
	}()
	check := func(premise, machineTrap, oakTrap *term) bool {
		if machineTrap == nil {
			return true
		}
		machine, oak := dropUnreachableTraps(trapOrFalse(substitute(machineTrap, sigma))), trapOrFalse(oakTrap)
		if machine.kind == termConst && machine.value&1 == 0 || equalTerms(machine, oak) || termsEquivalent(machine, oak, 1) {
			return true
		}
		// Every end at once, in one spelling of each side, before any
		// decision whose cost grows with the ends (trapsCoveredBySpelling).
		if trapsCoveredBySpelling(premise, machine, oak, false) {
			return true
		}
		covers := func(sourceTrap *term) bool {
			if !work.charge(premise, machine, sourceTrap) {
				return false
			}
			return equalTerms(machine, sourceTrap) || termsEquivalent(machine, sourceTrap, 1) || guardedTrapsImply(premise, machine, sourceTrap, newImplies()) ||
				decideAbstractingShared(premise, machine, sourceTrap, widthOf, true)
		}
		if len(source.projectedTraps) != 0 {
			direct := omitProjectedTraps(oak, source.projectedTraps, map[*term]*term{})
			if direct != nil && direct != oak {
				// The arithmetic bounds of a direct vector load are small.
				// A callee's projected first iteration can add thousands of
				// unrelated source terms to the same disjunction.
				if _, large := dagNodes(512, machine, direct); !large && work.charge(premise, machine, direct) {
					if holds, decided := newImplies()(premise, conjoin(machine, notTerm(direct)), constTerm(0, 1)); decided && holds {
						return true
					}
				}
				if covers(direct) {
					return true
				}
			}
		}
		if covers(oak) {
			return true
		}
		// A conditional choice of memory versions can occur inside a second
		// load's address. For each value of the selector, prove the source
		// trap on every trapping machine path under the original premise.
		if !work.charge(premise, machine, oak) {
			return false
		}
		if guard := loopMemoryReadGuard(machine); guard != nil && trapPathsUnderReadChoice(premise, machine, oak, guard) {
			return true
		}
		bad := binaryTerm("and", machine, notTerm(oak))
		if holds, decided := implies(premise, bad, constTerm(0, 1)); decided && holds {
			return true
		}
		// The whole disjunction of trapping ends against the whole
		// disjunction of source traps exceeds the diagrams around a walker
		// (map_page's fourteen ends); as verifyTrapDomain decides the
		// non-loop obligation, each machine end is decided on its own: the
		// end's path is a premise, under which the implication decider
		// settles the source traps' guards from the path's facts before
		// any diagram, and the claim is that some source trap holds there.
		proof := sourceTrapProof{source: oak, work: work}
		for k, end := range trapDisjuncts(bad) {
			if end.kind == termBinary && end.op == "and" {
				path := binaryTerm("and", premise, end.left)
				// The syntactic decision first: it costs a walk, where the
				// diagrams over a walker's end ran for minutes.
				if proof.onPath(path, 0) {
					continue
				}
				if !work.charge(path, oak) {
					return false
				}
				if small, some := smallTraps(oak); some {
					if holds, decided := newImplies()(path, small, constTerm(1, 1)); decided && holds {
						continue
					}
				}
				if holds, decided := implies(path, oak, constTerm(1, 1)); decided && holds {
					continue
				}
			}
			if !work.charge(premise, end) {
				return false
			}
			if holds, decided := implies(premise, end, constTerm(0, 1)); decided && holds {
				continue
			}
			if trace {
				fmt.Fprintf(os.Stderr, "verify loop trap domain: end %d undecided (end kind %d op %s; %d source traps); premise=%s machine=%s oak=%s\n", k, end.kind, end.op, len(source.traps), premise, machine, oak)
			}
			return false
		}
		return true
	}
	// covered is the other direction (docs/spec/94-assembler.md §8, "Two-way
	// trap-domain admission"): under the same source-only premise, every
	// source trap of the scope implies a machine trap of the scope. Each
	// source trap is its path and its condition, decided on its own as a
	// machine end is above: the trap's path is the premise under which some
	// machine end must hold. A source trap that holds nowhere under the
	// premise (a bound the loop condition or an earlier trap of the path
	// already establishes) is covered by no machine guard at all, which is
	// how a guard the body itself justifies is elided.
	// The converse decisions past the syntactic ones share one allowance,
	// as the first direction's do: a diagram left undecided costs its whole
	// budget, and a nest of loops holds hundreds of source traps
	// (literals.oak). A fresh allowance is spent only on terms small
	// enough to be decided within it.
	backImplies := newImplies()
	smallTerms := func(terms ...*term) bool {
		_, large := dagNodes(smallTrapNodes, terms...)
		return !large
	}
	// arithmetic decides premise -> (a = b) with the quotients and the
	// scalings that undo them as unknowns, under the theorems of unsigned
	// division about them (abstractArithmetic). It answers only a proof.
	arithmetic := func(premise, a, b *term) bool {
		abstracted, applies := abstractArithmetic(premise, a, b)
		if !applies {
			return false
		}
		for name, width := range abstracted.widths {
			source.fresh[name] = width
		}
		under := binaryTerm("and", truncate(abstracted.terms[0], 1), truncate(abstracted.facts, 1))
		for attempt := 0; attempt < 2; attempt++ {
			if attempt == 1 {
				if abstracted.remainders.kind == termConst {
					break
				}
				under = binaryTerm("and", under, truncate(abstracted.remainders, 1))
			}
			if !smallTerms(under, abstracted.terms[1], abstracted.terms[2]) {
				return false
			}
			holds, decided := newImplies()(under, abstracted.terms[1], abstracted.terms[2])
			if trace {
				fmt.Fprintf(os.Stderr, "verify loop trap domain: quotients as unknowns (%d of them, attempt %d): holds=%v decided=%v\n", len(abstracted.widths), attempt+1, holds, decided)
			}
			if holds && decided {
				return true
			}
		}
		return false
	}
	covered := func(premise, oakTrap, machineTrap *term) bool {
		oak := trapOrFalse(oakTrap)
		machine := dropUnreachableTraps(trapOrFalse(substitute(machineTrap, sigma)))
		if equalTerms(machine, oak) || termsEquivalent(machine, oak, 1) {
			return true
		}
		if len(source.projectedTraps) != 0 {
			// A first-iteration trap projected to the enclosing scope is
			// the inner loop's own trap said twice: that loop's obligations
			// cover it, and the machine need not hoist it.
			oak = trapOrFalse(omitProjectedTraps(oak, source.projectedTraps, map[*term]*term{}))
		}
		if oak.kind == termConst && oak.value&1 == 0 {
			return true
		}
		// Every source trap at once, in one spelling of each side, before
		// any decision whose cost grows with the traps.
		if trapsCoveredBySpelling(premise, oak, machine, true) {
			return true
		}
		proof := sourceTrapProof{source: machine, splitDisjunctions: true, work: work}
		never := machine.kind == termConst && machine.value&1 == 0
		// The implication deciders of the first direction, with the two
		// sides exchanged: each proves its second argument implies its
		// third under the premise, whichever side the arguments are.
		if !work.charge(premise, oak, machine) {
			return false
		}
		if !never && (guardedTrapsImply(premise, oak, machine, backImplies) || decideAbstractingShared(premise, oak, machine, widthOf, true)) {
			return true
		}
		for k, trap := range disjunctsOf(oak) {
			if trap.kind == termConst && trap.value&1 == 0 {
				continue
			}
			path := binaryTerm("and", premise, truncate(trap, 1))
			if lifted := liftTrapFacts(path); !never && (proof.onPath(lifted, 0) || work.charge(lifted, machine) && guardChainCovers(lifted, machine) || coveredByCases(lifted, machine, &proof, func(path *term) bool {
				holds, decided := newImplies()(constTerm(1, 1), truncate(path, 1), constTerm(0, 1))
				return decided && holds
			})) {
				continue
			}
			if !work.charge(path, machine) {
				return false
			}
			// A source trap that holds nowhere under the premise needs no
			// machine guard: decided without the machine's terms.
			if smallTerms(premise, trap) {
				if holds, decided := newImplies()(premise, truncate(trap, 1), constTerm(0, 1)); decided && holds {
					continue
				}
			}
			if arithmetic(premise, truncate(trap, 1), constTerm(0, 1)) {
				continue
			}
			if !never && smallTerms(path, machine) {
				if holds, decided := newImplies()(path, machine, constTerm(1, 1)); decided && holds {
					continue
				}
				if arithmetic(path, machine, constTerm(1, 1)) {
					continue
				}
			}
			// The machine's small ends alone, as the first direction tries
			// the small source traps: implying their disjunction implies the
			// whole, and the end that answers a source bound is usually one
			// of them (`len < 16 or 96 g > len - 16` for the Oak side's
			// `96 g + 16 > len`), where the whole condition of a nest's
			// scope is past the allowance.
			if !never && smallTerms(path) {
				if small, some := smallTraps(machine); some {
					if holds, decided := newImplies()(path, small, constTerm(1, 1)); decided && holds {
						continue
					}
				}
			}
			if !never && decideAbstractingShared(premise, truncate(trap, 1), machine, widthOf, true) {
				continue
			}
			if holds, decided := backImplies(premise, binaryTerm("and", truncate(trap, 1), notTerm(machine)), constTerm(0, 1)); decided && holds {
				continue
			}
			if trace {
				fmt.Fprintf(os.Stderr, "verify loop trap domain: source trap %d not covered; premise=%s oak=%s machine=%s\n", k, premise, trap, machine)
			}
			return false
		}
		return true
	}
	scopePremise := func(k int) *term {
		premise := typed
		for at := k; at >= 0; at = source.loops[at].parent - 1 {
			ev := source.loops[at]
			if ev.oakPath != nil {
				premise = binaryTerm("and", premise, truncate(ev.oakPath, 1))
			}
			if at != k {
				premise = binaryTerm("and", premise, truncate(ev.cond, 1))
			}
		}
		return premise
	}
	// An obligation left open after the allowance ran out says so: it was
	// not decided, which is neither a proof nor a difference.
	undecided := func(reason string) string {
		if work.exhausted {
			return fmt.Sprintf("%s (undecided: the trap-domain work allowance of %d term nodes was exhausted)", reason, work.limit)
		}
		return reason
	}
	// The first direction in every scope, then the converse in every scope.
	for k, machine := range exec.loops {
		oak := source.loops[k]
		premise := scopePremise(k)
		if !check(premise, machine.headerTrap, oak.headerTrap) {
			return undecided(fmt.Sprintf("loop %d header trap-domain obligation is not proven", k+1)), false
		}
		bodyPremise := binaryTerm("and", premise, truncate(oak.cond, 1))
		// A source header trap also prevents this iteration from returning.
		oakTrap := binaryTerm("or", trapOrFalse(oak.headerTrap), trapOrFalse(oak.bodyTrap))
		if !check(bodyPremise, machine.bodyTrap, oakTrap) {
			return undecided(fmt.Sprintf("loop %d body trap-domain obligation is not proven", k+1)), false
		}
	}
	rootTraps := disjoinTraps(source.traps)
	if !check(typed, exec.trap, rootTraps) {
		return undecided("root trap-domain obligation around the loops is not proven"), false
	}
	// innerFirst is the machine's own first-iteration traps of the loops
	// directly inside a scope (0: the root), each under the machine's path
	// to its loop: where one holds the machine traps, in that loop's first
	// header or body. The source lowering projects its first-iteration
	// traps to the enclosing scope (projectedTraps), and one that reaches
	// this comparison respelled is covered by the machine's.
	innerFirst := func(scope int) *term {
		var out *term
		for _, child := range exec.loops {
			if child.parent != scope {
				continue
			}
			first, known := firstIterationTrap(child, len(exec.loops))
			if !known || first == nil {
				continue
			}
			if child.reached != nil {
				first = binaryTerm("and", truncate(child.reached, 1), truncate(first, 1))
			}
			if out == nil {
				out = first
			} else {
				out = binaryTerm("or", out, first)
			}
		}
		return out
	}
	withInner := func(machineTrap *term, scope int) *term {
		inner := innerFirst(scope)
		if inner == nil {
			return machineTrap
		}
		return binaryTerm("or", trapOrFalse(machineTrap), truncate(inner, 1))
	}
	// hoisted is the premise a machine guard placed before a loop gives
	// that loop's iterations: the machine has not trapped, so every
	// trapping end it had recorded on reaching the loop was passed. Only
	// an end of the final trap condition that speaks of no loop state
	// counts: it is a fact of the input.
	finalEnds := map[*term]bool{}
	for _, end := range exec.ends {
		if end.result == trapPath && end.cond != nil {
			finalEnds[end.cond] = true
		}
	}
	hoisted := func(machine *loopEvent) *term {
		var out *term
		for _, cond := range machine.trapsBefore {
			if !finalEnds[cond] || mentionsLoopState(cond) {
				continue
			}
			passed := notTerm(truncate(substitute(cond, sigma), 1))
			if mentionsLoopState(passed) {
				continue
			}
			if out == nil {
				out = passed
			} else {
				out = binaryTerm("and", out, passed)
			}
		}
		return out
	}
	// bounds is a source-only inductive invariant of loop k over its own
	// loop-carried scalars: each stays at or below, or at or above, the
	// value it entered the loop with (unsigned), and the guard's closure
	// holds. Every candidate holds at the header by its form; the ones one
	// iteration does not preserve, under the scope's premise, the guard and
	// the candidates still standing, are dropped until none is (Houdini).
	// No machine fact enters it, so it is a fact of every iteration the
	// source reaches. It is what lets the converse obligation re-derive a
	// bound the typechecker proved and the lowering elided: `hi <=
	// len(keys)` in a binary search, under which `keys[mid]` cannot trap.
	bounds := func(k int, premise *term) *term {
		ev := source.loops[k]
		if ev.cond == nil {
			return nil
		}
		afterBody := map[string]*term{}
		for _, local := range ev.vars {
			if next := ev.next[local]; next != nil {
				afterBody[ev.freshName(local)] = next
			}
		}
		var candidates []*term
		own := fmt.Sprintf("loop%d.", ev.index)
		mentionsOwn := func(t *term) bool {
			mentioned := map[string]bool{}
			collectParams(t, mentioned)
			for name := range mentioned {
				if strings.HasPrefix(name, own) {
					return true
				}
			}
			return false
		}
		for _, local := range ev.vars {
			fresh, header := ev.fresh[local], ev.header[local]
			if fresh == nil || header == nil || ev.next[local] == nil || ev.floats[local] || fresh.width != header.width || fresh.width > 64 || mentionsOwn(header) {
				continue
			}
			candidates = append(candidates, cmpTerm("ls", fresh, header), cmpTerm("hs", fresh, header))
		}
		if guard := ev.cond; guard.kind == termCmp {
			weakened := map[string]string{"lo": "ls", "ls": "ls", "hi": "hs", "hs": "hs"}
			if code, ok := weakened[guard.op]; ok {
				inv := cmpTerm(code, guard.left, guard.right)
				atHeader := map[string]*term{}
				for _, local := range ev.vars {
					atHeader[ev.freshName(local)] = ev.header[local]
				}
				if holds, decided := newImplies()(premise, truncate(substitute(inv, atHeader), 1), constTerm(1, 1)); decided && holds {
					candidates = append(candidates, inv)
				}
			}
		}
		if len(candidates) == 0 || len(candidates) > 16 {
			return nil
		}
		// One allowance for the whole fixpoint.
		preserved := newImplies()
		for changed := true; changed; {
			changed = false
			standing := truncate(ev.cond, 1)
			for _, c := range candidates {
				standing = binaryTerm("and", standing, truncate(c, 1))
			}
			step := binaryTerm("and", premise, standing)
			kept := candidates[:0:0]
			for _, c := range candidates {
				after := truncate(substitute(c, afterBody), 1)
				if !smallTerms(step, after) {
					changed = true
					continue
				}
				if arithmetic(step, after, constTerm(1, 1)) {
					kept = append(kept, c)
					continue
				}
				holds, decided := preserved(step, after, constTerm(1, 1))
				if trace {
					fmt.Fprintf(os.Stderr, "verify loop trap domain: loop %d bound candidate %s: preserved=%v decided=%v\n", k+1, c, holds, decided)
				}
				if decided && holds {
					kept = append(kept, c)
				} else {
					changed = true
				}
			}
			candidates = kept
		}
		if len(candidates) == 0 {
			return nil
		}
		return conjoinAll(candidates)
	}
	boundsOf := map[int]*term{} // computed once per loop, on first need
	coveredUnder := func(k int, premise, passed, oakTrap, machineTrap *term) bool {
		if covered(premise, oakTrap, machineTrap) {
			return true
		}
		if passed != nil {
			premise = binaryTerm("and", premise, passed)
			if covered(premise, oakTrap, machineTrap) {
				return true
			}
		}
		invariant, computed := boundsOf[k]
		if !computed {
			invariant = bounds(k, scopePremise(k))
			boundsOf[k] = invariant
		}
		if invariant != nil {
			return covered(binaryTerm("and", premise, truncate(invariant, 1)), oakTrap, machineTrap)
		}
		return false
	}
	for k, machine := range exec.loops {
		oak := source.loops[k]
		premise := scopePremise(k)
		passed := hoisted(machine)
		if trace {
			fmt.Fprintf(os.Stderr, "verify loop trap domain: loop %d: %d guards recorded before it, passed premise %v\n", k+1, len(machine.trapsBefore), passed)
		}
		if !coveredUnder(k, premise, passed, oak.headerTrap, machine.headerTrap) {
			return undecided(fmt.Sprintf("loop %d header trap-domain obligation is not proven: Oak may trap in the header where the machine does not", k+1)), false
		}
		bodyPremise := binaryTerm("and", premise, truncate(oak.cond, 1))
		// A machine header trap likewise ends the iteration the source
		// body traps in.
		machineTrap := binaryTerm("or", trapOrFalse(machine.headerTrap), trapOrFalse(machine.bodyTrap))
		if !coveredUnder(k, bodyPremise, passed, oak.bodyTrap, withInner(machineTrap, k+1)) {
			return undecided(fmt.Sprintf("loop %d body trap-domain obligation is not proven: Oak may trap in the body where the machine does not", k+1)), false
		}
	}
	rootDirect := trapOrFalse(rootTraps)
	if len(source.projectedTraps) != 0 {
		rootDirect = trapOrFalse(omitProjectedTraps(rootDirect, source.projectedTraps, map[*term]*term{}))
	}
	// The whole root scope in one spelling first: the machine's returning
	// ends are read once per source trap, the spelling once.
	rootMachine := dropUnreachableTraps(trapOrFalse(substitute(withInner(exec.trap, 0), sigma)))
	if !trapsCoveredBySpelling(typed, rootDirect, rootMachine, true) && !machineReturnsRefuteTraps(exec, sigma, typed, disjunctsOf(rootDirect)) && !covered(typed, rootTraps, withInner(exec.trap, 0)) {
		return undecided("root trap-domain obligation around the loops is not proven: Oak may trap where the machine does not"), false
	}
	return "", true
}

// mentionsLoopState reports a term that reads a summarized loop's state: a
// loop-carried symbol or a loop's unknown memory (loop<index>.<name>).
func mentionsLoopState(t *term) bool {
	seen := map[*term]bool{}
	var walk func(*term) bool
	walk = func(t *term) bool {
		if t == nil || seen[t] {
			return false
		}
		seen[t] = true
		if (t.kind == termParam || t.kind == termSelect) && strings.HasPrefix(t.name, "loop") {
			rest := t.name[len("loop"):]
			if len(rest) > 0 && rest[0] >= '0' && rest[0] <= '9' {
				return true
			}
		}
		for _, arg := range t.args {
			if walk(arg) {
				return true
			}
		}
		return walk(t.cond) || walk(t.left) || walk(t.right)
	}
	return walk(t)
}

func trapPathsUnderReadChoice(premise, machine, oak, guard *term) bool {
	if _, large := dagNodes(loopReadChoiceNodeLimit, premise, machine, oak); large {
		return false
	}
	for _, fact := range []*term{guard, notTerm(guard)} {
		pruned := pruneUnderFacts(fact, []*term{premise, machine, oak})
		path := canonical(conjoin(fact, pruned[0]))
		known := newTrapFacts(conjunctsOf(path))
		machine := respell(canonical(pruned[1]))
		ends, ok := positiveTrapCases(respell(canonical(known.settle(machine))))
		if !ok {
			return false
		}
		source := sourceTrapProof{source: pruned[2]}
		for _, row := range ends {
			if !source.onPath(conjoin(path, conjoinAll(row)), 0) {
				return false
			}
		}
	}
	return true
}

// dropUnreachableTraps removes from a trap disjunction the comparisons
// against a constant that the range bound (asm/range.go) shows never
// hold: the machine guards a data-dependent shift count at the width
// (`cmp count, #32; b.hs trap`) and the guard's condition enters its trap
// domain, where the Oak side folded the same trap away by the bound
// (`((x & 3) << 3) < 32` for a byte extract, the prover's str_less). Left
// in, the constant-false disjunct still stood in the diagram beside the
// element selects and the obligation ran out of nodes.
func dropUnreachableTraps(t *term) *term {
	disjuncts := disjunctsOf(t)
	kept := make([]*term, 0, len(disjuncts))
	for _, d := range disjuncts {
		if d.kind == termCmp && d.right != nil && d.right.kind == termConst {
			bound := maxValue(d.left)
			switch d.op {
			case "hs", "cs":
				if bound < d.right.value {
					continue // never at least the constant
				}
			case "hi":
				if bound <= d.right.value {
					continue // never above the constant
				}
			}
		}
		kept = append(kept, d)
	}
	if len(kept) == len(disjuncts) {
		return t
	}
	if len(kept) == 0 {
		return constTerm(0, 1)
	}
	out := kept[0]
	for _, d := range kept[1:] {
		out = binaryTerm("or", out, d)
	}
	return out
}

// smallTrapNodes bounds the source trap disjuncts a machine trap end is
// first decided against (decideLoopTrapDomains).
const smallTrapNodes = 4096

// verifyTrapDomain admits a non-loop value/effect proof only after proving
// that every excluded machine-trap input also traps in the source. The
// ordinary proof's !machineTrap premise must NEVER enter this obligation:
// it would make the very claim being checked vacuous.
//
// The obligation is two-way (docs/spec/94-assembler.md §8, "Two-way
// trap-domain admission"): once every machine trap is shown to imply a
// source trap, every source trap must imply a machine trap
// (oakTrapsCovered), and only then does the verdict carry the admission
// (Verdict.trapsAdmitted) without which Verify reports no proof. A body
// whose machine side has no trapping end is not exempt: its Oak body must
// then trap nowhere. The claim is that the two sides trap on the same
// inputs; it is not equality of trap kinds, exception handlers, or effects
// before a trap. Summarized loops check their root and per-iteration
// scopes in decideLoopTrapDomains after selecting the coupling, before
// admitting any value/effect proof.
func verifyTrapDomain(fn *Function, sig *ast.FunctionStatement, oakBody ast.Expression, exec *pathExecutor, result Verdict) Verdict {
	if result.Kind != VerdictProven || exec == nil || len(exec.loops) != 0 {
		// A loop proof carries its own admission (decideLoopTrapDomains).
		return result
	}
	unproven := func(reason string, named ...map[string]uint64) Verdict {
		verdict := Verdict{
			Kind:    VerdictWitnessed,
			Message: fmt.Sprintf("asm unit %s: value/effect comparison proven (evidence, not proof: the machine trap-domain obligation is not proven; %s)", fn.Name, reason),
		}
		if len(named) != 0 {
			verdict.counterexample = named[0]
		}
		return verdictWithCallees(verdict, result.Callees)
	}
	// lowerSource collects the Oak body's traps. With expand false the
	// calls the machine left opaque stay call applications, as the value
	// proof spelled them; with expand true every call is lowered from its
	// body, so a trap the machine decided by inlining a callee is a term
	// of the same arithmetic on the Oak side.
	lowerSource := func(expand bool) (*oakLowering, string, bool) {
		source := prepareLowering(fn, sig, nil)
		source.expandCallApplications = expand || len(exec.appliedCallees) == 0
		source.allowedApplications = exec.appliedCallees
		source.abstractAllPureCalls = exec.abstractAllPureCalls && !expand
		source.pureMemo = exec.pureMemo
		source.trapDomainTracked = true
		source.resultChunk = exec.resultChunk
		if exec.notes != nil {
			source.shiftGuardMax = exec.notes.shiftGuardMax
		}
		for name, width := range exec.freshSyms {
			source.fresh[name] = width
		}
		var reason string
		var ok bool
		if _, isVector := vectorShape(sig.ReturnType); isVector {
			typ, modeled := source.oakTypeOf(sig.ReturnType)
			if !modeled {
				return nil, "a vector result type without a model", false
			}
			_, reason, ok = source.aggregateValue(oakBody, typ)
		} else if exec.hasResult {
			words := 1
			if exec.resultArea != nil && exec.resultChunks > 1 {
				words = exec.resultChunks
			}
			_, _, reason, ok = source.resultTerms(fn, sig, oakBody, words)
		} else {
			reason, ok = source.lowerUnitBody(oakBody)
		}
		if !ok {
			return nil, "source trap lowering contains " + reason, false
		}
		if len(source.loops) != 0 {
			return nil, "source trap lowering requires a loop invariant", false
		}
		return source, "", true
	}
	source, reason, ok := lowerSource(false)
	if !ok {
		return unproven(reason)
	}
	oakTrap := constTerm(0, 1)
	for _, trap := range source.traps {
		oakTrap = binaryTerm("or", oakTrap, truncate(trap, 1))
	}
	machineTrap := dropUnreachableTraps(trapOrFalse(exec.trap))
	if equalTerms(machineTrap, oakTrap) || termsEquivalent(machineTrap, oakTrap, 1) {
		result.trapsAdmitted = true
		return result
	}
	// The other direction, decided after the first: every source trap
	// implies a machine trap (oakTrapsCovered).
	admit := func() Verdict {
		typed := source.domainCondition()
		if machineReturnsRefuteTraps(exec, nil, typed, source.traps) {
			result.trapsAdmitted = true
			return result
		}
		reason, named, covered := oakTrapsCovered(fn, source, machineTrap)
		if !covered && !source.expandCallApplications {
			// The Oak side summarized a call the machine inlined: its trap
			// speaks of the call's uninterpreted result where the machine
			// decided the same guard from the callee's arithmetic (an
			// assert over `step(s, 3)` the machine folded away). The same
			// trap set, lowered again from the callees' bodies.
			if expanded, _, lowered := lowerSource(true); lowered {
				if covered = machineReturnsRefuteTraps(exec, nil, expanded.domainCondition(), expanded.traps); !covered {
					_, named, covered = oakTrapsCovered(fn, expanded, machineTrap)
				}
			}
		}
		if covered {
			result.trapsAdmitted = true
			return result
		}
		if _, isVector := vectorShape(sig.ReturnType); !isVector {
			if env, found := oakTrapsWhereMachineYields(fn, sig, oakBody, exec.resultChunk, exec.hasResult, named); found {
				return verdictWithCallees(Verdict{Kind: VerdictMismatch, Message: fmt.Sprintf("asm unit %s disagrees with its Oak body at %s: Oak traps where the machine yields a value", fn.Name, describeWitness(sortedNames(env), env))}, result.Callees)
			}
		}
		return verdictWithCallees(Verdict{
			Kind:    VerdictWitnessed,
			Message: fmt.Sprintf("asm unit %s: value/effect comparison proven (evidence, not proof: the Oak trap-domain obligation is not proven, Oak may trap where the machine does not; %s)", fn.Name, reason),
		}, result.Callees)
	}
	if machineTrap.kind == termConst && machineTrap.value&1 == 0 {
		return admit()
	}
	bad := binaryTerm("and", machineTrap, notTerm(oakTrap))
	// source.machineTrap is nil. Only well-typed input restrictions (union
	// tags) and the decider's memory-read consistency restrict this proof.
	//
	// The machine trap is the disjunction of its trapping ends' path
	// conditions (runAll), and a disjunction is false exactly when every
	// disjunct is: the obligation decides end by end, each a conjunction
	// of branch conditions along one path against the Oak traps, where
	// the whole exceeded the diagrams (protocol_line_done's seven guarded
	// pushes trap on 14 ends).
	trace := os.Getenv("OAK_VERIFY_TRACE") != ""
	// The walk is charged to one allowance for the function, as the loop
	// obligations' is (trapWork): past it an end is not proven on its
	// path and is left to the decisions below, which have budgets.
	proofContext := sourceTrapProof{source: oakTrap, work: &trapWork{limit: trapWorkLimit}}
	for k, end := range trapDisjuncts(bad) {
		// An end's condition is a premise: the machine's path to its trap
		// implies an Oak trap. The implication decider (the loop prover's)
		// settles the Oak traps' guards from the path's facts and prunes
		// the reads' chains under them before any diagram, where the flat
		// decision blasted the chains whole and exceeded its budget on
		// protocol_line_done's stack pointer read back after each push.
		if end.kind == termBinary && end.op == "and" {
			// The syntactic decision first (sourceTrapOnPath, as the loop
			// obligations decide their ends): a walk over the end's path
			// and the source traps, where the diagrams over unmap_page's
			// ends exceeded their budget.
			if proofContext.onPath(end.left, 0) {
				if trace {
					fmt.Fprintf(os.Stderr, "verify %s: trap-domain end %d proven on its path\n", fn.Name, k)
				}
				continue
			}
			if holds, decided := impliesEqual(end.left, notTerm(end.right), constTerm(1, 1), source.declaredWidth); decided && holds {
				if trace {
					fmt.Fprintf(os.Stderr, "verify %s: trap-domain end %d proven by implication\n", fn.Name, k)
				}
				continue
			}
		}
		proof := decideEqual(fn, source, end, constTerm(0, 1), 1, " (machine trap-domain obligation)")
		if trace {
			fmt.Fprintf(os.Stderr, "verify %s: trap-domain end %d: %s\n", fn.Name, k, proof.Message)
		}
		if proof.Kind != VerdictProven {
			// The collected traps may be incomplete for a construct
			// outside this slice. A failed obligation is not itself a
			// concrete source counterexample; preserve the separate
			// witness mismatch check.
			return unproven(proof.Message, proof.counterexample)
		}
	}
	return admit()
}

// oakTrapsCovered decides the second direction of the two-way trap-domain
// obligation for a body without summarized loops: on every well-typed
// input, a source trap implies a machine trap. With the first direction
// (verifyTrapDomain) the two trap sets are equal, which is the claim: the
// machine reaches a trap end exactly where the Oak body traps
// (docs/spec/94-assembler.md §8, "Two-way trap-domain admission";
// Oak.TrapDomainAdmission.admit_two_way).
//
// The comparison is of trap sets, never of individual guards: a source
// trap that an earlier source trap's failure already excludes (the bound
// of `s[0]` after `assert(len(s) >= 1)`) carries the earlier guard's
// negation in its path and holds nowhere, or lies inside the machine's
// trap for the earlier guard, so a guard the body itself justifies
// eliding costs nothing. A fact from outside the body is no premise here:
// the only premise is a well-typed input (source.domainCondition, with
// source.machineTrap nil).
//
// Each source trap is its path and its condition, decided on its own: the
// trap is a premise under which some machine end must hold.
//
// Where a decision refutes a source trap, named is the input it names:
// the decision's model, which the trap witness runs on both sides
// (oakTrapsWhereMachineYields).
func oakTrapsCovered(fn *Function, source *oakLowering, machineTrap *term) (reason string, named map[string]uint64, covered bool) {
	trace := os.Getenv("OAK_VERIFY_TRACE") != ""
	never := machineTrap.kind == termConst && machineTrap.value&1 == 0
	proof := sourceTrapProof{source: machineTrap, splitDisjunctions: true, work: &trapWork{limit: trapWorkLimit}}
	chain := newGuardChain()
	missed := notTerm(machineTrap)
	for k, trap := range source.traps {
		trap = truncate(trap, 1)
		if trap.kind == termConst && trap.value&1 == 0 {
			continue
		}
		if !never {
			lifted := liftTrapFacts(trap)
			if proof.onPath(lifted, 0) {
				if trace {
					fmt.Fprintf(os.Stderr, "verify %s: source trap %d covered on its path\n", fn.Name, k)
				}
				continue
			}
			if chain.covers(lifted, machineTrap) {
				if trace {
					fmt.Fprintf(os.Stderr, "verify %s: source trap %d covered along the machine's guard chain\n", fn.Name, k)
				}
				continue
			}
			if coveredByCases(lifted, machineTrap, &proof, func(path *term) bool {
				holds, decided := impliesEqual(constTerm(1, 1), truncate(path, 1), constTerm(0, 1), source.declaredWidth)
				return decided && holds
			}) {
				if trace {
					fmt.Fprintf(os.Stderr, "verify %s: source trap %d covered case by case on its path's conditionals\n", fn.Name, k)
				}
				continue
			}
			if _, large := dagNodes(smallTrapNodes, trap, machineTrap); !large {
				if holds, decided := impliesEqual(trap, machineTrap, constTerm(1, 1), source.declaredWidth); decided && holds {
					if trace {
						fmt.Fprintf(os.Stderr, "verify %s: source trap %d covered by implication\n", fn.Name, k)
					}
					continue
				}
			}
		}
		decision := decideEqual(fn, source, binaryTerm("and", trap, missed), constTerm(0, 1), 1, " (Oak trap-domain obligation)")
		if trace {
			fmt.Fprintf(os.Stderr, "verify %s: source trap %d: %s\n", fn.Name, k, decision.Message)
		}
		if decision.Kind != VerdictProven {
			return fmt.Sprintf("source trap %d of %d: %s", k+1, len(source.traps), decision.Message), decision.counterexample, false
		}
	}
	return "", nil, true
}

// machineReturnsRefuteTraps decides the converse obligation from the
// machine's side: on every returning end of the machine, no source trap
// holds. The ends of a run cover every input (each fork keeps both sides),
// so an input on which the machine does not trap follows a returning end;
// there its path's branch conditions hold, and so does the negation of
// every guard the path passed: a trapping end is `path and guard`, and
// where its path's conditions hold and the machine did not trap, the guard
// did not fire. A summarized callee's traps are passed the same way. Under
// those facts, which are the machine's own atomic tests, each source trap
// is pruned (its status conditionals settled) and must come out refuted:
// the constant false, or a conjunction holding a conjunct the facts
// refute. This is the first direction's path decision turned around, and
// it is cheap where a source trap decided against the machine's whole trap
// condition is not (a page walker's status chains). An end whose facts
// contradict one another is infeasible. Anything undecided reports false
// and leaves the obligation to the other decisions.
func machineReturnsRefuteTraps(exec *pathExecutor, sigma map[string]*term, premise *term, traps []*term) bool {
	if exec == nil || len(exec.ends) == 0 {
		return false
	}
	table, boolean := newCanonicalTable(), map[*term]bool{}
	norm := func(t *term) *term {
		if sigma != nil {
			t = substitute(t, sigma)
		}
		return respell(canonicalMemo(truncate(t, 1), table, boolean))
	}
	type guard struct {
		path  []*term
		fired *term
	}
	var guards []guard
	// deny records that t does not hold. A disjunction that does not hold
	// is each disjunct not holding. A conjunction that does not hold (a
	// summarized callee's trap is its path and its condition) is a guard
	// of its own: where every conjunct but the last holds, the last does
	// not. Anything else is the fact `not t`.
	var deny func(t *term, facts []*term, pending *[]guard) []*term
	deny = func(t *term, facts []*term, pending *[]guard) []*term {
		t = truncate(t, 1)
		if t.kind == termBinary && t.op == "or" && booleanValued(t, boolean) {
			return deny(t.right, deny(t.left, facts, pending), pending)
		}
		if parts := conjunctsOf(t); len(parts) > 1 {
			g := guard{fired: parts[len(parts)-1]}
			for _, part := range parts[:len(parts)-1] {
				g.path = append(g.path, conjunctsOf(norm(part))...)
			}
			*pending = append(*pending, g)
			return facts
		}
		return append(facts, conjunctsOf(norm(notTerm(t)))...)
	}
	addGuards := func(trap *term) {
		for _, end := range disjunctsOf(truncate(trap, 1)) {
			g := guard{fired: end}
			if end.kind == termBinary && end.op == "and" {
				g.path, g.fired = conjunctsOf(norm(end.left)), end.right
			}
			guards = append(guards, g)
		}
	}
	for _, end := range exec.ends {
		if end.result != trapPath {
			continue
		}
		if end.cond == nil {
			return false // an end that traps on every input it is reached on, unconditioned
		}
		addGuards(end.cond)
	}
	if exec.callTraps != nil {
		addGuards(exec.callTraps)
	}
	if len(guards) > sourceTrapPathLimit {
		return false
	}
	returning := 0
	for _, end := range exec.ends {
		if end.result == trapPath {
			continue
		}
		returning++
		if returning > 64 {
			return false
		}
		var facts []*term
		if premise != nil {
			facts = append(facts, conjunctsOf(respell(canonicalMemo(truncate(premise, 1), table, boolean)))...)
		}
		if cond := end.path.condition(); cond != nil {
			facts = append(facts, conjunctsOf(norm(cond))...)
		}
		// This end's guards: the machine's, and those a denied conjunction
		// adds along the way.
		pending := append([]guard{}, guards...)
		passed := map[int]bool{}
		for changed := true; changed && len(pending) <= 4*sourceTrapPathLimit; {
			changed = false
			facts = splitTrapFacts(facts, func(t *term) *term { return respell(canonicalMemo(truncate(t, 1), table, boolean)) })
			known := newTrapFacts(facts)
			for k := 0; k < len(pending); k++ {
				g := pending[k]
				if passed[k] {
					continue
				}
				onPath := true
				for _, part := range g.path {
					if !known.onPath(part) {
						onPath = false
						break
					}
				}
				if onPath {
					passed[k], changed = true, true
					facts = deny(g.fired, facts, &pending)
				}
			}
		}
		facts = splitTrapFacts(facts, func(t *term) *term { return respell(canonicalMemo(truncate(t, 1), table, boolean)) })
		known := newTrapFacts(facts)
		if known.contradictory() {
			continue
		}
		contradicted := false
		// One term equal to two constants: the end passed a guard on the
		// value its own branch condition excludes (`create eq 1` on the
		// path, `create eq 0` from the guard it passed), so no input that
		// does not trap follows it.
		equals := map[int]uint64{}
		for _, fact := range facts {
			if fact.kind == termConst && fact.value&1 == 0 {
				contradicted = true
			}
			if fact.kind == termCmp && fact.op == "eq" && fact.right != nil && fact.right.kind == termConst && fact.left != nil {
				id := known.id(fact.left)
				value := fact.right.value & mask(fact.left.width)
				if prior, seen := equals[id]; seen && prior != value {
					contradicted = true
				}
				equals[id] = value
			}
		}
		if contradicted {
			continue
		}
		path := conjoinAll(facts)
		for _, trap := range traps {
			trap = truncate(trap, 1)
			if trap.kind == termConst && trap.value&1 == 0 {
				continue
			}
			pruned := pruneUnderFacts(path, []*term{trap})[0]
			settled := respell(canonicalMemo(truncate(known.settle(respell(canonicalMemo(truncate(pruned, 1), table, boolean))), 1), table, boolean))
			for _, disjunct := range disjunctsOf(settled) {
				refuted := false
				for _, part := range conjunctsOf(disjunct) {
					if (part.kind == termConst && part.value&1 == 0) || known.refuted[known.predicate(part)] {
						refuted = true
						break
					}
				}
				if !refuted {
					// A source trap is its path and its condition: where it
					// holds, every one of its conjuncts does, so each is
					// read under the others as well as under the end's
					// facts (the bound of `free_stack[free_count - 1]`
					// carries the status conditional its own path settles).
					// The trap holds nowhere on the end if, so read, a
					// conjunct is refuted.
					parts := conjunctsOf(disjunct)
					for i := range parts {
						assumed := append([]*term{}, facts...)
						for j, other := range parts {
							if j != i {
								assumed = append(assumed, other)
							}
						}
						among := newTrapFacts(assumed)
						if among.contradictory() {
							refuted = true
							break
						}
						under := pruneUnderFacts(conjoinAll(assumed), []*term{parts[i]})[0]
						read := respell(canonicalMemo(truncate(among.settle(respell(canonicalMemo(truncate(under, 1), table, boolean))), 1), table, boolean))
						for _, piece := range conjunctsOf(read) {
							if (piece.kind == termConst && piece.value&1 == 0) || among.refuted[among.predicate(piece)] {
								refuted = true
								break
							}
						}
						if refuted {
							break
						}
					}
				}
				if !refuted {
					if os.Getenv("OAK_VERIFY_TRACE_TRAPS") != "" {
						fmt.Fprintf(os.Stderr, "  returning end %d: source trap not refuted: %s\n", returning, disjunct)
						for _, fact := range facts {
							fmt.Fprintf(os.Stderr, "    end fact: %s\n", fact)
						}
						for k, g := range pending {
							if passed[k] {
								fmt.Fprintf(os.Stderr, "    guard %d passed: not (%s)\n", k, g.fired)
								continue
							}
							for _, part := range g.path {
								if !known.onPath(part) {
									fmt.Fprintf(os.Stderr, "    guard %d not passed (fires on %s): its path lacks %s\n", k, g.fired, part)
									break
								}
							}
						}
					}
					return false
				}
			}
		}
	}
	return returning > 0
}

// liftTrapFacts respells a source trap's path, an and-chain, so that the
// syntactic decisions can read it against the machine's branch conditions.
// The Oak lowering carries a status computed through conditionals as one
// term, `(c ? 5 : (d ? 4 : 0)) eq 0`, and a short-circuit as `not (a or
// b)`; the machine's path to the same guard holds each test as its own
// branch condition. A comparison of a conditional with a constant is the
// conditional of the two comparisons, which the path decision splits on
// (sourceTrapProof.onPath), and a negated disjunction is the conjunction
// of the negations. Both are identities, so the path keeps its meaning.
func liftTrapFacts(path *term) *term {
	boolean := map[*term]bool{}
	budget := sourceTrapPathLimit
	var lift func(t *term) *term
	lift = func(t *term) *term {
		if budget <= 0 {
			return t
		}
		budget--
		if t.kind == termBinary && t.op == "xor" && t.right.kind == termConst && t.right.value == 1 {
			inner := t.left
			if inner.kind == termBinary && inner.op == "or" && booleanValued(inner, boolean) {
				return binaryTerm("and", lift(notTerm(truncate(inner.left, 1))), lift(notTerm(truncate(inner.right, 1))))
			}
			if neg := negatedCmp(inner); neg != nil {
				return lift(neg)
			}
			return t
		}
		if t.kind == termCmp && t.right != nil && t.right.kind == termConst && t.left != nil && t.left.kind == termBinary && t.left.op == "and" &&
			t.left.left != nil && t.left.left.kind == termIte && t.left.right != nil && t.left.right.kind == termConst {
			// A mask over a conditional is the conditional of the masked
			// arms (`((c ? 1 : st) and 255) eq 0`, a status read back as a
			// byte).
			inner, m := t.left.left, t.left.right
			arm := func(value *term) *term {
				if value.kind == termConst {
					return constTerm(value.value&m.value, t.left.width)
				}
				return binaryTerm("and", adaptWidth(value, t.left.width), m)
			}
			return lift(cmpTerm(t.op, iteTerm(inner.cond, arm(inner.left), arm(inner.right)), t.right))
		}
		if t.kind == termCmp && t.right != nil && t.right.kind == termConst && t.left != nil && t.left.kind == termIte {
			arm := func(value *term) *term {
				if value.kind == termConst {
					return constTerm((mapMemo{}).eval(cmpTerm(t.op, value, t.right), nil)&1, 1)
				}
				return lift(cmpTerm(t.op, value, t.right))
			}
			return iteTerm(truncate(t.left.cond, 1), arm(t.left.left), arm(t.left.right))
		}
		return t
	}
	parts := conjunctsOf(truncate(path, 1))
	for i, part := range parts {
		parts[i] = truncate(lift(part), 1)
	}
	return conjoinAll(parts)
}

// coveredByCases decides that a source trap's path implies the machine's
// trap condition by cases on the conditionals the path holds inside its
// facts. A status read back through a store (`entry_count[leaf]` after a
// decrement at a symbolic index, the walker's `empty`) is a conditional
// on an index equality nested in a comparison, in whatever spelling the
// lowering gave it; no lifting names every such spelling. A conditional's
// condition either holds or does not: under each, the path is pruned (the
// conditional settled wherever it occurs, by the condition's identity)
// and decided again, down to a bounded depth. A case the pruning shows
// infeasible is covered. A case split proves and never guesses.
func coveredByCases(path, machineTrap *term, proof *sourceTrapProof, infeasible func(path *term) bool) bool {
	budget := 64
	// A case no input satisfies is covered. The path decision sees that
	// only where two facts are one comparison and its negation; a case
	// that sets a machine test against the source's own spelling of the
	// same value (`free_stack[24 dom + ((fc - 1) and 65535)] < 24` beside
	// `free_stack[(24 dom - 1) + (fc and 65535)] >= 24`, one read under
	// `fc != 0`) is refuted by the bit-level decision instead, on small
	// cases and a few times only.
	decisions := 8
	var decide func(path *term, depth int) bool
	decide = func(path *term, depth int) bool {
		if budget <= 0 || !proof.work.charge(path, machineTrap) {
			return false
		}
		budget--
		lifted := liftTrapFacts(path)
		if proof.onPath(lifted, 0) || guardChainCovers(lifted, machineTrap) {
			return true
		}
		if infeasible != nil && decisions > 0 {
			if _, large := dagNodes(smallTrapNodes, path); !large {
				decisions--
				if infeasible(path) {
					return true
				}
			}
		}
		if depth == 0 {
			return false
		}
		cond := nestedCondition(path)
		if cond == nil {
			cond = undecidedMachineTest(path, machineTrap)
		}
		if cond == nil {
			return false
		}
		for _, assumed := range []*term{truncate(cond, 1), notTerm(truncate(cond, 1))} {
			under := pruneUnderFacts(assumed, []*term{path})[0]
			if !decide(binaryTerm("and", assumed, truncate(under, 1)), depth-1) {
				return false
			}
		}
		return true
	}
	// The first attempt was made by the caller; start at the first split.
	if !proof.work.charge(path, machineTrap) {
		return false
	}
	cond := nestedCondition(path)
	if cond == nil {
		cond = undecidedMachineTest(path, machineTrap)
	}
	if cond == nil {
		return false
	}
	for _, assumed := range []*term{truncate(cond, 1), notTerm(truncate(cond, 1))} {
		under := pruneUnderFacts(assumed, []*term{path})[0]
		if !decide(binaryTerm("and", assumed, truncate(under, 1)), 5) {
			return false
		}
	}
	return true
}

// undecidedMachineTest is a test of the machine's that the source trap's
// path neither holds nor refutes: a conjunct of the machine end with the
// fewest such conjuncts, none of them refuted. The machine reaches one
// guard by two paths the source has one of (a blocked fill leaves its
// loop by the main loop's exit or the remainder's, `j >= 2048` or `j <
// 2048`, and checks the same bound after either), so the source trap is
// covered by the two ends together and by neither alone. A case split on
// any test is sound; this one is chosen because deciding it completes an
// end. nil when every end is refuted or complete.
func undecidedMachineTest(path, machineTrap *term) *term {
	table, boolean := newCanonicalTable(), map[*term]bool{}
	spell := func(t *term) *term { return respell(canonicalMemo(truncate(t, 1), table, boolean)) }
	facts := newTrapFacts(conjunctsOf(spell(path)))
	var best *term
	fewest := 0
	for _, end := range disjunctsOf(truncate(machineTrap, 1)) {
		var first *term
		open, refuted := 0, false
		for _, part := range conjunctsOf(end) {
			part = spell(part)
			if part.kind == termConst {
				if part.value&1 == 0 {
					refuted = true
				}
				continue
			}
			id := facts.predicate(part)
			switch {
			case facts.holds[id]:
			case facts.refuted[id]:
				refuted = true
			default:
				open++
				if first == nil {
					first = part
				}
			}
		}
		if refuted || first == nil {
			continue
		}
		if best == nil || open < fewest {
			best, fewest = first, open
		}
	}
	return best
}

// nestedCondition is the condition of a conditional inside a path's
// facts that the path does not already hold or refute: the smallest one,
// for a stable choice. nil when there is none.
func nestedCondition(path *term) *term {
	facts := newTrapFacts(conjunctsOf(truncate(path, 1)))
	var best *term
	bestSize := 0
	seen := map[*term]bool{}
	var walk func(t *term)
	walk = func(t *term) {
		if t == nil || seen[t] {
			return
		}
		seen[t] = true
		if t.kind == termIte && t.cond != nil && t.cond.kind != termConst {
			id := facts.predicate(t.cond)
			if !facts.holds[id] && !facts.refuted[id] {
				if size := termSize(t.cond, map[*term]int{}); best == nil || size < bestSize {
					best, bestSize = t.cond, size
				}
			}
		}
		walk(t.cond)
		walk(t.left)
		walk(t.right)
		for _, arg := range t.args {
			walk(arg)
		}
	}
	walk(path)
	return best
}

// splitTrapFacts reads each fact for the atomic facts it holds: a status
// comparison is lifted through its conditionals (liftTrapFacts), a
// conjunction is its conjuncts, and a conditional with a false arm is its
// condition (or the condition's negation) and the other arm, since `c ? 0 :
// b` holds exactly where c does not and b does. Identities all; the facts
// say what they said.
func splitTrapFacts(facts []*term, spell func(*term) *term) []*term {
	var out []*term
	seen := map[*term]bool{}
	budget := 4 * sourceTrapPathLimit
	var split func(t *term)
	split = func(t *term) {
		t = truncate(t, 1)
		if seen[t] {
			return
		}
		seen[t] = true
		budget--
		if budget <= 0 {
			out = append(out, t)
			return
		}
		if parts := conjunctsOf(t); len(parts) > 1 {
			for _, part := range parts {
				split(part)
			}
			return
		}
		if t.kind == termIte {
			left, right := truncate(t.left, 1), truncate(t.right, 1)
			if left.kind == termConst && left.value&1 == 0 {
				split(spell(notTerm(truncate(t.cond, 1))))
				split(right)
				return
			}
			if right.kind == termConst && right.value&1 == 0 {
				split(truncate(t.cond, 1))
				split(left)
				return
			}
		}
		if lifted := spell(liftTrapFacts(t)); lifted != t && !equalTerms(lifted, t) {
			split(lifted)
			return
		}
		out = append(out, t)
	}
	for _, fact := range facts {
		split(fact)
	}
	return out
}

// guardChainCovers decides, without a diagram, that a path implies the
// machine's trap condition when the machine's trapping ends form a chain
// of guards: the end of guard k is `passed(1) and ... and passed(k-1) and
// failed(k)`, while the source trap the path comes from carries only its
// own condition, since the Oak lowering does not conjoin "every earlier
// assert held" onto a later trap. No single end then holds on the path,
// and the terms may hold a summarized call's application, which no
// diagram decides (main's `assert(absorb(view(&buf)) == ...)` after two
// other asserts).
//
// An end is covered when each of its conjuncts, in order, either holds on
// the path or is the exact negation of the last conjunct of another end
// whose earlier conjuncts are this end's earlier conjuncts. By induction
// along the conjuncts: either the machine has trapped at one of those
// other ends, or every conjunct so far holds; at the last conjunct the end
// itself holds. Only the identity of terms and the negation of a
// comparison are used.
func guardChainCovers(path, machineTrap *term) bool {
	return newGuardChain().covers(path, machineTrap)
}

// guardChain holds what guardChainCovers reads of a machine trap between
// the paths it is asked about: the ends' conjuncts, normalized, and the
// tables they were normalized over. A body's source traps are each asked
// against the one machine trap (oakTrapsCovered), and normalizing its ends
// again for each was the ends' size once for every source trap. The
// normal form is a function of the term alone, so the ends read once are
// the ends read each time.
type guardChain struct {
	table   *canonicalTable
	boolean map[*term]bool
	spelled map[*term]*term
	ends    map[*term][][]*term
	over    map[*term]bool
}

func newGuardChain() *guardChain {
	return &guardChain{table: newCanonicalTable(), boolean: map[*term]bool{}, spelled: map[*term]*term{}, ends: map[*term][][]*term{}, over: map[*term]bool{}}
}

func (g *guardChain) normalize(t *term) *term {
	return respellIn(canonicalMemo(g.table.bitOf(t), g.table, g.boolean), g.spelled)
}

// endsOf is the machine trap's ends, each the normalized conjuncts of one
// disjunct; it reports false when there are more than sourceTrapPathLimit.
func (g *guardChain) endsOf(machineTrap *term) ([][]*term, bool) {
	if ends, seen := g.ends[machineTrap]; seen {
		return ends, !g.over[machineTrap]
	}
	var ends [][]*term
	for _, end := range disjunctsOf(truncate(machineTrap, 1)) {
		var parts []*term
		for _, part := range conjunctsOf(end) {
			parts = append(parts, g.normalize(part))
		}
		ends = append(ends, parts)
		if len(ends) > sourceTrapPathLimit {
			g.ends[machineTrap], g.over[machineTrap] = nil, true
			return nil, false
		}
	}
	g.ends[machineTrap] = ends
	return ends, true
}

func (g *guardChain) covers(path, machineTrap *term) bool {
	facts := newTrapFacts(conjunctsOf(g.normalize(path)))
	if facts.contradictory() {
		return true
	}
	type guardEnd struct {
		parts []*term
		ids   []int
	}
	read, within := g.endsOf(machineTrap)
	if !within {
		return false
	}
	ends := make([]guardEnd, 0, len(read))
	for _, parts := range read {
		e := guardEnd{parts: parts}
		for _, part := range parts {
			e.ids = append(e.ids, facts.predicate(part))
		}
		ends = append(ends, e)
	}
	negates := func(a, b *term) bool {
		if a.kind == termBinary && a.op == "xor" && a.right.kind == termConst && a.right.value == 1 && facts.predicate(a.left) == facts.predicate(b) {
			return true
		}
		if b.kind == termBinary && b.op == "xor" && b.right.kind == termConst && b.right.value == 1 && facts.predicate(b.left) == facts.predicate(a) {
			return true
		}
		if neg := negatedCmp(a); neg != nil && facts.predicate(neg) == facts.predicate(b) {
			return true
		}
		return false
	}
	// escaped reports another end that is `parts[:i] and not parts[i]`.
	escaped := func(e guardEnd, i int) bool {
	candidates:
		for _, other := range ends {
			if len(other.parts) != i+1 {
				continue
			}
			for k := 0; k < i; k++ {
				if other.ids[k] != e.ids[k] {
					continue candidates
				}
			}
			if negates(e.parts[i], other.parts[i]) {
				return true
			}
		}
		return false
	}
ends:
	for _, e := range ends {
		for i, part := range e.parts {
			if facts.onPath(part) || escaped(e, i) {
				continue
			}
			continue ends
		}
		return true
	}
	return false
}

// oakTrapsWhereMachineYields is machineTrapsWhereOakYields in the other
// direction: the Oak body's witness run on a witness input, and, where it
// notes a trap of its own (addTrap on a witness run: a failed bounds
// check, a zero divisor, a shift count at the width, a failed assert),
// the machine run concretely on the same input. A machine run that
// completes with a value is the mismatch. It runs only after the symbolic
// obligation was left undecided or refuted, to tell a definite difference
// from an undecided one; an input on which either run fails for another
// reason says nothing.
//
// The inputs are trapWitnessInputs: the input the refuted obligation
// named, the grid, and the edges, each of the last two under the budget.
func oakTrapsWhereMachineYields(fn *Function, sig *ast.FunctionStatement, oakBody ast.Expression, chunk int, hasResult bool, named map[string]uint64) (map[string]uint64, bool) {
	evaluated := 0
	inputs, gridFrom, edgesFrom, contentsFrom := trapWitnessInputs(fn, sig, named)
	for at, env := range inputs {
		if at == gridFrom || at == edgesFrom || at == contentsFrom {
			evaluated = 0
		}
		if evaluated >= trapWitnessBudget {
			if at < contentsFrom {
				continue // on to the next part
			}
			break
		}
		concrete := prepareLowering(fn, sig, env)
		concrete.resultChunk = chunk
		if !concrete.inDomain(env) {
			continue
		}
		evaluated++
		if hasResult {
			concrete.resultTerm(fn, sig, oakBody)
		} else {
			concrete.lowerUnitBody(oakBody)
		}
		if !concrete.witnessTrapped {
			continue
		}
		asmValue, run, _, okA := executeBodyChunk(fn, sig, env, 0, chunk)
		if os.Getenv("OAK_VERIFY_TRACE") != "" {
			fmt.Fprintf(os.Stderr, "trap witness %s %s: Oak traps; machine ok=%v trapped=%v\n", fn.Name, describeEnvSorted(env), okA, asmValue == trapPath)
		}
		if okA && asmValue != trapPath && machineRunDoesNotTrap(run, env) {
			return env, true
		}
	}
	return nil, false
}

// machineRunDoesNotTrap reports a witness run of the machine that trapped
// on no path the input takes. A witness input does not bind everything a
// body reads (a package cell, the length of a span of records): the run
// then forks on what is left open and returns a value on one side while
// trapping on the other. Its trap condition is evaluated on the input as
// the Oak side's trap notes are (an unbound name reads zero, an element
// the fixed memory), so the two sides are read under one valuation and a
// mismatch is reported only where the machine's condition is false in it.
func machineRunDoesNotTrap(run *pathExecutor, env map[string]uint64) bool {
	if run == nil {
		return false
	}
	if run.trap == nil {
		return true
	}
	return (mapMemo{}).eval(truncate(run.trap, 1), env)&1 == 0
}

// sourceTrapOnPath decides, without a diagram, that some source trap
// holds on a machine trap end's path: the source traps pruned under the
// path's facts and respelled (the span case split's canonicalLinear, to a
// fixpoint) are compared disjunct by disjunct with the path's conjuncts
// respelled the same way. The machine's bound on a page-table leaf index
// (`((d and mask) sub base) shr 14) and 0xFFFFFFFF) and 65535) hs 4`) and
// the Oak side's (`… and 65535) and 65535) hs 4`) are one term once the
// masks are folded, where their bit-level implication exceeded the
// budget. A disjunct that is the constant 1 after pruning holds outright.
func sourceTrapOnPath(path, oak *term) bool {
	proof := sourceTrapProof{source: oak}
	return proof.onPath(path, 0)
}

// sourceTrapSplitDepth bounds the conditional facts a path is split on:
// a machine end whose path holds `(c ? X : Y)` as a fact is two paths,
// `c and X` and `not c and Y`, each of which must reach a source trap.
const sourceTrapSplitDepth = 8

// The original eight binary splits can visit 511 paths. Sharing that
// allowance across conditional and disjunctive splits bounds their product.
const sourceTrapPathLimit = 1<<(sourceTrapSplitDepth+1) - 1

// All machine ends at this scope refer to the same Oak trap expression.
type sourceTrapProof struct {
	source     *term
	pathsLeft  int
	normalized [sourceTrapSplitDepth + 1]*term
	// splitDisjunctions reads a path fact `not (a or b)` as the two facts
	// `not a` and `not b` (the converse obligation's paths: the Oak side
	// carries a short-circuit as one term where the machine's ends hold
	// each test apart). An identity; the first direction's paths are the
	// machine's branch conditions and are read as they were.
	splitDisjunctions bool
	// work is the allowance the proof's path decisions are charged to (the
	// path's nodes and the source's, each time); nil is unlimited.
	work        *trapWork
	sourceNodes int
	// canon is the one canonical table of the proof's paths: the ends of
	// a scope share the terms of the body before them, and a table for
	// each path, and one more for each fact of it, normalized that shared
	// part once for every fact of every end (a body of n conditionals
	// with a return has that many ends of that many facts each).
	// canonicalMemo is a function of its term alone, so one table gives
	// the terms a table for each gave.
	canon     *canonicalTable
	canonBool map[*term]bool
	spelled   map[*term]*term
	// whole reads a path without splitting on its conditionals (onPath).
	whole bool
}

// respell is respellIn over the proof's memo.
func (p *sourceTrapProof) respell(t *term) *term { return respellIn(t, p.spelled) }

// onPath reports whether the source trap holds on the path. The path is
// read whole first, its open conditionals as facts like any other, and
// case by case on them (walk) only where that does not prove it: a
// conditional the trap does not turn on (`not (has > 0 and x == 0)`, one
// for each guarded return the path passed) doubled the cases of every end
// to the limit, 255 walks an end where the first proves it.
func (p *sourceTrapProof) onPath(path *term, depth int) bool {
	if depth == 0 {
		p.whole = true
		proven := p.walk(path, 0)
		p.whole = false
		if proven {
			return true
		}
	}
	return p.walk(path, depth)
}

func (p *sourceTrapProof) walk(path *term, depth int) bool {
	if depth == 0 {
		p.pathsLeft = sourceTrapPathLimit
	}
	if p.pathsLeft == 0 {
		return false
	}
	p.pathsLeft--
	if p.work != nil {
		if p.sourceNodes == 0 {
			p.sourceNodes, _ = dagNodes(p.work.limit, p.source)
		}
		if !p.work.charge(path) || !p.work.chargeNodes(p.sourceNodes) {
			return false
		}
	}
	// Respelled before pruning: the machine's index masks and the Oak
	// side's meet only once both are in the one spelling, and the facts
	// are read from the respelled path.
	if p.canon == nil {
		p.canon, p.canonBool, p.spelled = newCanonicalTable(), map[*term]bool{}, map[*term]*term{}
	}
	cmemo, cbool := p.canon, p.canonBool
	path = p.respell(canonicalMemo(cmemo.bitOf(path), cmemo, cbool))
	oak := p.normalized[depth]
	if oak == nil {
		input := p.source
		if depth > 0 {
			input = p.normalized[depth-1]
		}
		oak = p.respell(canonicalMemo(cmemo.bitOf(input), cmemo, cbool))
		p.normalized[depth] = oak
	}
	// Each conjunct of the path is settled by the others (a call
	// summary's result carries the callee's branch as a conditional, and
	// the path holds the branch as a fact), then respelled again.
	facts := conjunctsOf(path)
	if p.splitDisjunctions {
		boolean := map[*term]bool{}
		for i := 0; i < len(facts) && len(facts) < sourceTrapPathLimit; i++ {
			fact := facts[i]
			if fact.kind != termBinary || fact.op != "xor" || fact.right.kind != termConst || fact.right.value != 1 {
				continue
			}
			inner := fact.left
			if inner.kind != termBinary || inner.op != "or" || !booleanValued(inner, boolean) {
				continue
			}
			if !p.work.charge(inner) {
				return false
			}
			facts[i] = p.respell(canonicalMemo(notTerm(truncate(inner.left, 1)), cmemo, cbool))
			facts = append(facts, p.respell(canonicalMemo(notTerm(truncate(inner.right, 1)), cmemo, cbool)))
			i-- // the replacement may itself be a negated disjunction
		}
		facts = conjunctsOf(conjoinAll(facts))
	}
	// Each fact's conditionals are settled by the other facts' spellings
	// first (`(d0 invalid ? free_count ne 0 : 1)` under the fact `d0
	// invalid`), so only a conditional the path leaves open is split on.
	for i := range facts {
		others := make([]*term, 0, len(facts)-1)
		others = append(others, facts[:i]...)
		others = append(others, facts[i+1:]...)
		// Each fact is respelled over a memo of its own, so the walk costs
		// the facts' nodes once for every fact: charged, where a path of
		// many facts over one large term (le_intern_consts) walked for
		// twenty minutes on the allowance of its first reading alone.
		if !p.work.charge(facts[i]) {
			return false
		}
		facts[i] = p.respell(canonicalMemo(truncate(newTrapFacts(others).settle(facts[i]), 1), cmemo, cbool))
	}
	facts = conjunctsOf(conjoinAll(facts))
	for i, fact := range facts {
		if fact.kind == termIte && depth < sourceTrapSplitDepth && !p.whole {
			rest := make([]*term, 0, len(facts))
			rest = append(rest, facts[:i]...)
			rest = append(rest, facts[i+1:]...)
			taken := append(append([]*term{}, rest...), truncate(fact.cond, 1), truncate(fact.left, 1))
			skipped := append(append([]*term{}, rest...), notTerm(truncate(fact.cond, 1)), truncate(fact.right, 1))
			return p.walk(conjoinAll(taken), depth+1) && p.walk(conjoinAll(skipped), depth+1)
		}
	}
	for i, fact := range facts {
		var others *term
		for j, other := range facts {
			if j == i {
				continue
			}
			if others == nil {
				others = other
			} else {
				others = binaryTerm("and", others, other)
			}
		}
		if others != nil {
			facts[i] = p.respell(canonicalMemo(truncate(pruneUnderFactsIn(others, []*term{fact}, cmemo, cbool)[0], 1), cmemo, cbool))
		}
	}
	path = facts[0]
	for _, fact := range facts[1:] {
		if fact.kind == termConst && fact.value&1 == 0 {
			// A conjunct the others refute: the path is infeasible (the
			// executor keeps such ends in the trap disjunction) and traps
			// nowhere.
			return true
		}
		path = binaryTerm("and", path, fact)
	}
	if facts[0].kind == termConst && facts[0].value&1 == 0 {
		return true
	}
	known := newTrapFacts(facts)
	if known.contradictory() {
		return true
	}
	pruned := pruneUnderFactsIn(path, []*term{oak}, cmemo, cbool)[0]
	// The pruner's match is bounded by sameTermBudget. Use full structural
	// identity for conditionals whose page-table indices exceed that limit.
	settled := known.settle(p.respell(canonicalMemo(cmemo.bitOf(pruned), cmemo, cbool)))
	traps := disjunctsOf(p.respell(canonicalMemo(cmemo.bitOf(settled), cmemo, cbool)))
	// A source trap is a conjunction (its guards and the bound); it holds
	// on the path when each conjunct does.
	for _, trap := range traps {
		holds := true
		for _, part := range conjunctsOf(trap) {
			if !known.onPath(part) {
				holds = false
				break
			}
		}
		if holds {
			return true
		}
	}
	// A callee may group its own trapping ends in a disjunction guarded
	// by the call's entry path. Each possible end must reach a source
	// trap under the same entry facts.
	for i, fact := range facts {
		if fact.kind != termBinary || fact.op != "or" || depth >= sourceTrapSplitDepth {
			continue
		}
		parts := disjunctsOf(fact)
		if len(parts) < 2 || len(parts) > p.pathsLeft {
			continue
		}
		alternative := append([]*term{}, facts...)
		for _, part := range parts {
			alternative[i] = truncate(part, 1)
			if !p.walk(conjoinAll(alternative), depth+1) {
				return false
			}
		}
		return true
	}
	if os.Getenv("OAK_VERIFY_TRACE_TRAPS") != "" {
		// The respelled source traps and path facts of an undecided end.
		for _, trap := range traps {
			if trap.kind != termConst {
				fmt.Fprintf(os.Stderr, "  source trap: %s\n", trap)
			}
		}
		for _, fact := range facts {
			if fact.kind != termConst || fact.value != 1 {
				fmt.Fprintf(os.Stderr, "  path fact: %s\n", fact)
			}
		}
	}
	return false
}

// A fact is the low bit of a term. Comparisons produce 0 or 1 at any
// result width, but the operand widths still determine the comparison.
// Intern the exact expression DAG so even large facts compare without
// rendering their diagnostic text (which is truncated for display).
type trapFactNode struct {
	kind              termKind
	name, op, args    string
	width, declared   int
	value             uint64
	left, right, cond int
}

type trapFacts struct {
	nodes          map[trapFactNode]int
	terms          map[*term]int
	predicates     map[*term]int
	holds, refuted map[int]bool
}

func newTrapFacts(facts []*term) *trapFacts {
	f := &trapFacts{nodes: make(map[trapFactNode]int), terms: make(map[*term]int), predicates: make(map[*term]int),
		holds: make(map[int]bool), refuted: make(map[int]bool)}
	for _, fact := range facts {
		f.holds[f.predicate(fact)] = true
		if fact.kind == termBinary && fact.op == "xor" && fact.right.kind == termConst && fact.right.value == 1 {
			f.refuted[f.predicate(fact.left)] = true
		}
		if neg := negatedCmp(fact); neg != nil {
			f.refuted[f.predicate(neg)] = true
		}
	}
	return f
}

func (f *trapFacts) predicate(t *term) int {
	if id := f.predicates[t]; id != 0 {
		return id
	}
	var id int
	switch {
	case t.kind == termCmp:
		id = f.intern(t, 1)
	case t.kind == termConst:
		id = f.nodeID(trapFactNode{kind: termConst, width: 1, value: t.value & 1})
	case t.kind == termBinary && (t.op == "and" || t.op == "or" || t.op == "xor"):
		// Bitwise operators compute bit zero from the operands' bit zero
		// independently of the widths used to carry the result. In
		// particular, reading (word & 1) as a predicate reads word's low bit.
		if t.op == "and" && t.right.kind == termConst && t.right.value&1 != 0 {
			id = f.predicate(t.left)
		} else {
			id = f.nodeID(trapFactNode{kind: termBinary, op: t.op, width: 1,
				left: f.predicate(t.left), right: f.predicate(t.right)})
		}
	default:
		id = f.id(t)
	}
	f.predicates[t] = id
	return id
}

func (f *trapFacts) id(t *term) int {
	if t == nil {
		return 0
	}
	if id := f.terms[t]; id != 0 {
		return id
	}
	id := f.intern(t, t.width)
	f.terms[t] = id
	return id
}

func (f *trapFacts) intern(t *term, width int) int {
	key := trapFactNode{kind: t.kind, name: t.name, op: t.op, width: width, value: t.value,
		left: f.id(t.left), right: f.id(t.right), cond: f.id(t.cond)}
	if t.kind == termParam {
		key.declared = t.declaredWidth()
	}
	if len(t.args) > 0 {
		var args []byte
		for _, arg := range t.args {
			args = binary.AppendUvarint(args, uint64(f.id(arg)))
		}
		key.args = string(args)
	}
	return f.nodeID(key)
}

func (f *trapFacts) nodeID(key trapFactNode) int {
	if id := f.nodes[key]; id != 0 {
		return id
	}
	id := len(f.nodes) + 1
	f.nodes[key] = id
	return id
}

func (f *trapFacts) contradictory() bool {
	for id := range f.refuted {
		if f.holds[id] {
			return true
		}
	}
	return false
}

func (f *trapFacts) onPath(t *term) bool {
	if t.kind == termConst {
		return t.value&1 == 1
	}
	return f.holds[f.predicate(t)]
}

func (f *trapFacts) settle(t *term) *term {
	if len(f.holds) == 0 {
		return t
	}
	boolean := map[*term]bool{}
	memo := map[*term]*term{}
	var walk func(*term) *term
	walk = func(t *term) *term {
		if t == nil {
			return nil
		}
		if done, seen := memo[t]; seen {
			return done
		}
		out := t
		switch t.kind {
		case termIte:
			cond := walk(t.cond)
			switch id := f.predicate(cond); {
			case f.holds[id]:
				out = adaptWidth(walk(t.left), t.width)
			case f.refuted[id] && booleanValued(cond, boolean):
				out = adaptWidth(walk(t.right), t.width)
			default:
				left, right := walk(t.left), walk(t.right)
				if cond != t.cond || left != t.left || right != t.right {
					out = iteTerm(cond, left, right)
				}
			}
		case termBinary:
			if (t.op == "and" || t.op == "or") && (t.width == 1 || booleanValued(t, boolean)) {
				left, right := walk(t.left), walk(t.right)
				value := func(x *term) *term {
					id := f.predicate(x)
					if f.holds[id] {
						return constTerm(1, x.width)
					}
					if f.refuted[id] {
						return constTerm(0, x.width)
					}
					return x
				}
				left, right = value(left), value(right)
				if left != t.left || right != t.right {
					out = binaryTerm(t.op, left, right)
				}
			} else {
				left, right := walk(t.left), walk(t.right)
				if left != t.left || right != t.right {
					out = binaryTerm(t.op, left, right)
				}
			}
		case termApply:
			args, changed := rewriteTermArgs(t.args, walk)
			if changed {
				out = applyTerm(t.name, t.width, args...)
			}
		}
		memo[t] = out
		return out
	}
	return walk(t)
}

// disjunctsOf flattens a Boolean or-chain; conjunctsOf an and-chain (a
// Boolean read at a wider width, `(a and b) and c` over comparisons,
// flattens the same).
func disjunctsOf(t *term) []*term { return booleanParts(t, "or") }

func conjunctsOf(t *term) []*term { return booleanParts(t, "and") }

func booleanParts(t *term, op string) []*term {
	var parts []*term
	seen, boolean := map[*term]bool{}, map[*term]bool{}
	var walk func(*term)
	walk = func(t *term) {
		if seen[t] {
			return // repeating a Boolean operand does not change and/or
		}
		seen[t] = true
		if t.kind == termBinary && t.op == op && booleanValued(t, boolean) {
			walk(t.left)
			walk(t.right)
		} else {
			parts = append(parts, t)
		}
	}
	walk(t)
	return parts
}

// conjoinAll is the and-chain of the terms (1 for none).
func conjoinAll(terms []*term) *term {
	var out *term
	for _, t := range terms {
		if out == nil {
			out = t
		} else {
			out = binaryTerm("and", out, t)
		}
	}
	if out == nil {
		return constTerm(1, 1)
	}
	return out
}

// trapDisjuncts splits `and(or(a, or(b, c)), n)` into `and(a, n)`,
// `and(b, n)`, `and(c, n)`: the machine trap's or-chain of trapping ends
// distributed over the negated Oak traps. A term of another shape is its
// own single case.
func trapDisjuncts(bad *term) []*term {
	if bad.kind != termBinary || bad.op != "and" {
		return []*term{bad}
	}
	trap, rest := bad.left, bad.right
	var ends []*term
	seen := map[*term]bool{}
	var walk func(t *term)
	walk = func(t *term) {
		if seen[t] {
			return
		}
		seen[t] = true
		if t.kind == termBinary && t.op == "or" {
			walk(t.left)
			walk(t.right)
			return
		}
		ends = append(ends, t)
	}
	walk(trap)
	if len(ends) == 1 && ends[0] == trap {
		return []*term{bad}
	}
	out := make([]*term, len(ends))
	for k, end := range ends {
		out[k] = binaryTerm("and", end, rest)
	}
	return out
}
