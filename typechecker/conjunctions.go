package typechecker

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/internal/stats"
)

// conditionDerivations counts the conditions whose facts were derived
// (factsFromConditionAs): each comparison, each Bool binding, each
// conjunction. Like generalizationWalks, the count depends on the program
// and not on the machine, so a test holds the derivations of a line of
// `&&` to the length of the line without timing anything. It is one of
// the process's counters (internal/stats).
var conditionDerivations = &stats.ConditionDerivations

// The facts of a conjunction, kept from one derivation to the next
// (typechecker/extents.go, factsFromConditionAs).
//
// `a && b && c` is `(a && b) && c`: a line of `&&` is a tree as deep as the
// line is long, with every operand but the first on the right of its own
// node. The right operand of each node is checked under the facts its left
// operand establishes (docs/spec/50-borrowing.md, "Extent facts and
// proof-based bounds-check elision": a conjunction contributes every fact
// of both sides), and those are the facts of the whole line before it.
// Derived from the line each time, they were derived for every node of
// it, and each derivation walked the line again for the names it assigns:
// 1,000 operands took two seconds and 3,200 more than a minute, the cube
// of the line.
//
// The facts of the line up to an operand are the facts of the line up to
// the operand before it, and what that operand adds under them. So the
// derivation of a conjunction is kept, and the conjunction around it
// takes it from there instead of deriving it again. What is kept is a
// derivation with nothing earlier and nothing invalidated, which is the
// one enterFactScope asks for; it is kept with the state it was made in,
// and is given out only in that state:
//
//   - the scope is the same one (the names a fact mentions are resolved
//     in it);
//   - the facts in force are the same ones: as many as there were, and
//     none of them killed, revived, hidden or replaced since. Every change
//     to a fact in force forgets what is kept, and so does a pop below
//     the facts a kept derivation stood on. A push and its pop above them
//     change nothing below, which is the check of the right operand
//     between two derivations.
//
// A derivation is given out once, to the conjunction that holds it on its
// left, and belongs to that conjunction from then on: its lists are
// extended in place. No other reader is given a list it could extend
// (factsFromConditionIn).
type conjunction struct {
	facts []extentFact
	pairs []indexPair
	// assigned is what assignedNames collects from the conjunction, and
	// recognized what it reports: a conjunction with a node of a kind the
	// walk does not know establishes nothing.
	assigned   map[string]bool
	recognized bool
	// calls is what containsProgramCall reports of the conjunction, asked
	// only where the program has global index names (callsKnown).
	calls, callsKnown bool
	// The state the derivation was made in.
	scope *TypeEnvironment
	base  int
}

// keptConjunctions are the derivations kept, by the node of the
// conjunction, and the largest number of facts any of them stood on.
type keptConjunctions struct {
	kept  map[*ast.InfixExpression]*conjunction
	above int
	// off keeps nothing, so that every conjunction is derived from its
	// line: what the tests compare the kept derivations with.
	off bool
}

// keepConjunction keeps the derivation of a conjunction made with nothing
// earlier and nothing invalidated.
func (tc *TypeChecker) keepConjunction(node *ast.InfixExpression, plain bool, derived *conjunction) {
	if !plain || tc.conjunctions.off {
		return
	}
	derived.scope, derived.base = tc.env, len(tc.extentFacts)
	if tc.conjunctions.kept == nil {
		tc.conjunctions.kept = make(map[*ast.InfixExpression]*conjunction)
	}
	tc.conjunctions.kept[node] = derived
	if derived.base > tc.conjunctions.above {
		tc.conjunctions.above = derived.base
	}
}

// keptConjunction gives out the derivation kept for a condition, if it was
// made in the state the checker is in, and keeps it no longer. needsCalls
// asks for one that knows whether the conjunction calls a program function.
func (tc *TypeChecker) keptConjunction(cond ast.Expression, plain, needsCalls bool) *conjunction {
	node, isInfix := cond.(*ast.InfixExpression)
	if !plain || !isInfix || len(tc.conjunctions.kept) == 0 {
		return nil
	}
	derived, kept := tc.conjunctions.kept[node]
	if !kept {
		return nil
	}
	delete(tc.conjunctions.kept, node)
	if derived.scope != tc.env || derived.base != len(tc.extentFacts) || (needsCalls && derived.recognized && !derived.callsKnown) {
		return nil
	}
	return derived
}

// dropConjunction keeps the derivation of a condition no longer: the
// conjunction that holds it on its left has its lists and extends them.
func (tc *TypeChecker) dropConjunction(cond ast.Expression) {
	if node, isInfix := cond.(*ast.InfixExpression); isInfix && len(tc.conjunctions.kept) != 0 {
		delete(tc.conjunctions.kept, node)
	}
}

// forgetConjunctions forgets every derivation kept: a fact in force has
// changed, or the facts one of them stood on are gone.
func (tc *TypeChecker) forgetConjunctions() {
	if len(tc.conjunctions.kept) != 0 {
		clear(tc.conjunctions.kept)
	}
	tc.conjunctions.above = 0
}
