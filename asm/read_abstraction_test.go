package asm

import "testing"

// pageStep builds the third loop of a page probe as the loop proof meets
// it: the Oak side's next value of the lower bound `a` and the machine's,
// both over the one read `keys[(lo - 1) * 512 + m]`, m the midpoint. The
// machine side takes its second arm under the given condition code.
func pageStep(machineCode string) (oak, machine, index *term) {
	lo, a, b, p := paramTerm("loop2.lo", 32), paramTerm("loop3.a", 32), paramTerm("loop3.b", 32), paramTerm("loop1.p", 32)
	mid := binaryTerm("add", a, binaryTerm("shr", binaryTerm("sub", b, a), constTerm(1, 32)))
	index = binaryTerm("add", binaryTerm("shl", binaryTerm("sub", lo, constTerm(1, 32)), constTerm(9, 32)), mid)
	key, target := selectTerm("keys", index, 64), selectTerm("probes", p, 64)
	next := binaryTerm("add", mid, constTerm(1, 32))
	oak = iteTerm(cmpTerm("eq", key, target), a, iteTerm(cmpTerm("lo", key, target), next, a))
	machine = iteTerm(cmpTerm(machineCode, key, target), a, next)
	return oak, machine, index
}

func loopBudgetForTest() *nodeBudget {
	return &nodeBudget{remaining: loopProofNodeBudget, loop: true}
}

// The page probe's step is proven with its reads as unknowns, where the
// read's index — a word shifted by nine added to a midpoint — has no
// diagram within a shortcut's allowance.
func TestReadAbstractionProvesAStepOverACostlyIndex(t *testing.T) {
	widthOf := func(string) int { return 32 }
	oak, machine, index := pageStep("hs")

	probe := newBlaster([]string{"loop2.lo", "loop3.a", "loop3.b"}, map[string]int{"loop2.lo": 32, "loop3.a": 32, "loop3.b": 32})
	probe.bdd = newBDD(optimisticNodeBudget)
	if bits := probe.blast(index); bits != nil && !probe.bdd.exceeded {
		t.Fatalf("the index was expected to exceed %d diagram nodes (it took %d): the fixture no longer shows the case", optimisticNodeBudget, len(probe.bdd.nodes))
	}

	budget := loopBudgetForTest()
	holds, decided := impliesEqualWithin(constTerm(1, 1), oak, machine, widthOf, budget)
	if !decided || !holds {
		t.Fatalf("the step must be proven with its reads as unknowns: holds=%v decided=%v", holds, decided)
	}
	if spent := loopProofNodeBudget - budget.remaining; spent > loopDecisionNodeBudget {
		t.Fatalf("the proof spent %d nodes, more than one implication's allowance of %d: the abstraction did not decide it", spent, loopDecisionNodeBudget)
	}
	// The decision holds every time it is made. (What it is charged is not
	// one number: the variable orders race, and the proof pays the largest
	// diagram among them when the first one answers.)
	for round := 0; round < 8; round++ {
		again := loopBudgetForTest()
		oak, machine, _ := pageStep("hs")
		if holds, decided := impliesEqualWithin(constTerm(1, 1), oak, machine, widthOf, again); !decided || !holds {
			t.Fatalf("round %d: the step must be proven every time: holds=%v decided=%v", round, holds, decided)
		}
		if spent := loopProofNodeBudget - again.remaining; spent > loopDecisionNodeBudget {
			t.Fatalf("round %d: the proof spent %d nodes, more than one implication's allowance of %d", round, spent, loopDecisionNodeBudget)
		}
	}
}

// A wrong machine step — the arm taken on `>` where the body takes it on
// `>=`, so the two differ when the key is the target, and the other
// codes likewise — is not proven.
func TestReadAbstractionDoesNotProveAWrongStep(t *testing.T) {
	widthOf := func(string) int { return 32 }
	for _, code := range []string{"hi", "lo", "ls", "eq", "ne"} {
		oak, machine, _ := pageStep(code)
		if holds, decided := impliesEqualWithin(constTerm(1, 1), oak, machine, widthOf, loopBudgetForTest()); decided && holds {
			t.Fatalf("a machine step under %q differs from the body's and must not be proven", code)
		}
		if impliesEqualReadsAbstracted(constTerm(1, 1), oak, machine, widthOf, loopBudgetForTest(), 0) {
			t.Fatalf("the abstraction must not hold for a machine step under %q", code)
		}
	}
}

// Reads at different index terms are different unknowns: the abstraction
// never proves two of them equal, and it never refutes — an implication
// that holds only because the indices are equal is left to the diagrams,
// which prove it.
func TestReadAbstractionKeepsReadsApart(t *testing.T) {
	widthOf := func(string) int { return 32 }
	i, j := paramTerm("i", 32), paramTerm("j", 32)
	atI, atJ := selectTerm("keys", i, 64), selectTerm("keys", j, 64)

	abstracted, ok := abstractReads(atI, atJ, selectTerm("keys", paramTerm("i", 32), 64), selectTerm("probes", i, 64), selectTerm("keys", i, 32))
	if !ok {
		t.Fatal("reads must be abstracted")
	}
	names := map[string]bool{}
	for _, u := range abstracted.terms {
		if u.kind != termParam {
			t.Fatalf("a read must become an unknown, got %s", u)
		}
		names[u.name] = true
	}
	if abstracted.terms[0].name == abstracted.terms[1].name {
		t.Fatal("reads at different indices must be different unknowns")
	}
	if abstracted.terms[0].name != abstracted.terms[2].name {
		t.Fatal("reads at one index term must be one unknown")
	}
	if len(names) != 4 {
		t.Fatalf("another span and another width are other unknowns: %d distinct of 5 reads, want 4", len(names))
	}

	if impliesEqualReadsAbstracted(constTerm(1, 1), atI, atJ, widthOf, loopBudgetForTest(), 0) {
		t.Fatal("keys[i] = keys[j] must not hold under the abstraction")
	}
	if holds, decided := impliesEqualWithin(constTerm(1, 1), atI, atJ, widthOf, loopBudgetForTest()); decided && holds {
		t.Fatal("keys[i] = keys[j] must not be proven")
	}
	same := truncate(cmpTerm("eq", i, j), 1)
	if impliesEqualReadsAbstracted(same, atI, atJ, widthOf, loopBudgetForTest(), 0) {
		t.Fatal("the abstraction knows nothing of the indices and must not prove i = j → keys[i] = keys[j]")
	}
	if holds, decided := impliesEqualWithin(same, atI, atJ, widthOf, loopBudgetForTest()); !decided || !holds {
		t.Fatalf("i = j → keys[i] = keys[j] holds and the diagrams must still prove it: holds=%v decided=%v", holds, decided)
	}
}

// The rule applies to a loop proof's implications only, and not at all
// beneath a quantifier, where a read has no single value.
func TestReadAbstractionRefusals(t *testing.T) {
	widthOf := func(string) int { return 32 }
	i := paramTerm("i", 32)
	read := selectTerm("keys", i, 64)
	if _, ok := abstractReads(constTerm(1, 1), i, binaryTerm("add", i, constTerm(1, 32))); ok {
		t.Fatal("terms without reads have nothing to abstract")
	}
	bound := paramTerm("q", 8)
	all := quantTerm("forall", "q", 8, cmpTerm("eq", selectTerm("keys", zeroExtend(bound, 32), 64), constTerm(0, 64)), bound)
	if _, ok := abstractReads(all, read, read); ok {
		t.Fatal("a read beneath a quantifier must not be abstracted")
	}
	if _, ok := abstractReads(paramTerm(readUnknownPrefix+"0", 64), read); ok {
		t.Fatal("a parameter spelled like an unknown must refuse the abstraction")
	}
	oak, machine, _ := pageStep("hs")
	if impliesEqualReadsAbstracted(constTerm(1, 1), oak, machine, widthOf, &nodeBudget{remaining: loopProofNodeBudget}, 0) {
		t.Fatal("a straight-line decision's budget must not take the rule")
	}
	if impliesEqualReadsAbstracted(constTerm(1, 1), oak, machine, widthOf, nil, 0) {
		t.Fatal("a decision without a budget must not take the rule")
	}
}
