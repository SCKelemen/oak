package asm

import (
	"fmt"
	"strings"
	"testing"
)

func TestDecideEqualProvesStructuralAndWordLevelBeforeBDDs(t *testing.T) {
	sig, err := parseSignature("mul_eq: (x, y, z: u64) -> u64")
	if err != nil {
		t.Fatal(err)
	}
	lo := newLowering(sig)
	x, y, z := paramTerm("x", 64), paramTerm("y", 64), paramTerm("z", 64)

	// Masked/adapted 64-bit product: structurally equivalent via termEquivalent.
	// Previously decideEqual burned 2M BDD nodes across every variable order
	// before calling termEquivalent.
	asmMasked := binaryTerm("and", binaryTerm("mul", binaryTerm("and", x, constTerm(mask(64), 64)), y), constTerm(mask(64), 64))
	oakPlain := binaryTerm("mul", x, y)
	verdict := decideEqual(&Function{Name: "mul_masked"}, lo, asmMasked, oakPlain, 64, "")
	if verdict.Kind != VerdictProven || !strings.Contains(verdict.Message, "the same term on both sides") {
		t.Fatalf("masked 64-bit product must prove structurally, got %s: %s", verdict.Kind, verdict.Message)
	}

	// 32-bit sign-extension shift-pair wrapping a 64-bit product (RV64 sext.w idiom)
	// compared at 32 bits must also prove via termEquivalent with zero BDD nodes.
	sig32, err := parseSignature("mul32: (a, b: u32) -> u32")
	if err != nil {
		t.Fatal(err)
	}
	lo32 := newLowering(sig32)
	a64, b64 := paramTerm("a", 64), paramTerm("b", 64)
	a32, b32 := paramTerm("a", 32), paramTerm("b", 32)
	sextProd := binaryTerm("sar", binaryTerm("shl", binaryTerm("mul", a64, b64), constTerm(32, 64)), constTerm(32, 64))
	verdict32 := decideEqual(&Function{Name: "mul_sext32"}, lo32, sextProd, binaryTerm("mul", a32, b32), 32, "")
	if verdict32.Kind != VerdictProven || strings.Contains(verdict32.Message, "BDD nodes") {
		t.Fatalf("sext-wrapped 32-bit product must prove before BDDs, got %s: %s", verdict32.Kind, verdict32.Message)
	}

	// Commuted/distributed 64-bit polynomial (e.g. madd vs mul+add):
	// proves via wordsEqual in zero BDD nodes instead of hitting the 2M budget.
	asmPoly := binaryTerm("add", binaryTerm("mul", y, x), binaryTerm("mul", z, x))
	oakPoly := binaryTerm("mul", x, binaryTerm("add", y, z))
	verdictPoly := decideEqual(&Function{Name: "mul_dist64"}, lo, asmPoly, oakPoly, 64, "")
	if verdictPoly.Kind != VerdictProven || !strings.Contains(verdictPoly.Message, "word-level normal form") {
		t.Fatalf("distributed 64-bit product must prove via word-level normal form, got %s: %s", verdictPoly.Kind, verdictPoly.Message)
	}

	// Soundness: an unequal 64-bit product must still be refuted as a mismatch.
	wrong := decideEqual(&Function{Name: "mul_wrong"}, lo, binaryTerm("add", oakPlain, constTerm(1, 64)), oakPlain, 64, "")
	if wrong.Kind != VerdictMismatch {
		t.Fatalf("unequal 64-bit product must be refuted, got %s: %s", wrong.Kind, wrong.Message)
	}
}

func TestWordLevelSoundnessEdgeCases(t *testing.T) {
	x := paramTerm("x", 32)

	// Two select terms with distinct non-linear index trees exceeding String()'s
	// 400-node diagnostic budget must NOT collide in wordsEqual.
	buildIndex := func(leaf uint64) *term {
		cur := binaryTerm("xor", x, constTerm(1, 32))
		for i := 0; i < 420; i++ {
			cur = binaryTerm("xor", cur, constTerm(uint64(i+2), 32))
		}
		return binaryTerm("xor", cur, constTerm(leaf, 32))
	}
	selA := selectTerm("buf", buildIndex(7), 32)
	selB := selectTerm("buf", buildIndex(9), 32)
	if wordsEqual(selA, selB, 32) {
		t.Fatal("select terms with distinct >400-node index expressions must not equate")
	}
	if !wordsEqual(selA, selectTerm("buf", buildIndex(7), 32), 32) {
		t.Fatal("select terms with identical >400-node index expressions must equate")
	}

	// Mixed-width eq comparisons must not swap operands asymmetrically.
	cmpA := &term{kind: termCmp, width: 1, op: "eq", left: paramTerm("a", 32), right: paramTerm("b", 16)}
	cmpB := &term{kind: termCmp, width: 1, op: "eq", left: paramTerm("b", 16), right: paramTerm("a", 32)}
	if wordsEqual(cmpA, cmpB, 1) {
		t.Fatal("mixed-width eq comparisons must not commute in wordNormalizer")
	}

	// Quantifiers with different binder widths must not collide.
	q8 := &term{kind: termQuant, width: 1, op: "forall", name: "k", value: 8, left: cmpTerm("eq", paramTerm("k", 16), paramTerm("k", 16))}
	q16 := &term{kind: termQuant, width: 1, op: "forall", name: "k", value: 16, left: cmpTerm("eq", paramTerm("k", 16), paramTerm("k", 16))}
	if wordsEqual(q8, q16, 1) {
		t.Fatal("quantifiers with different binder widths must not equate")
	}

	// Narrow inner shift in stripLowMask must not strip across a narrower shl width.
	narrowShl := &term{kind: termBinary, width: 32, op: "shl", left: paramTerm("w", 64), right: constTerm(8, 32)}
	wideShr := &term{kind: termBinary, width: 64, op: "shr", left: narrowShl, right: constTerm(8, 64)}
	if termsEquivalent(wideShr, paramTerm("w", 64), 32) {
		t.Fatal("stripLowMask must not strip shift pair when inner shl is narrower than outer shr")
	}
}

func TestConjoinConsistencyRelevanceAndSoundness(t *testing.T) {
	// 1. Irrelevant selects / applications must add zero BDD nodes.
	names := []string{"x", "y"}
	widths := map[string]int{"x": 8, "y": 8}
	bl := newBlaster(names, widths)
	for i := 0; i < 16; i++ {
		app := applyTerm("heavy_fn", 64, binaryTerm("add", paramTerm("x", 8), constTerm(uint64(i), 8)), paramTerm("y", 8))
		if bl.blast(app) == nil {
			t.Fatal("unexpected budget exhaustion blasting unrelated applications")
		}
	}
	target := bl.blast(cmpTerm("ne", paramTerm("x", 8), paramTerm("y", 8)))[0]
	beforeNodes := len(bl.bdd.nodes)
	after := bl.conjoinConsistency(target)
	if after != target || len(bl.bdd.nodes) != beforeNodes {
		t.Fatalf("unrelated applications modified target (%d -> %d) or grew BDD (%d -> %d)", target, after, beforeNodes, len(bl.bdd.nodes))
	}

	// 2. Direct Ackermann consistency: (i == j) && (buf[i] != buf[j]) must collapse to false.
	bl2 := newBlaster([]string{"i", "j"}, map[string]int{"i": 8, "j": 8})
	cond := binaryTerm("and",
		cmpTerm("eq", paramTerm("i", 8), paramTerm("j", 8)),
		cmpTerm("ne", selectTerm("buf", paramTerm("i", 8), 8), selectTerm("buf", paramTerm("j", 8), 8)),
	)
	target2 := bl2.blast(cond)[0]
	if target2 == bddFalse {
		t.Fatal("expected non-false target before Ackermann consistency")
	}
	if got := bl2.conjoinConsistency(target2); got != bddFalse {
		t.Fatalf("relevant Ackermann consistency must collapse to false, got %d", got)
	}

	// 3. Transitive / nested reads: (i == j && buf[i] == k && buf[buf[i]] != buf[k]) -> false.
	bl3 := newBlaster([]string{"i", "j", "k"}, map[string]int{"i": 8, "j": 8, "k": 8})
	nested := binaryTerm("and",
		binaryTerm("and",
			cmpTerm("eq", paramTerm("i", 8), paramTerm("j", 8)),
			cmpTerm("eq", selectTerm("buf", paramTerm("i", 8), 8), paramTerm("k", 8)),
		),
		cmpTerm("ne",
			selectTerm("buf", selectTerm("buf", paramTerm("j", 8), 8), 8),
			selectTerm("buf", paramTerm("k", 8), 8),
		),
	)
	target3 := bl3.blast(nested)[0]
	if got := bl3.conjoinConsistency(target3); got != bddFalse {
		t.Fatalf("nested select consistency closure must collapse to false, got %d", got)
	}

	// 4. Counterexample extraction prioritizes relevant selects over earlier irrelevant ones.
	bl4 := newBlaster([]string{"i", "j"}, map[string]int{"i": 8, "j": 8})
	_ = bl4.blast(selectTerm("buf", paramTerm("j", 8), 8)) // irrelevant select at index j (defaults to 0) first
	rel := bl4.blast(binaryTerm("and",
		cmpTerm("eq", paramTerm("i", 8), constTerm(0, 8)),
		cmpTerm("eq", selectTerm("buf", paramTerm("i", 8), 8), constTerm(7, 8)),
	))[0]
	rel = bl4.conjoinConsistency(rel)
	env := bl4.counterexampleOf(rel)
	if env["i"] != 0 || env["buf[0]"] != 7 {
		t.Fatalf("counterexampleOf must record relevant select value 7 at buf[0], got %v", env)
	}
}

func TestImpliesEqualUnderRefutesConcretelyBeforeConsistency(t *testing.T) {
	widths := map[string]int{"x": 32, "y": 32}
	names := []string{"x", "y"}
	// Premise mentions multiple 64-bit applications so blasting premise is cheap,
	// while Ackermann consistency across them would explode past a tight budget;
	// a concrete satisfying path refutes premise -> (a == b) before consistency.
	premise := cmpTerm("lo", paramTerm("x", 32), constTerm(100, 32))
	for i := 0; i < 4; i++ {
		app := applyTerm("opaque_step", 64, binaryTerm("add", paramTerm("x", 32), constTerm(uint64(i), 32)), paramTerm("y", 32))
		premise = binaryTerm("and", premise, cmpTerm("ne", app, constTerm(uint64(i+1), 64)))
	}
	a := cmpTerm("lo", paramTerm("x", 32), constTerm(50, 32))
	b := cmpTerm("lo", paramTerm("x", 32), constTerm(60, 32))
	bl := newBlaster(names, widths)
	bl.withBudget(50000)
	holds, decided := impliesEqualUnder(bl, premise, a, b, 1)
	if !decided || holds {
		t.Fatalf("expected concrete refutation before consistency blowup, got holds=%v decided=%v (nodes=%d)", holds, decided, len(bl.bdd.nodes))
	}
}

func TestTermEvaluatorSharedGenerationMatchesEval(t *testing.T) {
	x, y := paramTerm("x", 32), paramTerm("y", 32)
	shared := binaryTerm("xor", binaryTerm("add", x, y), binaryTerm("mul", x, constTerm(3, 32)))
	domain := cmpTerm("lo", x, constTerm(1000, 32))
	a := iteTerm(cmpTerm("eq", binaryTerm("and", shared, constTerm(1, 32)), constTerm(0, 32)),
		binaryTerm("add", shared, selectTerm("arr", y, 32)),
		applyTerm("f", 32, shared, y),
	)
	b := binaryTerm("sub", a, shared)
	ev := newTermEvaluator(a, b, domain)
	for i := uint64(0); i < 64; i++ {
		env := map[string]uint64{
			"x": i * 37,
			"y": i * 11,
		}
		ev.begin()
		gotDom, gotA, gotB := ev.eval(domain, env), ev.eval(a, env), ev.eval(b, env)
		if gotDom != domain.eval(env) || gotA != a.eval(env) || gotB != b.eval(env) {
			t.Fatalf("input %d: shared generation (%d,%d,%d) != direct (%d,%d,%d)",
				i, gotDom, gotA, gotB, domain.eval(env), a.eval(env), b.eval(env))
		}
	}
}

func TestCollectTargetsFindsOffsetComparisons(t *testing.T) {
	filled := paramTerm("state.filled", 32)
	cmp1 := cmpTerm("ls", binaryTerm("add", filled, constTerm(1, 32)), constTerm(56, 32))
	cmp2 := cmpTerm("eq", binaryTerm("sub", paramTerm("n", 32), constTerm(2, 32)), constTerm(10, 32))
	var targets []comparisonTarget
	seen := map[*term]bool{}
	collectTargets(binaryTerm("and", cmp1, cmp2), &targets, seen)
	want := map[comparisonTarget]bool{
		{name: "state.filled", value: 55}: true,
		{name: "n", value: 12}:            true,
	}
	for _, target := range targets {
		delete(want, target)
	}
	if len(want) != 0 {
		t.Fatalf("missing expected offset targets %v; got %v", want, targets)
	}
}

func TestVerifyTrapDomainShortCircuitsEquivalentTraps(t *testing.T) {
	decl := "guarded_mul: (a, b: u64, s: []u64) -> u64"
	sig, err := parseSignature(decl)
	if err != nil {
		t.Fatal(err)
	}
	spec, err := parseSignatureWithBody(decl + " = { s[u32(a * b)] }")
	if err != nil {
		t.Fatal(err)
	}
	fn := &Function{Name: "guarded_mul", Arch: ArchArm64, Signature: sig}
	// Construct a machine trap structurally equivalent to Oak's index guard
	// `truncate(a * b, 32) >= len(s)` up to a covering mask on a*b.
	a64, b64 := paramTerm("a", 64), paramTerm("b", 64)
	maskedProd := binaryTerm("and", binaryTerm("mul", a64, b64), constTerm(0xffffffff, 64))
	exec := &pathExecutor{
		hasResult: true,
		trap:      cmpTerm("hs", truncate(maskedProd, 32), paramTerm("len(s)", 32)),
	}
	proven := Verdict{Kind: VerdictProven, Message: fmt.Sprintf("asm unit %s: proven", fn.Name)}
	got := verifyTrapDomain(fn, sig, spec.Body, exec, proven)
	if got.Kind != VerdictProven {
		t.Fatalf("structurally equivalent trap domain must remain proven, got %s: %s", got.Kind, got.Message)
	}
}
