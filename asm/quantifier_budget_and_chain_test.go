package asm

import (
	"fmt"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/ast"
)

func TestTermEvaluatorQuantifierBudgetSoundness(t *testing.T) {
	a := paramTerm("a@q1", 8)
	b := paramTerm("b@q2", 8)
	y := paramTerm("y", 32)

	// True forall over u8 requires 256 iterations; a budget of 16 must abort
	// cleanly without caching a bogus 0 or leaving the bound variable in env.
	taut := quantTerm("forall", "a@q1", 8, cmpTerm("eq", a, a), a)
	ev := newTermEvaluator(taut)
	ev.quantBudget = 16
	env := map[string]uint64{"y": 42}
	if _, completed := ev.evaluateBounded(taut, env); completed {
		t.Fatal("expected forall u8 to abort under 16-step budget")
	}
	if _, leaked := env["a@q1"]; leaked {
		t.Fatal("bound variable leaked into env after budget abort")
	}
	if ev.quantSteps != 16 {
		t.Fatalf("quantSteps = %d, want 16", ev.quantSteps)
	}

	// False forall failing at a = 5 completes in 6 steps within a 16-step budget.
	refutable := quantTerm("forall", "a@q1", 8, cmpTerm("lo", a, constTerm(5, 8)), a)
	ev2 := newTermEvaluator(refutable)
	ev2.quantBudget = 16
	val, completed := ev2.evaluateBounded(refutable, env)
	if !completed || val != 0 {
		t.Fatalf("refutable forall = (%d, %v), want (0, true)", val, completed)
	}
	if ev2.quantSteps != 6 {
		t.Fatalf("quantSteps = %d, want 6", ev2.quantSteps)
	}

	// Existential satisfied at a = 5 completes in 6 steps within a 16-step budget.
	witnessed := quantTerm("exists", "a@q1", 8, cmpTerm("eq", a, constTerm(5, 8)), a)
	ev3 := newTermEvaluator(witnessed)
	ev3.quantBudget = 16
	val, completed = ev3.evaluateBounded(witnessed, env)
	if !completed || val != 1 {
		t.Fatalf("witnessed exists = (%d, %v), want (1, true)", val, completed)
	}
	if ev3.quantSteps != 6 {
		t.Fatalf("quantSteps = %d, want 6", ev3.quantSteps)
	}

	// Nested forall u8 exists u8 aborts cleanly at exact budget with no env leak.
	sum := binaryTerm("and", binaryTerm("add", zeroExtend(a, 32), zeroExtend(b, 32)), constTerm(255, 32))
	rhs := binaryTerm("and", y, constTerm(255, 32))
	nested := quantTerm("forall", "a@q1", 8, quantTerm("exists", "b@q2", 8, cmpTerm("eq", sum, rhs), b), a)
	ev4 := newTermEvaluator(nested)
	ev4.quantBudget = 64
	if _, completed := ev4.evaluateBounded(nested, env); completed {
		t.Fatal("expected nested forall u8 exists u8 to abort under 64-step budget")
	}
	if _, leakedA := env["a@q1"]; leakedA {
		t.Fatal("outer binder leaked after nested abort")
	}
	if _, leakedB := env["b@q2"]; leakedB {
		t.Fatal("inner binder leaked after nested abort")
	}
	if ev4.quantSteps != 64 {
		t.Fatalf("nested quantSteps = %d, want 64", ev4.quantSteps)
	}
}

func TestDecideTheoremBoundedQuantifierWitnessSoundness(t *testing.T) {
	cases := []struct {
		name string
		src  string
		want DecisionKind
	}{
		{
			name: "q2b_32_true",
			src:  "p: theorem (y: u32) { forall (a: u8) { exists (b: u8) { (u32(a) + u32(b)) & u32(255) == (y & u32(255)) } } }",
			want: DecisionProven,
		},
		{
			name: "q3_32_true",
			src:  "p: theorem (y: u32) { forall (a: u8) { forall (c: u8) { exists (b: u8) { (u32(a) + u32(b) + u32(c)) & u32(255) == (y & u32(255)) } } } }",
			want: DecisionProven,
		},
		{
			name: "q2_16_true",
			src:  "p: theorem (y: u32) { forall (a: u16) { exists (b: u16) { (u32(a) + u32(b)) & u32(65535) == (y & u32(65535)) } } }",
			want: DecisionProven,
		},
		{
			name: "false_witness_fast",
			src:  "p: theorem (y: u32) { forall (a: u8) { (u32(a) + y) != u32(5) } }",
			want: DecisionRefuted,
		},
		{
			name: "false_bdd_u16_outside_witness_grid",
			src:  "p: theorem (y: u32) { forall (a: u16) { exists (b: u16) { (u32(a) + u32(b)) & u32(65535) == (y & u32(65535)) } } && y != u32(12345) }",
			want: DecisionRefuted,
		},
		{
			name: "false_bdd_triple_u8_outside_witness_grid",
			src:  "p: theorem (y: u32) { forall (a: u8) { forall (c: u8) { exists (b: u8) { (u32(a) + u32(b) + u32(c)) & u32(255) == (y & u32(255)) } } } && y != u32(54321) }",
			want: DecisionRefuted,
		},
		{
			name: "false_bdd_deep_quantifier_counterexample",
			src:  "p: theorem (y: u32) { forall (a: u16) { exists (b: u16) { (u32(a) + u32(b)) & u32(65535) == (y & u32(65535)) && a != u16(50000) } } }",
			want: DecisionRefuted,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			sig, err := parseSignatureWithBody(tc.src)
			if err != nil {
				t.Fatal(err)
			}
			start := time.Now()
			dec := DecideTheorem(sig, nil)
			elapsed := time.Since(start)
			if dec.Kind != tc.want {
				t.Fatalf("got %v (%s), want %v (elapsed %v)", dec.Kind, dec.Message, tc.want, elapsed)
			}
			if elapsed > 2*time.Second {
				t.Fatalf("quantified theorem took %v, expected bounded fast decision", elapsed)
			}
		})
	}
}

func TestDecideBlastedUninterpretedQuantifierFailsClosedOnConfirmBudget(t *testing.T) {
	// A true theorem combining an uninterpreted division term (which BDDs
	// abstract as a fresh variable) and a large u16 quantifier: when BDD finds
	// an abstraction-only countermodel and bounded confirmation aborts on the
	// quantifier budget, decideBlasted MUST fail closed (DecisionUndecided) and
	// NEVER falsely refute.
	y := paramTerm("y", 32)
	a := paramTerm("a@q1", 16)
	quant := quantTerm("forall", "a@q1", 16, cmpTerm("eq", a, a), a)
	udiv := floatTerm("udiv", 32, y, constTerm(3, 32))
	// True for all y: quant && (udiv(y, 3) <= y), but without unsignedDivisionFacts
	// the blaster treats udiv(y, 3) as unconstrained so bits[0] != bddTrue.
	claim := binaryTerm("and", quant, cmpTerm("ls", udiv, y))
	lowered := &loweredTheorem{
		claim:  claim,
		names:  []string{"y", "a@q1"},
		widths: map[string]int{"y": 32, "a@q1": 16},
		formats: map[string]LeafFormat{
			"y":    {Width: 32},
			"a@q1": {Width: 16},
		},
	}
	bl := newBlaster(lowered.names, lowered.widths)
	ev := newTermEvaluator(claim)
	dec, exceeded := decideBlasted(bl, lowered, nil, claim, lowered.names, ev)
	if exceeded {
		t.Fatal("unexpected BDD budget exhaustion on simple uninterpreted + quant term")
	}
	if dec.Kind != DecisionUndecided {
		t.Fatalf("unconfirmed uninterpreted countermodel under aborted quantifier must stay undecided, got %v: %s", dec.Kind, dec.Message)
	}
}

func TestCanonicalItePolarityAndEquivalence(t *testing.T) {
	y := paramTerm("y", 64)
	k := constTerm(100000, 64)
	sub := binaryTerm("sub", y, k)

	pairs := [][2]string{
		{"hi", "ls"},
		{"hs", "lo"},
		{"cs", "cc"},
		{"eq", "ne"},
		{"ge", "lt"},
		{"gt", "le"},
		{"mi", "pl"},
		{"vs", "vc"},
		{"add:eq", "add:ne"},
		{"and:eq", "and:ne"},
	}
	for _, pair := range pairs {
		iteA := iteTerm(cmpTerm(pair[0], y, k), sub, y)
		iteB := iteTerm(cmpTerm(pair[1], y, k), y, sub)
		if !termsEquivalent(iteA, iteB, 64) {
			t.Fatalf("termsEquivalent failed for complementary pair (%s, %s)", pair[0], pair[1])
		}
		if !wordsEqual(iteA, iteB, 64) {
			t.Fatalf("wordsEqual failed for complementary pair (%s, %s)", pair[0], pair[1])
		}
		// Soundness: same arm order under negated condition must NOT equate.
		wrong := iteTerm(cmpTerm(pair[1], y, k), sub, y)
		if termsEquivalent(iteA, wrong, 64) {
			t.Fatalf("termsEquivalent falsely equated non-swapped negated ite (%s vs %s)", pair[0], pair[1])
		}
		if wordsEqual(iteA, wrong, 64) {
			t.Fatalf("wordsEqual falsely equated non-swapped negated ite (%s vs %s)", pair[0], pair[1])
		}
	}

	// 1-bit xor negation flips arms identically.
	bit := paramTerm("p", 1)
	itePos := iteTerm(bit, sub, y)
	iteNeg := iteTerm(binaryTerm("xor", bit, constTerm(1, 1)), y, sub)
	if !termsEquivalent(itePos, iteNeg, 64) || !wordsEqual(itePos, iteNeg, 64) {
		t.Fatal("1-bit xor negation did not equate ite polarity")
	}

	// Soundness: multi-bit xor(x32, 1) is NOT logical negation (x=2 gives x^1=3 != 0).
	wide := paramTerm("w", 32)
	iteWidePos := iteTerm(wide, sub, y)
	iteWideXor := iteTerm(binaryTerm("xor", wide, constTerm(1, 32)), y, sub)
	if termsEquivalent(iteWidePos, iteWideXor, 64) || wordsEqual(iteWidePos, iteWideXor, 64) {
		t.Fatal("multi-bit xor(w, 1) must not be treated as Boolean negation in ite")
	}
}

func TestCompositionalCallSummariesSoundnessAndMemo(t *testing.T) {
	// 1. Deep diamond call DAG of depth 30 must finish pureCall in milliseconds
	// (would take 2^30 without memoization).
	diamond := map[string]*ast.FunctionStatement{}
	var err error
	diamond["d0"], err = parseSignatureWithBody("d0: (x: u64) -> u64 = x + u64(1)")
	if err != nil {
		t.Fatal(err)
	}
	for i := 1; i <= 30; i++ {
		src := fmt.Sprintf("d%d: (x: u64) -> u64 = d%d(x) ^ d%d(x + u64(1))", i, i-1, i-1)
		diamond[fmt.Sprintf("d%d", i)], err = parseSignatureWithBody(src)
		if err != nil {
			t.Fatal(err)
		}
	}
	lo := newLowering(diamond["d30"])
	lo.functions = diamond
	start := time.Now()
	if !lo.finiteCallApplication(diamond["d30"], map[string]bool{}) {
		t.Fatal("expected pure diamond call DAG to satisfy finiteCallApplication")
	}
	if elapsed := time.Since(start); elapsed > 500*time.Millisecond {
		t.Fatalf("pureCall on depth-30 diamond took %v (expected memoized linear time)", elapsed)
	}

	// 2. Compositional Tier-1 proof records callee dependency AND Tier-2
	// fallback preserves concrete mismatch detection and interprocedural proofs.
	helper, err := parseSignatureWithBody("mask15: (x: u32) -> u32 = x & u32(15)")
	if err != nil {
		t.Fatal(err)
	}
	callerSig, err := parseSignatureWithBody("use_mask: (x: u32) -> u32 = mask15(x) + u32(1)")
	if err != nil {
		t.Fatal(err)
	}
	makeUnit := func(decl, body string, sig *ast.FunctionStatement, callees map[string]*ast.FunctionStatement) *Function {
		t.Helper()
		unit, errs := ParseUnit("test.oakasm", decl+" = {\n"+body+"\n}\n")
		if len(errs) != 0 {
			t.Fatalf("parse asm: %v", errs)
		}
		fn := unit.Functions[0]
		fn.Arch = ArchArm64
		fn.Signature = sig
		fn.Callees = callees
		return fn
	}
	callees := map[string]*ast.FunctionStatement{"mask15": helper}

	// Valid caller proves compositionally and records callee "mask15".
	goodAsm := strings.Join([]string{
		"  bind w0 = x",
		"  sub sp, sp, #16",
		"  stp x29, x30, [sp]",
		"  bl mask15",
		"  add w0, w0, #1",
		"  ldp x29, x30, [sp]",
		"  add sp, sp, #16",
		"  ret",
	}, "\n")
	v := Verify(makeUnit("use_mask: (x: u32) -> u32", goodAsm, callerSig, callees), callerSig, callerSig.Body)
	if v.Kind != VerdictProven {
		t.Fatalf("valid compositional caller got %s: %s", v.Kind, v.Message)
	}
	if len(v.Callees) != 1 || v.Callees[0] != "mask15" {
		t.Fatalf("valid compositional caller callees = %v, want [mask15]", v.Callees)
	}

	// Buggy caller (adds 2 instead of 1) must fall back to Tier 2 and report mismatch.
	badAsm := strings.Replace(goodAsm, "add w0, w0, #1", "add w0, w0, #2", 1)
	badV := Verify(makeUnit("use_mask: (x: u32) -> u32", badAsm, callerSig, callees), callerSig, callerSig.Body)
	if badV.Kind != VerdictMismatch {
		t.Fatalf("buggy caller must return VerdictMismatch, got %s: %s", badV.Kind, badV.Message)
	}

	// Buggy caller passing wrong argument (x + 1 instead of x) must report mismatch.
	wrongArgAsm := strings.Replace(goodAsm, "bl mask15", "add w0, w0, #1\n  bl mask15", 1)
	wrongArgV := Verify(makeUnit("use_mask: (x: u32) -> u32", wrongArgAsm, callerSig, callees), callerSig, callerSig.Body)
	if wrongArgV.Kind != VerdictMismatch {
		t.Fatalf("wrong-argument caller must return VerdictMismatch, got %s: %s", wrongArgV.Kind, wrongArgV.Message)
	}

	// Optimization relying on callee's body (eliding redundant `& 15` on mask15(x))
	// fails Tier 1 abstractly and MUST still prove via Tier 2 expansion.
	interprocSig, err := parseSignatureWithBody("elided_mask: (x: u32) -> u32 = mask15(x) & u32(15)")
	if err != nil {
		t.Fatal(err)
	}
	elidedAsm := strings.Join([]string{
		"  bind w0 = x",
		"  sub sp, sp, #16",
		"  stp x29, x30, [sp]",
		"  bl mask15",
		"  ldp x29, x30, [sp]",
		"  add sp, sp, #16",
		"  ret",
	}, "\n")
	interprocV := Verify(makeUnit("elided_mask: (x: u32) -> u32", elidedAsm, interprocSig, callees), interprocSig, interprocSig.Body)
	if interprocV.Kind != VerdictProven {
		t.Fatalf("interprocedural optimization relying on callee body must prove via Tier-2 fallback, got %s: %s", interprocV.Kind, interprocV.Message)
	}

	// Speculated trapping call: machine calls trapping helper unconditionally
	// while Oak only calls it when b != 0. Must be refuted as VerdictMismatch.
	divHelper, err := parseSignatureWithBody("div_it: (x: u32, b: u32) -> u32 = x / b")
	if err != nil {
		t.Fatal(err)
	}
	guardedSig, err := parseSignatureWithBody("safe_div: (x: u32, b: u32) -> u32 = b == u32(0) ? u32(0) | div_it(x, b)")
	if err != nil {
		t.Fatal(err)
	}
	specDivAsm := strings.Join([]string{
		"  bind w0 = x",
		"  bind w1 = b",
		"  sub sp, sp, #16",
		"  stp x29, x30, [sp]",
		"  str w1, [sp, #12]",
		"  bl div_it",
		"  ldr w1, [sp, #12]",
		"  cmp w1, #0",
		"  csel w0, wzr, w0, eq",
		"  ldp x29, x30, [sp]",
		"  add sp, sp, #16",
		"  ret",
	}, "\n")
	specV := Verify(makeUnit("safe_div: (x: u32, b: u32) -> u32", specDivAsm, guardedSig, map[string]*ast.FunctionStatement{"div_it": divHelper}), guardedSig, guardedSig.Body)
	if specV.Kind != VerdictMismatch {
		t.Fatalf("speculated trapping call must return VerdictMismatch, got %s: %s", specV.Kind, specV.Message)
	}
}
