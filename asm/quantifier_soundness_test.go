package asm

import (
	"sync"
	"testing"
)

func TestQuantifierUninterpretedOpRefused(t *testing.T) {
	x := paramTerm("x@q1", 8)
	y := paramTerm("y", 8)
	c := paramTerm("c", 8)

	// Uninterpreted ops depending on the bound variable must be refused by quantify.
	udivBound := floatTerm("udiv", 8, x, constTerm(3, 8))
	selBound := selectTerm("arr", zeroExtend(x, 32), 8)
	appBound := applyTerm("fn", 8, x)

	cases := []struct {
		name string
		body *term
	}{
		{"float_udiv", cmpTerm("eq", udivBound, c)},
		{"span_select", cmpTerm("eq", selBound, c)},
		{"nary_apply", cmpTerm("eq", appBound, c)},
	}
	for _, tc := range cases {
		t.Run("refuse_"+tc.name, func(t *testing.T) {
			bl := newBlaster([]string{"c", "x@q1"}, map[string]int{"c": 8, "x@q1": 8})
			q := quantTerm("forall", "x@q1", 8, tc.body, x)
			if _, ok := bl.quantify(q); ok {
				t.Fatalf("quantify(%s) must refuse uninterpreted op depending on bound variable", tc.name)
			}
		})
	}

	// An uninterpreted op depending only on free variables remains allowed under a quantifier.
	t.Run("allow_free_uninterpreted", func(t *testing.T) {
		udivFree := floatTerm("udiv", 8, y, constTerm(3, 8))
		bl := newBlaster([]string{"y", "x@q1"}, map[string]int{"y": 8, "x@q1": 8})
		q := quantTerm("forall", "x@q1", 8, cmpTerm("eq", binaryTerm("xor", x, x), binaryTerm("sub", udivFree, udivFree)), x)
		node, ok := bl.quantify(q)
		if !ok || node != bddTrue {
			t.Fatalf("quantify over free uninterpreted op = (%d, %v), want (%d, true)", node, ok, bddTrue)
		}
	})

	// unsignedDivisionFacts must not emit top-level facts referencing a quantifier-bound variable.
	t.Run("unsignedDivisionFacts_binder_scoping", func(t *testing.T) {
		q := quantTerm("forall", "x@q1", 8, cmpTerm("eq", udivBound, c), x)
		facts := unsignedDivisionFacts([]*term{q})
		if termMentionsAny(facts, map[string]bool{"x@q1": true}) {
			t.Fatalf("unsignedDivisionFacts leaked bound variable x@q1 into top-level facts")
		}
		free := cmpTerm("eq", floatTerm("udiv", 8, y, constTerm(3, 8)), c)
		freeFacts := unsignedDivisionFacts([]*term{free})
		if !termMentionsAny(freeFacts, map[string]bool{"y": true}) {
			t.Fatalf("unsignedDivisionFacts must still emit facts for free division operands")
		}
	})

	// End-to-end false quantified theorem with division over the bound variable must never be proven.
	t.Run("DecideTheorem_false_exists_forall_udiv", func(t *testing.T) {
		src := "p: theorem (y: u32) { exists (c: u16) { forall (x: u8) { u16_trunc_u32((y + u32(x)) / u32(3)) == c } } }"
		sig, err := parseSignatureWithBody(src)
		if err != nil {
			t.Fatal(err)
		}
		dec := DecideTheorem(sig, nil)
		if dec.Kind == DecisionProven {
			t.Fatalf("false quantified division theorem must not be proven, got %v: %s", dec.Kind, dec.Message)
		}
	})
}

func TestKnownBitsConcurrentMemoization(t *testing.T) {
	p := paramTerm("p", 32)
	// Build a shared DAG whose knownBits exercises constant masks, shifts, and ITE.
	masked := binaryTerm("and", p, constTerm(0x00ff, 32))
	shifted := binaryTerm("shl", masked, constTerm(8, 32))
	combined := binaryTerm("or", shifted, constTerm(0x5a, 32))
	root := iteTerm(cmpTerm("eq", p, constTerm(0, 32)), combined, binaryTerm("or", constTerm(0x0000, 32), constTerm(0x5a, 32)))

	const workers = 16
	var wg sync.WaitGroup
	wg.Add(workers)
	for i := 0; i < workers; i++ {
		go func() {
			defer wg.Done()
			val, known := knownBits(root)
			if known&0xff != 0xff || val&0xff != 0x5a {
				t.Errorf("knownBits(root) = (%#x, %#x), want low byte 0x5a known", val, known)
			}
			// Also verify upper 16 bits are known zero on both arms.
			if known>>16 != 0xffff || val>>16 != 0 {
				t.Errorf("knownBits(root) = (%#x, %#x), want upper 16 bits known zero", val, known)
			}
		}()
	}
	wg.Wait()
}
