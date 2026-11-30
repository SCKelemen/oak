package asm

import (
	"fmt"
	"math/rand"
	"testing"
)

// The high_product rule's algebra is a Lean theorem; its matcher is Go that
// no proof covers. These tests close what they can of that gap: the matcher
// is written over the word width, and here the code production runs at 64
// bits runs at 8 and 16, where the product's high half is cheap to state.

// shapeAt is the by-parts sum at a width, with the matcher's verdict on it.
func shapeAt(shape byPartsShape, width int) (sum *term, folded *term) {
	a, b := paramTerm("a", width), paramTerm("b", width)
	sum = shape.build(a, b)
	if sum.kind != termBinary || sum.op != "add" {
		return sum, nil
	}
	return sum, foldHighProduct(sum.left, sum.right, width)
}

// commutations are the 64 spellings of one by-parts sum.
func commutations(base byPartsShape) []byPartsShape {
	var out []byPartsShape
	for bits := 0; bits < 64; bits++ {
		shape := base
		shape.swapMiddle, shape.swapCross, shape.swapProducts = bits&1 != 0, bits&2 != 0, bits&4 != 0
		shape.maskOnLeft, shape.groupRight, shape.crossFirst = bits&8 != 0, bits&16 != 0, bits&32 != 0
		out = append(out, shape)
	}
	return out
}

// highHalfEverywhere compares a term over a and b with the high half of
// their product on every pair of 8-bit operands.
func highHalfEverywhere(sum *term) (a, b uint64, equal bool) {
	for a = 0; a < 256; a++ {
		for b = 0; b < 256; b++ {
			if sum.eval(map[string]uint64{"a": a, "b": b, "c": 0x5A}) != (a*b)>>8 {
				return a, b, false
			}
		}
	}
	return 0, 0, true
}

// At 8 bits every spelling the matcher accepts is the high half of the
// product for all 65,536 operand pairs, and the matcher accepts all 64
// spellings of the exact sum, naming the operands in the body's roles.
func TestHighProductMatcherExhaustiveAtEightBits(t *testing.T) {
	exact := byPartsShape{half: 4, lowMask: 0xF, crossMask: 0xF}
	for _, shape := range commutations(exact) {
		sum, folded := shapeAt(shape, 8)
		if folded == nil {
			t.Fatalf("shape %+v is the exact sum and was not matched", shape)
		}
		if want := binaryTerm("umulh", paramTerm("a", 8), paramTerm("b", 8)); !equalTerms(folded, want) {
			t.Fatalf("shape %+v folded to %s, want %s", shape, folded, want)
		}
		if a, b, equal := highHalfEverywhere(sum); !equal {
			t.Fatalf("shape %+v was matched and is not the high half at a=%d b=%d", shape, a, b)
		}
	}
}

// Every single change to the sum the test can state — each constant moved
// to every other value, a wrong half in a product, a third word — in every
// spelling: whatever the matcher accepts is the high half for all operand
// pairs, and each change that makes the sum a different function is
// refused.
func TestHighProductMatcherSoundOverMutationsAtEightBits(t *testing.T) {
	type mutation struct {
		name  string
		shape byPartsShape
	}
	var mutations []mutation
	for half := uint64(1); half < 8; half++ {
		for _, lowMask := range []uint64{0x1, 0x3, 0x7, 0xF, 0x1F, 0x3F, 0x7F, 0xFF, 0xE, 0xD} {
			for _, crossMask := range []uint64{0x7, 0xF, 0x1F, 0xE, 0xFF} {
				mutations = append(mutations, mutation{fmt.Sprintf("half %d, low mask %#x, cross mask %#x", half, lowMask, crossMask), byPartsShape{half: half, lowMask: lowMask, crossMask: crossMask}})
			}
		}
	}
	mutations = append(mutations,
		mutation{"the low product where cross has aL·bH", byPartsShape{half: 4, lowMask: 0xF, crossMask: 0xF, wrongCrossHalf: true}},
		mutation{"a third word in the low product", byPartsShape{half: 4, lowMask: 0xF, crossMask: 0xF, strayLowWord: true}})
	accepted, refusedDifferent, refusedEqual := 0, 0, 0
	for _, m := range mutations {
		for _, shape := range commutations(m.shape) {
			sum, folded := shapeAt(shape, 8)
			a, b, equal := highHalfEverywhere(sum)
			switch {
			case folded != nil && !equal:
				t.Fatalf("%s, shape %+v: matched, and not the high half at a=%d b=%d", m.name, shape, a, b)
			case folded != nil:
				accepted++
			case equal:
				refusedEqual++ // a different sum that happens to be the high half: refusing it is safe
			default:
				refusedDifferent++
			}
		}
	}
	if accepted != 64 {
		t.Errorf("%d mutated spellings were matched, want the 64 spellings of the exact sum alone", accepted)
	}
	if refusedDifferent == 0 {
		t.Errorf("no mutation changed the function: the test refutes nothing")
	}
	t.Logf("%d spellings matched, %d refused that differ from the high half, %d refused that equal it", accepted, refusedDifferent, refusedEqual)
}

// At 16 bits the same: every spelling matched, and each equal to the high
// half on the boundaries of the halves and 200,000 pseudo-random pairs.
func TestHighProductMatcherAtSixteenBits(t *testing.T) {
	rng := rand.New(rand.NewSource(31))
	var pairs [][2]uint64
	for _, operands := range highProductOperands(16) {
		pairs = append(pairs, operands)
	}
	for range 200000 {
		pairs = append(pairs, [2]uint64{uint64(rng.Intn(1 << 16)), uint64(rng.Intn(1 << 16))})
	}
	for _, shape := range commutations(byPartsShape{half: 8, lowMask: 0xFF, crossMask: 0xFF}) {
		sum, folded := shapeAt(shape, 16)
		if folded == nil {
			t.Fatalf("shape %+v is the exact sum and was not matched", shape)
		}
		evaluator := newTermEvaluator(sum)
		for _, operands := range pairs {
			if got := evaluator.evaluate(sum, map[string]uint64{"a": operands[0], "b": operands[1]}); got != (operands[0]*operands[1])>>16 {
				t.Fatalf("shape %+v at a=%d b=%d: %d, want %d", shape, operands[0], operands[1], got, (operands[0]*operands[1])>>16)
			}
		}
	}
	if _, folded := shapeAt(byPartsShape{half: 8, lowMask: 0xFF, crossMask: 0x7F}, 16); folded != nil {
		t.Errorf("a 7-bit cross mask was matched at 16 bits")
	}
}

// The per-use check evaluates the instance itself: the exact sum agrees on
// every sampled operand pair at each width, and a sum one constant away,
// handed to the check with the right operands, does not.
func TestHighProductPerUseCheck(t *testing.T) {
	for _, width := range []int{8, 16, 64} {
		half := uint64(width / 2)
		a, b := paramTerm("a", width), paramTerm("b", width)
		exact := byPartsShape{half: half, lowMask: mask(int(half)), crossMask: mask(int(half))}.build(a, b)
		if !highProductAgrees(exact.left, exact.right, a, b, width) {
			t.Errorf("width %d: the exact sum fails its own check", width)
		}
		near := byPartsShape{half: half, lowMask: mask(int(half)), crossMask: mask(int(half)) >> 1}.build(a, b)
		if highProductAgrees(near.left, near.right, a, b, width) {
			t.Errorf("width %d: a sum with a short cross mask passes the check", width)
		}
		// A shape the evaluation cannot follow is refused, not assumed.
		opaque := binaryTerm("add", binaryTerm("xor", a, b), exact.right)
		if highProductAgrees(opaque.left, opaque.right, a, b, width) {
			t.Errorf("width %d: a sum over an operation outside the rule passes the check", width)
		}
	}
}
