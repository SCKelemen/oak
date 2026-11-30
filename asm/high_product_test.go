package asm

import (
	"math/bits"
	"math/rand"
	"testing"
)

// byPartsHigh builds the by-parts high word of a·b at 64 bits the way
// stdlib/bits.oak's mul_wide_u64 writes it, with every commutation and
// constant a test may vary.
type byPartsShape struct {
	half           uint64 // the split, 32
	lowMask        uint64 // the low half's mask, 0xFFFFFFFF
	crossMask      uint64 // the mask on middle in cross
	swapMiddle     bool   // (ll >> 32) + aH·bL
	swapCross      bool   // aL·bH + (middle & mask)
	swapProducts   bool   // every product's operands exchanged
	maskOnLeft     bool   // 0xFFFFFFFF & x
	groupRight     bool   // aH·bH + ((middle >> 32) + (cross >> 32))
	crossFirst     bool   // (cross >> 32) before (middle >> 32)
	wrongCrossHalf bool   // aL·bL in cross where aL·bH belongs
	strayLowWord   bool   // a third word's low half in the low product
}

func exactByParts() byPartsShape {
	return byPartsShape{half: 32, lowMask: 0xFFFFFFFF, crossMask: 0xFFFFFFFF}
}

func (s byPartsShape) build(a, b *term) *term {
	c := func(v uint64) *term { return constTerm(v, a.width) }
	low := func(x *term, m uint64) *term {
		if s.maskOnLeft {
			return binaryTerm("and", c(m), x)
		}
		return binaryTerm("and", x, c(m))
	}
	mul := func(x, y *term) *term {
		if s.swapProducts {
			x, y = y, x
		}
		return binaryTerm("mul", x, y)
	}
	add := func(x, y *term, swap bool) *term {
		if swap {
			x, y = y, x
		}
		return binaryTerm("add", x, y)
	}
	aLow, aHigh := low(a, s.lowMask), binaryTerm("shr", a, c(s.half))
	bLow, bHigh := low(b, s.lowMask), binaryTerm("shr", b, c(s.half))
	lowLow := mul(aLow, bLow)
	if s.strayLowWord {
		lowLow = mul(low(paramTerm("c", a.width), s.lowMask), bLow)
	}
	middle := add(mul(aHigh, bLow), binaryTerm("shr", lowLow, c(s.half)), s.swapMiddle)
	crossProduct := mul(aLow, bHigh)
	if s.wrongCrossHalf {
		crossProduct = mul(aLow, bLow)
	}
	cross := add(low(middle, s.crossMask), crossProduct, s.swapCross)
	first, second := binaryTerm("shr", middle, c(s.half)), binaryTerm("shr", cross, c(s.half))
	if s.crossFirst {
		first, second = second, first
	}
	if s.groupRight {
		return binaryTerm("add", mul(aHigh, bHigh), binaryTerm("add", first, second))
	}
	return binaryTerm("add", binaryTerm("add", mul(aHigh, bHigh), first), second)
}

// The by-parts high word canonicalizes to `umulh` under every commutation
// and either grouping, over parameters and over compound operands, and the
// two spellings agree on every sampled pair of words.
func TestHighProductFoldsToUmulh(t *testing.T) {
	a, b := paramTerm("a", 64), paramTerm("b", 64)
	compoundA := binaryTerm("xor", a, binaryTerm("shr", b, constTerm(7, 64)))
	compoundB := binaryTerm("add", b, constTerm(0x9E3779B97F4A7C15, 64))
	rng := rand.New(rand.NewSource(23))
	samples := [][2]uint64{{0, 0}, {1, 1}, {^uint64(0), ^uint64(0)}, {^uint64(0), 1}, {1 << 32, 1 << 32}, {0xFFFFFFFF, 0x100000001}, {1 << 63, 2}, {0xFFFFFFFF00000000, 0x00000000FFFFFFFF}}
	for range 256 {
		samples = append(samples, [2]uint64{rng.Uint64(), rng.Uint64()})
	}
	for mask := 0; mask < 64; mask++ {
		shape := exactByParts()
		shape.swapMiddle, shape.swapCross, shape.swapProducts = mask&1 != 0, mask&2 != 0, mask&4 != 0
		shape.maskOnLeft, shape.groupRight, shape.crossFirst = mask&8 != 0, mask&16 != 0, mask&32 != 0
		for _, operands := range [][2]*term{{a, b}, {compoundA, compoundB}} {
			written := shape.build(operands[0], operands[1])
			got := canonical(written)
			// The operands keep their roles whatever the order they are
			// written in: a is the word shifted in `middle`'s product.
			want := canonical(binaryTerm("umulh", operands[0], operands[1]))
			if !equalTerms(got, want) {
				t.Fatalf("shape %+v: canonical form %s, want %s", shape, got, want)
			}
			for _, sample := range samples {
				env := map[string]uint64{"a": sample[0], "b": sample[1]}
				x, y := operands[0].eval(env), operands[1].eval(env)
				high, _ := bits.Mul64(x, y)
				if value := written.eval(env); value != high {
					t.Fatalf("shape %+v at a=%#x b=%#x: the by-parts term is %#x, the product's high word %#x", shape, sample[0], sample[1], value, high)
				}
				if value := got.eval(env); value != high {
					t.Fatalf("shape %+v at a=%#x b=%#x: umulh evaluates to %#x, the product's high word %#x", shape, sample[0], sample[1], value, high)
				}
			}
		}
	}
}

// A body one constant or one operand away from the by-parts product is not
// the high word, and is left as written.
func TestHighProductNearMissesStay(t *testing.T) {
	a, b := paramTerm("a", 64), paramTerm("b", 64)
	mentionsUmulh := func(root *term) bool {
		seen := map[*term]bool{}
		var walk func(*term) bool
		walk = func(x *term) bool {
			if x == nil || seen[x] {
				return false
			}
			seen[x] = true
			if x.kind == termBinary && x.op == "umulh" {
				return true
			}
			return walk(x.left) || walk(x.right) || walk(x.cond)
		}
		return walk(root)
	}
	if !mentionsUmulh(canonical(exactByParts().build(a, b))) {
		t.Fatal("the exact by-parts product did not fold")
	}
	cases := map[string]func(*byPartsShape){
		"a split at 31":                         func(s *byPartsShape) { s.half = 31 },
		"a low mask of 31 bits":                 func(s *byPartsShape) { s.lowMask = 0x7FFFFFFF },
		"a cross mask of 31 bits":               func(s *byPartsShape) { s.crossMask = 0x7FFFFFFF },
		"a cross mask of 33 bits":               func(s *byPartsShape) { s.crossMask = 0x1FFFFFFFF },
		"the low product where cross has aL·bH": func(s *byPartsShape) { s.wrongCrossHalf = true },
		"a third word in the low product":       func(s *byPartsShape) { s.strayLowWord = true },
	}
	for name, change := range cases {
		shape := exactByParts()
		change(&shape)
		written := shape.build(a, b)
		if got := canonical(written); mentionsUmulh(got) {
			t.Errorf("%s: folded to %s", name, got)
		}
	}
}
