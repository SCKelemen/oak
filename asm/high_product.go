package asm

import "math/bits"

// The high word of a 64-bit product by 32-bit halves is `umulh`.
//
// With a = aH·2^32 + aL and b = bH·2^32 + bL, the by-parts sum
//
//	middle = aH·bL + ((aL·bL) >> 32)
//	cross  = (middle & 0xFFFFFFFF) + aL·bH
//	high   = aH·bH + (middle >> 32) + (cross >> 32)
//
// wraps nowhere at 64 bits and is ⌊a·b / 2^64⌋, the value UMULH (and RISC-V
// MULHU) computes: Oak.Stdlib.Bits.mul_wide_u64_high_is_umulh proves it for
// every pair of words, over the body `stdlib/bits.oak` writes. A 64-bit
// multiplier is beyond the diagrams (asm/blast.go leaves `umulh` to the
// witnesses), so without this spelling a body that computes the high word
// by parts and a machine `umulh` are two terms no decision relates.
//
// foldHighProduct recognizes the sum at the root of a 64-bit `add` whose
// children are already canonical, and spells it `a umulh b`. It is a value
// identity over arbitrary 64-bit terms a and b. The match is exact in the
// constants (32, 0xFFFFFFFF) and in which half meets which; it is closed
// under the commutations of `add`, `mul`, and `and` and under either
// grouping of the three addends. Any other body is left as written, and is
// then simply not equal to a `umulh`. The operands keep the body's roles —
// a is the word whose high half meets the other's low half in `middle` —
// so one body has one spelling.
//
// The rule is the catalog's high_product (asm/rules.go), and the one rule
// whose instances the decider cannot confirm. What stands between the Lean
// theorem and a verdict is this matcher, so it is written over the word
// width: production calls it at 64 bits only, and the tests run the same
// code at 8 bits, where every accepted shape is compared with the product's
// high half on all 65,536 operand pairs, and at 16 bits on a dense sample
// (TestHighProductMatcherExhaustiveAtEightBits, …AtSixteenBits). Each use
// is also evaluated, with the two matched words as free values, on a fixed
// set of boundary and pseudo-random operands before the rule fires
// (highProductAgrees): evidence about the instance, not a proof, and a
// disagreement or a shape the evaluation cannot follow leaves the term as
// written.
func foldHighProduct(left, right *term, width int) *term {
	half := width / 2
	lowMask := mask(half)
	isBinary := func(t *term, op string) bool {
		return t != nil && t.kind == termBinary && t.op == op && t.width == width && t.left != nil && t.right != nil && t.left.width == width && t.right.width == width
	}
	// The three addends, under either grouping: exactly one child of the
	// root is itself a sum (none of the three addends is one).
	var addends []*term
	switch leftSum, rightSum := isBinary(left, "add"), isBinary(right, "add"); {
	case leftSum && !rightSum:
		addends = []*term{left.left, left.right, right}
	case rightSum && !leftSum:
		addends = []*term{left, right.left, right.right}
	default:
		return nil
	}
	// shiftedHigh reads `t >> 32`.
	shiftedHigh := func(t *term) (*term, bool) {
		if isBinary(t, "shr") && t.right.kind == termConst && t.right.value == uint64(half) {
			return t.left, true
		}
		return nil, false
	}
	// lowHalf reads `t & 0xFFFFFFFF`, the constant on either side.
	lowHalf := func(t *term) (*term, bool) {
		if !isBinary(t, "and") {
			return nil, false
		}
		if t.right.kind == termConst && t.right.value == lowMask {
			return t.left, true
		}
		if t.left.kind == termConst && t.left.value == lowMask {
			return t.right, true
		}
		return nil, false
	}
	same := func(x, y *term) bool { return x == y || equalTerms(x, y) }
	// product reads `x · y` as the pair accepted by the two readers, in
	// either operand order.
	product := func(t *term, first, second func(*term) (*term, bool)) (*term, *term, bool) {
		if !isBinary(t, "mul") {
			return nil, nil, false
		}
		for _, pair := range [][2]*term{{t.left, t.right}, {t.right, t.left}} {
			if x, ok := first(pair[0]); ok {
				if y, ok := second(pair[1]); ok {
					return x, y, true
				}
			}
		}
		return nil, nil, false
	}
	// sum reads `x + y` with the first reader's addend first.
	sum := func(t *term, first func(*term) bool) (*term, bool) {
		if !isBinary(t, "add") {
			return nil, false
		}
		if first(t.left) {
			return t.right, true
		}
		if first(t.right) {
			return t.left, true
		}
		return nil, false
	}
	for i, highHigh := range addends {
		if !isBinary(highHigh, "mul") {
			continue
		}
		for j, middleShift := range addends {
			if j == i {
				continue
			}
			crossShift := addends[3-i-j]
			middle, okMiddle := shiftedHigh(middleShift)
			cross, okCross := shiftedHigh(crossShift)
			if !okMiddle || !okCross {
				continue
			}
			// middle = aH·bL + ((aL·bL) >> 32): the first product names a
			// and b.
			var a, b *term
			lowLowShift, ok := sum(middle, func(t *term) bool {
				x, y, isProduct := product(t, shiftedHigh, lowHalf)
				if isProduct {
					a, b = x, y
				}
				return isProduct
			})
			if !ok {
				continue
			}
			isA := func(t *term) (*term, bool) { return t, same(t, a) }
			isB := func(t *term) (*term, bool) { return t, same(t, b) }
			highOf := func(want func(*term) (*term, bool)) func(*term) (*term, bool) {
				return func(t *term) (*term, bool) {
					if x, ok := shiftedHigh(t); ok {
						return want(x)
					}
					return nil, false
				}
			}
			lowOf := func(want func(*term) (*term, bool)) func(*term) (*term, bool) {
				return func(t *term) (*term, bool) {
					if x, ok := lowHalf(t); ok {
						return want(x)
					}
					return nil, false
				}
			}
			lowLow, ok := shiftedHigh(lowLowShift)
			if !ok {
				continue
			}
			if _, _, ok := product(lowLow, lowOf(isA), lowOf(isB)); !ok {
				continue
			}
			// cross = (middle & 0xFFFFFFFF) + aL·bH.
			lowHigh, ok := sum(cross, func(t *term) bool {
				x, isLow := lowHalf(t)
				return isLow && same(x, middle)
			})
			if !ok {
				continue
			}
			if _, _, ok := product(lowHigh, lowOf(isA), highOf(isB)); !ok {
				continue
			}
			// high's first addend is aH·bH.
			if _, _, ok := product(highHigh, highOf(isA), highOf(isB)); !ok {
				continue
			}
			if !highProductAgrees(left, right, a, b, width) {
				return nil
			}
			return binaryTerm("umulh", a, b)
		}
	}
	return nil
}

// highProductOperands are the operand pairs every use of the rule is
// evaluated on: the boundaries of the halves and of the word, then a fixed
// pseudo-random sequence.
func highProductOperands(width int) [][2]uint64 {
	m, half := mask(width), mask(width/2)
	edges := []uint64{0, 1, 2, half - 1, half, half + 1, half << 1, m &^ half, (m &^ half) | 1, m >> 1, (m >> 1) + 1, m - 1, m}
	var out [][2]uint64
	for _, x := range edges {
		for _, y := range edges {
			out = append(out, [2]uint64{x & m, y & m})
		}
	}
	state := uint64(0x9E3779B97F4A7C15)
	next := func() uint64 {
		state ^= state << 13
		state ^= state >> 7
		state ^= state << 17
		return state
	}
	for range 64 {
		out = append(out, [2]uint64{next() & m, next() & m})
	}
	return out
}

// highProductAgrees evaluates the matched sum `left + right`, with the
// words a and b as free values, against the high half of their product on
// highProductOperands. Only constants and the four operations of the
// by-parts sum may stand between the sum and the two words; anything else
// is not this rule's shape and fails the check.
func highProductAgrees(left, right, a, b *term, width int) bool {
	m := mask(width)
	for _, operands := range highProductOperands(width) {
		memo := map[*term]uint64{}
		var eval func(t *term) (uint64, bool)
		eval = func(t *term) (uint64, bool) {
			if v, done := memo[t]; done {
				return v, true
			}
			var v uint64
			switch {
			case t == a || equalTerms(t, a):
				v = operands[0]
			case t == b || equalTerms(t, b):
				v = operands[1]
			case t.kind == termConst && t.width == width:
				v = t.value & m
			case t.kind == termBinary && t.width == width && t.left != nil && t.right != nil:
				l, okL := eval(t.left)
				r, okR := eval(t.right)
				if !okL || !okR {
					return 0, false
				}
				switch t.op {
				case "add":
					v = (l + r) & m
				case "mul":
					v = (l * r) & m
				case "and":
					v = l & r
				case "shr":
					if r >= uint64(width) {
						return 0, false
					}
					v = l >> r
				default:
					return 0, false
				}
			default:
				return 0, false
			}
			memo[t] = v
			return v, true
		}
		l, okL := eval(left)
		r, okR := eval(right)
		if !okL || !okR {
			return false
		}
		want, _ := bits.Mul64(operands[0], operands[1])
		if width < 64 {
			want = (operands[0] * operands[1]) >> uint(width)
		}
		if (l+r)&m != want {
			return false
		}
	}
	return true
}
