package asm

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
func foldHighProduct(left, right *term) *term {
	const half = 32
	lowMask := mask(half)
	isBinary := func(t *term, op string) bool {
		return t != nil && t.kind == termBinary && t.op == op && t.width == 64 && t.left != nil && t.right != nil && t.left.width == 64 && t.right.width == 64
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
		if isBinary(t, "shr") && t.right.kind == termConst && t.right.value == half {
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
			return binaryTerm("umulh", a, b)
		}
	}
	return nil
}
