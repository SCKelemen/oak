package asm

// canonicalBitwise gives fixed rotates and packed-word extractions the
// spelling used by the Oak lowering. These are value identities only: no
// memory access, instruction, or effect is admitted by this normalization.
// The already-canonical children stay shared, including through a hash's
// rounds; expanding their trees would make a small DAG exponentially large.
// Oak.BitwiseCanonical proves the algebra; it is not a refinement of this
// Go implementation or of the caller's source/architectural semantics.
func canonicalBitwise(t, left, right *term) *term {
	return canonicalBitwiseIn(nil, t, left, right)
}

// canonicalBitwiseIn is canonicalBitwise recording the rules that fire
// through the table whose terms are being spelled (asm/rules.go).
func canonicalBitwiseIn(memo *canonicalTable, t, left, right *term) *term {
	if t.op == "and" && left != nil && right != nil && left.kind == termParam && left.width < t.width && right.width == t.width && right.kind == termConst && isLowOnes(right.value) && left.declaredWidth() <= left.width && significantBits(left) <= lowOnesCount(right.value) {
		// A narrow view of a parameter under a covering mask is the view
		// zero-extended, the spelling its widened counterpart reduces to
		// below; otherwise the two views of one byte stop meeting.
		memo.noteRule(ruleMaskView)
		return zeroExtend(left, t.width)
	}
	if left == nil || right == nil || left.width != t.width || right.width != t.width {
		return nil
	}
	if t.op == "add" && t.width == 64 {
		// The high word of a product by 32-bit halves is `umulh`
		// (asm/high_product.go).
		if high := foldHighProduct(left, right, 64); high != nil {
			memo.noteRule(ruleHighProduct)
			return high
		}
	}
	if t.op == "and" && right.kind == termConst && left.kind == termBinary && left.op == "and" && left.right != nil && left.right.width == t.width && left.right.kind == termConst && left.right.value == right.value {
		memo.noteRule(ruleMaskIdempotent)
		return left // repeated masks at one width are idempotent
	}
	if t.op == "and" && t.width > 0 && t.width <= 64 && right.kind == termConst && isLowOnes(right.value) && significantBits(left) <= lowOnesCount(right.value) {
		// A low-ones mask covering every significant bit of its operand is
		// the identity: `h and 0xffffffff` on a 32-bit word read at 64 bits
		// (the machine's spelling of a word it widened) is the word, as the
		// Oak side spells it.
		memo.noteRule(ruleMaskCover)
		return left
	}
	if t.op == "and" && t.width > 0 && t.width <= 64 && right.kind == termConst && isLowOnes(right.value) && left.kind == termBinary && left.op == "or" && left.left != nil && left.right != nil {
		// ((lo | (hi << k)) & mask(k)) = lo, when lo < 2^k: the low word of
		// a packed pair, extracted where the pack was spelled.
		k := lowOnesCount(right.value)
		for _, pair := range [][2]*term{{left.left, left.right}, {left.right, left.left}} {
			lo, shifted := pair[0], pair[1]
			if lo == nil || shifted == nil || lo.width != t.width || shifted.width != t.width || shifted.kind != termBinary || shifted.op != "shl" || shifted.right == nil || shifted.right.kind != termConst || shifted.right.value != uint64(k) {
				continue
			}
			if significantBits(lo) <= k {
				memo.noteRule(rulePackedLow)
				return lo
			}
		}
	}
	if (t.op == "shl" || t.op == "shr" || t.op == "sar") && t.width > 0 && t.width <= 64 && right.kind == termConst && right.value%uint64(t.width) == 0 {
		memo.noteRule(ruleShiftModulo)
		return left // shift counts wrap modulo the operation's width
	}
	if t.op == "ror" && (t.width == 32 || t.width == 64) && right.kind == termConst {
		// These are the two widths modeled by evalBinaryExtra's rotate.
		k := right.value % uint64(t.width)
		memo.noteRule(ruleRotateSpelling)
		if k == 0 {
			return left
		}
		return binaryTerm("or", binaryTerm("shr", left, constTerm(k, t.width)),
			binaryTerm("shl", left, constTerm(uint64(t.width)-k, t.width)))
	}
	if t.op != "shr" || t.width <= 1 || t.width > 64 || right.kind != termConst || right.value == 0 || right.value >= uint64(t.width) || left.kind != termBinary || left.op != "or" {
		return nil
	}
	k := int(right.value)
	for _, pair := range [][2]*term{{left.left, left.right}, {left.right, left.left}} {
		lo, shifted := pair[0], pair[1]
		if lo == nil || shifted == nil || lo.width != t.width || shifted.width != t.width || shifted.kind != termBinary || shifted.op != "shl" || shifted.left == nil || shifted.right == nil || shifted.left.width != t.width || shifted.right.width != t.width || shifted.right.kind != termConst || shifted.right.value != right.value {
			continue
		}
		if significantBits(lo) > k {
			continue // an overlapping low operand contributes to the result
		}
		// ((lo | (hi << k)) >> k) = hi & mask(w-k), when lo < 2^k.
		memo.noteRule(rulePackedHigh)
		if significantBits(shifted.left) <= t.width-k {
			return shifted.left // the mask preserves every significant bit
		}
		// Keep the explicit mask even for a parameter: narrowing and then
		// widening a parameter can recover its original declared width.
		return binaryTerm("and", shifted.left, constTerm(mask(t.width-k), t.width))
	}
	return nil
}

// isLowOnes reports a mask of k low one bits (2^k - 1), k ≥ 1.
func isLowOnes(v uint64) bool { return v != 0 && v&(v+1) == 0 }

// lowOnesCount is k for a mask of k low one bits.
func lowOnesCount(v uint64) int {
	k := 0
	for v != 0 {
		v >>= 1
		k++
	}
	return k
}
