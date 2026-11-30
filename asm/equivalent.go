package asm

// Structural equality of terms in their low bits: the decision that
// precedes the diagrams in the coupling's obligations and follows their
// budget in the straight-line decider (docs/spec/94-assembler.md §8,
// thirty-first increment). A quotient times a divisor — a 32-bit multiply
// of two unknowns — exceeds every diagram's budget, and is the same term on
// both sides once the quotient is shared.

// termEquivalent reports two terms equal in their low w bits by structure:
// a mask covering those bits is transparent, the operations whose low bits
// depend on their operands' low bits alone (and, or, xor, add, sub, mul)
// recurse at w, a select compares its memory and index, everything else
// must agree exactly. Sound and cheap; it decides what the diagrams cannot
// afford (a 32-bit multiply of two unknowns), which is the common shape of
// a store's value after the coupling's substitution.
type termEquivKey struct {
	a, b *term
	w    int
}

func termsEquivalent(a, b *term, w int) bool {
	return termEquivalentMemo(a, b, w, map[termEquivKey]bool{})
}

func termEquivalent(a, b *term, w int, _ map[[3]any]bool) bool {
	return termsEquivalent(a, b, w)
}

func termEquivalentMemo(a, b *term, w int, memo map[termEquivKey]bool) bool {
	a, b = stripLowMask(a, w), stripLowMask(b, w)
	if a == b {
		return true
	}
	if a == nil || b == nil || a.kind != b.kind {
		return false
	}
	key := termEquivKey{a: a, b: b, w: w}
	if seen, done := memo[key]; done {
		return seen
	}
	memo[key] = true // a DAG: a pair under comparison is assumed equal while its children are compared
	equal := false
	switch a.kind {
	case termConst:
		equal = a.width >= w && b.width >= w && a.value&mask(w) == b.value&mask(w)
	case termParam:
		equal = a.name == b.name && a.width >= w && b.width >= w
	case termSelect:
		equal = a.name == b.name && a.width == b.width && a.width >= w && termEquivalentMemo(a.left, b.left, 32, memo)
	case termBinary:
		switch a.op {
		case "and", "or", "xor", "add", "sub", "mul":
			equal = a.op == b.op && a.width >= w && b.width >= w && termEquivalentMemo(a.left, b.left, w, memo) && termEquivalentMemo(a.right, b.right, w, memo)
		default:
			equal = a.op == b.op && a.width == b.width && termEquivalentMemo(a.left, b.left, a.width, memo) && termEquivalentMemo(a.right, b.right, a.width, memo)
		}
	case termIte:
		if a.width >= w && b.width >= w {
			ac, aswap := canonicalIteCond(a.cond)
			bc, bswap := canonicalIteCond(b.cond)
			al, ar := a.left, a.right
			if aswap {
				al, ar = ar, al
			}
			bl, br := b.left, b.right
			if bswap {
				bl, br = br, bl
			}
			equal = termEquivalentMemo(ac, bc, 1, memo) && termEquivalentMemo(al, bl, w, memo) && termEquivalentMemo(ar, br, w, memo)
		}
	case termCmp:
		equal = normalizeCmpOp(a.op) == normalizeCmpOp(b.op) && a.left.width == b.left.width && termEquivalentMemo(a.left, b.left, a.left.width, memo) && termEquivalentMemo(a.right, b.right, a.left.width, memo)
	case termFloat:
		equal = a.op == b.op && a.width == b.width && a.width >= w && termEquivalentMemo(a.left, b.left, widthOrZero(a.left), memo) && termEquivalentMemo(a.right, b.right, widthOrZero(a.right), memo) && termEquivalentMemo(a.cond, b.cond, widthOrZero(a.cond), memo)
	case termApply:
		equal = a.name == b.name && a.width == b.width && a.width >= w && len(a.args) == len(b.args)
		for i := 0; equal && i < len(a.args); i++ {
			equal = a.args[i].width == b.args[i].width && termEquivalentMemo(a.args[i], b.args[i], a.args[i].width, memo)
		}
	}
	memo[key] = equal
	return equal
}

func widthOrZero(t *term) int {
	if t == nil {
		return 0
	}
	return t.width
}

// stripLowMask drops what leaves the low w bits alone: `t and c` when c
// covers them, and the extension idiom `(t shl k) sar k` / `(t shl k) shr
// k` (the RV64 lane's sext.w and zext) when all w bits survive the shift.
// Oak.BitwiseCanonical.shiftPair_truncate proves the projection for both shifts.
func stripLowMask(t *term, w int) *term {
	for t != nil && t.kind == termBinary {
		if t.op == "and" && t.right != nil && t.right.kind == termConst && t.right.value&mask(w) == mask(w) && t.left != nil {
			t = t.left
			continue
		}
		if (t.op == "sar" || t.op == "shr") && t.right != nil && t.right.kind == termConst &&
			t.left != nil && t.left.kind == termBinary && t.left.width == t.width &&
			t.left.op == "shl" && t.left.right != nil && t.left.right.kind == termConst &&
			t.left.right.value == t.right.value && t.left.left != nil &&
			w <= t.width && t.right.value <= uint64(t.width-w) {
			t = t.left.left
			continue
		}
		break
	}
	return t
}
