package asm

import "testing"

// Two value identities of the canonicalizer (docs/spec/94-assembler.md §9,
// Oak.BitwiseCanonical): a low-ones mask covering every significant bit of
// its operand is the identity, and the low word of a packed pair is the
// pair masked to the pack's shift. A mask narrower than the operand stays.
func TestCanonicalMaskIdentities(t *testing.T) {
	h := zeroExtend(paramTerm("h", 32), 64)
	if got := canonical(binaryTerm("and", h, constTerm(0xffffffff, 64))); !equalTerms(got, canonical(h)) {
		t.Fatalf("a covering mask must vanish: %s", got)
	}
	if got := canonical(binaryTerm("and", h, constTerm(0xffff, 64))); got.kind != termBinary || got.op != "and" {
		t.Fatalf("a narrower mask must stay: %s", got)
	}
	narrow := &term{kind: termBinary, width: 32, op: "and", left: paramTerm("b", 8), right: constTerm(0xff, 32)}
	if got := canonical(narrow); !equalTerms(got, canonical(zeroExtend(paramTerm("b", 8), 32))) {
		t.Fatalf("a covering mask over a narrow view must be the view widened: %s", got)
	}
	partial := &term{kind: termBinary, width: 32, op: "and", left: paramTerm("b", 8), right: constTerm(0x0f, 32)}
	if got := canonical(partial); got.kind != termBinary || got.op != "and" {
		t.Fatalf("a narrower mask over a narrow view must stay: %s", got)
	}
	lo, hi := zeroExtend(paramTerm("lo", 32), 64), zeroExtend(paramTerm("hi", 32), 64)
	pack := binaryTerm("or", lo, binaryTerm("shl", hi, constTerm(32, 64)))
	if got := canonical(binaryTerm("and", pack, constTerm(0xffffffff, 64))); !equalTerms(got, canonical(lo)) {
		t.Fatalf("the low word of a packed pair must be the low operand: %s", got)
	}
	if got := canonical(binaryTerm("shr", pack, constTerm(32, 64))); !equalTerms(got, canonical(hi)) {
		t.Fatalf("the high word of a packed pair must be the high operand: %s", got)
	}
}

// Different paths often compare the same conditional under separate copies of
// a mask. Rebuilding that conditional on each path makes the proof tree grow.
func TestCanonicalMaskSharesConditionalArms(t *testing.T) {
	table := newCanonicalTable()
	booleans := map[*term]bool{}
	choose := paramTerm("choose", 1)
	a, b := paramTerm("a", 32), paramTerm("b", 32)
	shared := iteTerm(choose, a, b)
	left := iteTerm(paramTerm("left", 1), shared, a)
	right := iteTerm(paramTerm("right", 1), b, shared)
	masked := func(x *term, bits uint64) *term {
		return canonicalMemo(binaryTerm("and", x, constTerm(bits, 32)), table, booleans)
	}
	first, second := masked(left, 0xff), masked(right, 0xff)
	if first.kind != termIte || second.kind != termIte || first.left != second.right {
		t.Fatal("equivalent masks duplicated the common conditional")
	}
	for _, bits := range []uint64{1, 0xff, 0xffff, 0xffffffff} {
		result := masked(shared, bits)
		for _, condition := range []uint64{0, 1} {
			env := map[string]uint64{"choose": condition, "a": 0x98761234, "b": 0xfedcba98}
			if got, want := result.eval(env), shared.eval(env)&bits; got != want {
				t.Fatalf("mask %#x, choice %d: got %#x, want %#x", bits, condition, got, want)
			}
		}
	}
}

func TestConditionalMaskWidths(t *testing.T) {
	table := newCanonicalTable()
	for _, inputWidth := range []int{8, 16, 32, 64} {
		a, b := paramTerm("a", inputWidth), paramTerm("b", inputWidth)
		x := iteTerm(paramTerm("select", 1), a, b)
		for _, resultWidth := range []int{8, 16, 32, 64} {
			for _, maskWidth := range []int{8, 32, 64} {
				m := constTerm(0xffff, maskWidth)
				got := table.maskConditional(x, m, resultWidth)
				for _, pick := range []uint64{0, 1} {
					env := map[string]uint64{"a": 0x35c0ffe5 & mask(inputWidth), "b": 0x3210fedc & mask(inputWidth), "select": pick}
					want := x.eval(env) & mask(inputWidth) & m.value & mask(resultWidth)
					if got.width != resultWidth || got.eval(env) != want {
						t.Fatalf("mask %d bits with %#x at width %d into %d: got %#x (%d bits), want %#x", inputWidth, m.value, maskWidth, resultWidth, got.eval(env), got.width, want)
					}
				}
			}
		}
	}
}
