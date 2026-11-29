package asm

import "testing"

// The facts pruner reads a comparison of a two-constant conditional as a
// fact about its condition, and a zero test as a fact about the one-bit
// value it tests: the machine's `((c ? 1 : 0) eq 0)` and the Oak side's
// `((c ? 4 : 0) ne 0)` are `not c` and `c`, and `((d and 1) eq 0)` decides
// `(d and 1) xor 1`.
func TestFactsOfConstantConditionals(t *testing.T) {
	c := cmpTerm("ne", binaryTerm("and", paramTerm("va", 64), constTerm(16383, 64)), constTerm(0, 64))
	machine := cmpTerm("eq", iteTerm(c, constTerm(1, 32), constTerm(0, 32)), constTerm(0, 32))
	oak := cmpTerm("eq", iteTerm(c, constTerm(4, 8), constTerm(0, 8)), constTerm(0, 8))
	if got := pruneUnderFacts(machine, []*term{oak})[0]; got.kind != termConst || got.value != 1 {
		t.Fatalf("the Oak status test must be true under the machine's fact: %s", got)
	}
	if got := pruneUnderFacts(machine, []*term{c})[0]; got.kind != termConst || got.value != 0 {
		t.Fatalf("the condition itself is false under the fact: %s", got)
	}
	d := binaryTerm("and", selectTerm("s.pages", paramTerm("i", 32), 64), constTerm(1, 64))
	already := cmpTerm("eq", d, constTerm(0, 64))
	guard := binaryTerm("xor", truncate(d, 1), constTerm(1, 1))
	if got := pruneUnderFacts(already, []*term{guard})[0]; got.kind != termConst || got.value != 1 {
		t.Fatalf("(d and 1) xor 1 is true where (d and 1) eq 0: %s", got)
	}
}

// sourceTrapOnPath: a source trap whose conjuncts are all on the machine
// end's path holds, spelled with the machine's masks or the Oak side's; a
// path that refutes itself traps nowhere; a bound the path does not carry
// is not proven.
func TestSourceTrapOnPath(t *testing.T) {
	dom, va := paramTerm("dom", 32), paramTerm("va", 64)
	valid := cmpTerm("ne", binaryTerm("and", selectTerm("s.pages", dom, 64), constTerm(1, 64)), constTerm(0, 64))
	notValid := cmpTerm("eq", iteTerm(valid, constTerm(1, 32), constTerm(0, 32)), constTerm(0, 32))
	leaf := binaryTerm("shr", binaryTerm("sub", selectTerm("s.pages", dom, 64), paramTerm("base", 64)), constTerm(14, 64))
	machineBound := cmpTerm("hs", &term{kind: termBinary, width: 32, op: "and", left: truncate(leaf, 32), right: constTerm(65535, 32)}, constTerm(4, 32))
	oakBound := cmpTerm("hs", zeroExtend(&term{kind: termBinary, width: 16, op: "and", left: leaf, right: constTerm(65535, 16)}, 32), constTerm(4, 32))
	path := binaryTerm("and", binaryTerm("and", notValid, cmpTerm("lo", va, constTerm(1<<32, 64))), machineBound)
	oakTrap := binaryTerm("or", cmpTerm("hs", dom, paramTerm("len(s)", 32)), binaryTerm("and", binaryTerm("xor", truncate(valid, 1), constTerm(1, 1)), oakBound))
	if !sourceTrapOnPath(path, oakTrap) {
		t.Fatal("the leaf bound with its guard is on the path once the masks are respelled")
	}
	unrelated := binaryTerm("or", cmpTerm("hs", dom, paramTerm("len(s)", 32)), cmpTerm("hs", paramTerm("k", 32), constTerm(4, 32)))
	if sourceTrapOnPath(path, unrelated) {
		t.Fatal("a bound the path does not carry is not proven")
	}
	contradictory := binaryTerm("and", path, valid)
	if !sourceTrapOnPath(contradictory, unrelated) {
		t.Fatal("a path asserting a fact and its complement is vacuous")
	}
}

// The callee may trap for any of its ends on the caller's path. Both
// sides of the implication preserve the outer call guard.
func TestCalleeTrapAlternativesOnPath(t *testing.T) {
	outer := paramTerm("outer", 1)
	a, b := paramTerm("a", 1), paramTerm("b", 1)
	path := conjoin(outer, binaryTerm("or", a, b))
	source := binaryTerm("or", conjoin(outer, a), conjoin(outer, b))
	if !sourceTrapOnPath(path, source) {
		t.Fatal("each callee alternative reaches a source trap")
	}
	if sourceTrapOnPath(path, conjoin(outer, a)) {
		t.Fatal("b alone reaches the machine trap without reaching the source trap")
	}
	if sourceTrapOnPath(binaryTerm("or", a, b), source) {
		t.Fatal("callee alternatives outside the caller's guard do not establish the source domain")
	}
}

// sameUnderFacts: a call summary's conditional result under the premise
// that holds its branch is the Oak side's plain value.
func TestSameUnderFacts(t *testing.T) {
	fc := selectTerm("s.free_count", paramTerm("dom", 32), 16)
	nonEmpty := cmpTerm("ne", fc, constTerm(0, 16))
	stack := selectTerm("s.free_stack", binaryTerm("add", binaryTerm("shl", paramTerm("dom", 32), constTerm(2, 32)), binaryTerm("add", constTerm(0xFFFFFFFF, 32), zeroExtend(fc, 32))), 16)
	oak := zeroExtend(stack, 32)
	machine := binaryTerm("and", binaryTerm("or", iteTerm(nonEmpty, zeroExtend(stack, 32), constTerm(0, 32)), binaryTerm("shl", paramTerm("call1#hi", 32), constTerm(16, 32))), constTerm(65535, 32))
	if !sameUnderFacts(nonEmpty, oak, machine) {
		t.Fatal("the summary's result is the stack element where the stack is not empty")
	}
	if sameUnderFacts(cmpTerm("eq", fc, constTerm(0, 16)), oak, machine) {
		t.Fatal("where the stack is empty the summary's result is zero, not the element")
	}
}

// The result of a comparison is Boolean in any carrier. Its operands still
// have their original widths, including comparisons passed into another call.
func TestTrapFactIdentity(t *testing.T) {
	wide := cmpTerm("eq", paramTerm("x", 32), constTerm(0, 32))
	narrow := cmpTerm("eq", paramTerm("x", 8), constTerm(0, 8))
	choose := func(c *term) *term { return iteTerm(c, constTerm(7, 32), constTerm(9, 32)) }
	if got := newTrapFacts([]*term{truncate(wide, 1)}).settle(choose(wide)); got.kind != termConst || got.value != 7 {
		t.Fatal("a comparison should match the same comparison read at one bit")
	}
	if got := newTrapFacts([]*term{narrow}).settle(choose(wide)); got.kind != termIte {
		t.Fatal("comparing eight bits must not settle a comparison of all 32 bits")
	}
	// Both calls have Boolean arguments, but an application also observes
	// each argument's width. Only the outer predicate may change carriers.
	call := func(arg *term) *term { return applyTerm("p", 1, arg) }
	if newTrapFacts([]*term{call(wide)}).onPath(call(truncate(wide, 1))) {
		t.Fatal("application arguments with different widths matched")
	}
	word := paramTerm("flags", 64)
	bit := binaryTerm("and", word, constTerm(1, 64))
	clear := binaryTerm("xor", bit, constTerm(1, 64))
	if !newTrapFacts([]*term{clear}).onPath(truncate(clear, 1)) {
		t.Fatal("reading the flag through a one-bit carrier changed its predicate")
	}
	if got := newTrapFacts([]*term{clear}).settle(choose(word)); got.kind != termIte {
		t.Fatal("a clear low bit does not prove the full word is zero")
	}
}

func TestTrapFactsOnSharedDAG(t *testing.T) {
	fact := cmpTerm("eq", paramTerm("x", 32), constTerm(0, 32))
	for _, op := range []string{"and", "or"} {
		root := fact
		for i := 0; i < 40; i++ {
			root = &term{kind: termBinary, op: op, width: 1, left: root, right: root}
		}
		if parts := booleanParts(root, op); len(parts) != 1 || parts[0] != fact {
			t.Fatalf("%s did not preserve the unique operand", op)
		}
	}
}

func TestConditionalWordAgreesWithBitBlaster(t *testing.T) {
	word := paramTerm("flags", 8)
	selected := iteTerm(word, constTerm(1, 1), constTerm(0, 1))
	nonzero := cmpTerm("ne", word, constTerm(0, 8))
	bl := newBlaster([]string{"flags"}, map[string]int{"flags": 8})
	if bl.blast(selected)[0] != bl.blast(nonzero)[0] {
		t.Fatal("the symbolic conditional must select its first arm for every nonzero byte")
	}
	bit := binaryTerm("and", word, constTerm(1, 8))
	if sourceTrapOnPath(selected, bit) {
		t.Fatal("flags=2 takes the first arm with a clear low bit")
	}
}

// A comparison writes exactly zero or one. A mask of high register
// bits can keep the incoming high bits of a word but none of a flag.
func TestComparisonHighMaskPreservesArbitraryWords(t *testing.T) {
	word := paramTerm("word", 64)
	flag := cmpTerm("ne", word, constTerm(0, 64))
	high := constTerm(0xffffffff00000000, 64)
	masked := func(t *term) *term { return respell(binaryTerm("and", t, high)) }
	if got := masked(flag); got.kind != termConst || got.value != 0 || got.width != 64 {
		t.Fatalf("a masked comparison kept high bits: %s", got)
	}
	for _, bits := range []uint64{0, 1, 1 << 32, 1 << 63, ^uint64(0)} {
		env := map[string]uint64{"word": bits}
		if got := masked(word).eval(env); got != bits&high.value {
			t.Fatalf("masking word %#x produced %#x", bits, got)
		}
		if got := respell(binaryTerm("and", flag, constTerm(3, 64))).eval(env); got != flag.eval(env) {
			t.Fatalf("masking the low bit changed the comparison at %#x", bits)
		}
	}
}
