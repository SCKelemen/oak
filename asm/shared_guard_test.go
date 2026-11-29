package asm

import "testing"

func TestSharedGuardAbstractionPreservesIndependentInputs(t *testing.T) {
	x, y := paramTerm("x", 8), paramTerm("y", 8)
	large := x
	for i := range 150 {
		condition := cmpTerm("eq", y, constTerm(uint64(i), 8))
		large = iteTerm(condition, binaryTerm("xor", large, y), large)
	}
	// This input deliberately uses a name in the abstraction's namespace.
	input := paramTerm("guard#1", 8)
	zero := constTerm(0, 8)
	a := truncate(cmpTerm("eq", large, zero), 1)
	b := truncate(cmpTerm("eq", input, zero), 1)
	one := constTerm(1, 1)
	both := conjoin(a, b)
	width := func(string) int { return 8 }
	if !decideAbstractingShared(one, both, conjoin(b, a), width, false) {
		t.Fatal("commuting two guards lost the shared value")
	}
	if !decideAbstractingShared(one, both, a, width, true) {
		t.Fatal("a conjunction must imply its first atom")
	}
	// x=y=0, guard#1=1: the left is true and the right is false.
	// Aliasing a fresh variable with the existing input would admit it.
	wrong := conjoin(truncate(cmpTerm("eq", large, input), 1), b)
	env := map[string]uint64{"x": 0, "y": 0, "guard#1": 1}
	if a.eval(env) != 1 || wrong.eval(env) != 0 || decideAbstractingShared(one, a, wrong, width, true) {
		t.Fatal("a distinct large term or input was conflated")
	}
}

func TestSharedMemoryValuesRetainHighBits(t *testing.T) {
	index := paramTerm("i", 8)
	value := selectTerm("s", index, 64)
	for i := range 140 {
		when := cmpTerm("eq", index, constTerm(uint64(i), 8))
		value = iteTerm(when, binaryTerm("xor", value, constTerm(uint64(i), 64)), value)
	}
	other := paramTerm("other", 64)
	left := binaryTerm("add", value, other)
	width := func(name string) int {
		if name == "i" {
			return 8
		}
		return 64
	}
	one := constTerm(1, 1)
	right := binaryTerm("add", other, value)
	if !decideAbstractingShared(one, left, right, width, false) {
		t.Fatal("the same load plus the same operand must agree in either order")
	}
	wrong := binaryTerm("xor", right, constTerm(1<<63, 64))
	if decideAbstractingShared(one, left, wrong, width, false) {
		t.Fatal("the shared value lost its high bit")
	}
}
