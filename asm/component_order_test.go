package asm

import (
	"fmt"
	"testing"
)

// All comparisons belong to one wide disjunction. Its operands form distinct
// strong components, with overlapping weak links from the nested disjunctions.
func wideComponentOrder(size int) ([]string, map[string]int, *term, *term) {
	names := make([]string, size)
	widths := make(map[string]int, size)
	conditions := make([]*term, size)
	for i := range names {
		name := fmt.Sprintf("p%04d", i)
		names[i] = name
		widths[name] = 32
		conditions[i] = truncate(cmpTerm("eq", paramTerm(name, 32), constTerm(1, 32)), 1)
	}
	side := conditions[0]
	for len(conditions) > 1 {
		var next []*term
		for i := 0; i < len(conditions); i += 2 {
			joined := conditions[i]
			if i+1 < len(conditions) {
				joined = binaryTerm("or", joined, conditions[i+1])
			}
			next = append(next, joined)
		}
		conditions = next
	}
	return names, widths, conditions[0], side
}

func TestWideComponentOrder(t *testing.T) {
	names, widths, premise, side := wideComponentOrder(64)
	// The disconnected parameter occurs first in the parameter list but is
	// reached after every block weakly connected to the side.
	names = append([]string{"isolated"}, names...)
	widths["isolated"] = 32
	bl := componentBlaster(names, widths, premise, side, constTerm(0, 1))
	if bl == nil {
		t.Fatal("expected distinct components")
	}
	// Starting at p0000 visits all remaining blocks in lexical order.
	// The variable layout reverses that walk.
	if bl.groupBase["isolated"] != 0 {
		t.Fatal("disconnected block must precede the reversed breadth-first walk")
	}
	for i, name := range names[1:] {
		if got, want := bl.groupBase[name], 64*(len(names)-1-i); got != want {
			t.Fatalf("%s starts at %d, want %d", name, got, want)
		}
	}
}

func BenchmarkWideComponentOrder(b *testing.B) {
	for _, size := range []int{64, 256} {
		b.Run(fmt.Sprint(size), func(b *testing.B) {
			names, widths, premise, side := wideComponentOrder(size)
			zero := constTerm(0, 1)
			b.ReportAllocs()
			for b.Loop() {
				componentBlaster(names, widths, premise, side, zero)
			}
		})
	}
}

// One comparison joins every operand of the sum. A separate parameter keeps
// the component ordering active when the verifier lays out these variables.
func strongComponentOrder(size int) ([]string, map[string]int, *term, *term) {
	names := []string{"isolated"}
	widths := map[string]int{"isolated": 32}
	sum := constTerm(0, 32)
	for i := 0; i < size; i++ {
		name := fmt.Sprintf("p%04d", i)
		names = append(names, name)
		widths[name] = 32
		sum = binaryTerm("add", sum, paramTerm(name, 32))
	}
	return names, widths, cmpTerm("eq", sum, constTerm(1, 32)), paramTerm(names[1], 32)
}

func TestStrongComponentOrder(t *testing.T) {
	names, widths, premise, side := strongComponentOrder(32)
	bl := componentBlaster(names, widths, premise, side, constTerm(0, 32))
	if bl == nil || bl.groupBase["isolated"] != 0 {
		t.Fatal("expected the isolated parameter before the sum")
	}
	for i, name := range names[1:] {
		if bl.groupBase[name] != 64 || bl.groupPos[name] != i || bl.groupSize[name] != len(names)-1 {
			t.Fatalf("%s: base %d, position %d, size %d", name, bl.groupBase[name], bl.groupPos[name], bl.groupSize[name])
		}
	}
}

func BenchmarkStrongComponentOrder(b *testing.B) {
	for _, size := range []int{256, 1024} {
		b.Run(fmt.Sprint(size), func(b *testing.B) {
			names, widths, premise, side := strongComponentOrder(size)
			zero := constTerm(0, 32)
			b.ReportAllocs()
			for b.Loop() {
				componentBlaster(names, widths, premise, side, zero)
			}
		})
	}
}
