package asm

import (
	"slices"
	"testing"
)

func TestBDDStorageAtNodeBudget(t *testing.T) {
	b := newBDD(6)
	if b.apply(opOr, bddTrue, bddFalse) != bddTrue || cap(b.unique) != 0 || cap(b.memo.entries) != 0 {
		t.Fatal("terminal operation allocated a table or returned the wrong edge")
	}
	x, y := b.variable(0), b.variable(1)
	if cap(b.memo.entries) != 0 {
		t.Fatal("variable construction allocated the operation cache")
	}
	both := b.apply(opAnd, x, y)
	b.variable(2)
	b.variable(3)
	if len(b.nodes) != b.budget || cap(b.nodes) != b.budget || b.exceeded {
		t.Fatalf("arena at budget: %d nodes, capacity %d, exceeded %v", len(b.nodes), cap(b.nodes), b.exceeded)
	}
	if b.variable(0) != x || b.apply(opAnd, y, x) != both || b.exceeded {
		t.Fatal("existing edges must be reusable at the node budget")
	}
	if b.variable(4) != bddFalse || !b.exceeded || len(b.nodes) != b.budget {
		t.Fatal("new node admitted past budget")
	}
}

// These two distinct normalized triples have the same 32-bit hash. They
// must stay distinct, and keep their original edges when the table grows.
func TestBDDUniqueCollisionAcrossGrowth(t *testing.T) {
	b := newBDD(bddInitialTableCapacity + 8)
	child := b.variable(bddTerminalVar - 1)
	first := b.mk(5, bddTrue, bddFalse)
	second := b.mk(448674988, b.not(child), bddFalse)
	if first == second {
		t.Fatal("two distinct keys received the same edge")
	}
	check := func() {
		t.Helper()
		count := len(b.nodes)
		if b.mk(5, bddTrue, bddFalse) != first || b.mk(448674988, b.not(child), bddFalse) != second ||
			b.mk(448674988, child, bddTrue) != b.not(second) || len(b.nodes) != count {
			t.Fatal("looking up a colliding key or its complement lost its canonical edge")
		}
	}
	check()
	for i := range bddInitialTableCapacity {
		b.variable(i + 16)
	}
	if len(b.unique) <= bddInitialTableCapacity || b.exceeded {
		t.Fatal("expected the unique table to grow within the node budget")
	}
	check()
}

// TestBDDBoundedCacheKeepsDiagrams checks that the operation cache is a
// cache: held to its first allocation, so that it fills and overwrites, the
// engine builds the same diagram, node for node, as under its usual limit.
// A lookup in the full table also has to end (opCacheProbes).
func TestBDDBoundedCacheKeepsDiagrams(t *testing.T) {
	build := func(limit int) (*bdd, []int) {
		d := newBDD(blastNodeBudget)
		d.memo.limit = limit
		x := benchVector(d, 0, 2, 10)
		y := benchVector(d, 1, 2, 10)
		return d, benchMultiply(d, x, y)
	}
	usual, product := build(opCacheMaxEntries)
	small, smallProduct := build(bddInitialTableCapacity)
	if len(small.memo.entries) != bddInitialTableCapacity || 2*small.memo.count <= bddInitialTableCapacity {
		t.Fatalf("the held cache has %d slots, %d full; want %d slots, past half full", len(small.memo.entries), small.memo.count, bddInitialTableCapacity)
	}
	if len(usual.memo.entries) <= 2*bddInitialTableCapacity {
		t.Fatalf("the usual cache stayed at %d slots: the held one would not have overwritten", len(usual.memo.entries))
	}
	if usual.exceeded || small.exceeded || !slices.Equal(usual.nodes, small.nodes) || !slices.Equal(product, smallProduct) {
		t.Fatalf("overwriting the cache changed the diagram: %d nodes against %d", len(small.nodes), len(usual.nodes))
	}
}
