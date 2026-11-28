package asm

import "testing"

func TestBDDStorageAtNodeBudget(t *testing.T) {
	b := newBDD(6)
	if b.apply(opOr, bddTrue, bddFalse) != bddTrue || cap(b.unique.entries) != 0 || cap(b.memo.entries) != 0 {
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
