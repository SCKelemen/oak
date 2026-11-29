package compiler

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
)

func TestSequenceEffectfulRecordFieldsAfterReturn(t *testing.T) {
	const src = returnTracePrelude + `
Pair: type = struct { left: i32, right: i32 }
choose: (b: Bool, c: Bool, set: Bool): i32 {
  row := Pair {
    left: b ? {
      x := set ? { c = true; mark(1) } | i32(0)
      c ? { return mark(x + 1) }
      mark(3)
    } | mark(4),
    right: mark(5)
  }
  row.left + row.right
}
main: (): i32 {
  assert(choose(true, false, false) == 8 && trace == 35)
  trace = 0
  assert(choose(true, false, true) == 2 && trace == 12)
  trace = 0
  assert(choose(false, false, false) == 9 && trace == 45)
  42
}`
	// Compare exact checked nodes with the position-only lookup a backend
	// has after copying syntax. Nested continuations may share the source
	// position of a call while computing a different type at each level.
	lowered, err := New().WithSource("field_type.oak", src).Lower().Get()
	if err != nil {
		t.Fatal(err)
	}
	checker := lowered.Model.TypeChecker
	walkNodes(lowered.Model.Tree.Root, func(n ast.Node) {
		block, ok := n.(*ast.BlockExpression)
		if !ok || !block.ReturnContinuation {
			return
		}
		exact := checker.Env().CheckedExpressionType(block)
		if exact == nil {
			return
		}
		tok, _ := ast.ExpressionToken(block)
		position, found := checker.ExpressionTypeAt(tok)
		if !found || !exact.Equals(position) {
			t.Fatalf("continuation at %d:%d: checked %v, position lookup %v", tok.Line, tok.Column, exact, position)
		}
	})
	if got := interpretChecked(t, src); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	if got := buildAndReturn(t, "record_field_type", src); got != 42 {
		t.Fatalf("C returned %d", got)
	}
}
