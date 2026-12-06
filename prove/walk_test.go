package prove

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// A record literal holds each field's value in Fields and again in
// FieldOrder (ast.RecordLiteral). The prover's walk (walkAST) went through
// both, so the field of a literal nested n deep was visited 2^n times by
// every reader that walks a body (D109); and it visited a node that a field
// holds as an expression twice, at the interface and at its pointer: 2^17
// times for the leaf below. It now visits a node the two views hold once,
// and each of two values they hold apart once.
func TestWalkVisitsARecordFieldOnce(t *testing.T) {
	leaf := &ast.Identifier{Value: "x"}
	var node ast.Expression = leaf
	const depth = 16
	for i := 0; i < depth; i++ {
		node = &ast.RecordLiteral{
			Fields:     map[string]ast.Expression{"f": node},
			FieldOrder: []ast.RecordField{{Name: "f", Value: node}},
		}
	}
	visits := 0
	walkAST(node, func(n ast.Node) {
		if n == ast.Node(leaf) {
			visits++
		}
	})
	if visits != 1 {
		t.Errorf("the field of a literal %d deep was visited %d times, want once", depth, visits)
	}

	other := &ast.Identifier{Value: "y"}
	apart := &ast.RecordLiteral{
		Fields:     map[string]ast.Expression{"f": leaf},
		FieldOrder: []ast.RecordField{{Name: "f", Value: other}},
	}
	seen := map[string]int{}
	walkAST(apart, func(n ast.Node) {
		if id, isIdent := n.(*ast.Identifier); isIdent {
			seen[id.Value]++
		}
	})
	if seen["x"] != 1 || seen["y"] != 1 {
		t.Errorf("a literal whose two views hold apart: visits %v, want x and y once each", seen)
	}
}
