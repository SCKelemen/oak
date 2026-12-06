package prove

import (
	"strings"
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

// The walk read a literal's fields through Fields first, in the order of
// their names, so a reader that keeps its first find (the operation a Lean
// row names, the reserved name synthesis refuses) named the field whose
// name sorts first. It reads them in the order the source writes them, and
// a value Fields holds apart after them.
func TestWalkReadsARecordInSourceOrder(t *testing.T) {
	first, second, apart := &ast.Identifier{Value: "first"}, &ast.Identifier{Value: "second"}, &ast.Identifier{Value: "apart"}
	literal := &ast.RecordLiteral{
		Fields:     map[string]ast.Expression{"z": first, "a": second, "m": apart},
		FieldOrder: []ast.RecordField{{Name: "z", Value: first}, {Name: "a", Value: second}},
	}
	var order []string
	walkAST(literal, func(n ast.Node) {
		if id, isIdentifier := n.(*ast.Identifier); isIdentifier {
			order = append(order, id.Value)
		}
	})
	if got := strings.Join(order, " "); got != "first second apart" {
		t.Errorf("visited %q, want the source's order and then the value held apart: %q", got, "first second apart")
	}
}
