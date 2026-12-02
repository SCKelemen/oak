package typechecker

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
)

// Where a body ends without a value.
//
// A function that yields a value, a function literal with a declared
// result, and an arm of a conditional that is a value are each held to a
// type, and each can end without a value: the body's last statement is a
// declaration, a loop or a bare block, which is a statement whose value is
// `()` whatever its last expression is (docs/spec/10-syntax.md section
// 2d), or a path through it leaves a guard and reaches the end
// (section 2e). The diagnostic that says so ("expected return type u32,
// got ()") stood at the function's name, and at the arm's opening, whatever
// the body held. It stands where the body ends: at its last statement,
// which is the statement to change, or, where the return lowering marked
// the end of a path (parser/return_blocks.go), at the block that path
// leaves.

// whereValueEnds is the node a diagnostic about body names when found, the
// type body yields, is `()`: the last statement of a block, and the body
// itself when it holds no statement or is one expression. For any other
// type, and for a node that has no position, it is otherwise.
func whereValueEnds(body ast.Expression, found Type, otherwise ast.Node) ast.Node {
	if _, unit := found.(*UnitType); !unit || absent(body) {
		return otherwise
	}
	var end ast.Node = body
	if block, isBlock := body.(*ast.BlockExpression); isBlock && block.Block != nil && len(block.Block.Statements) > 0 {
		end = block.Block.Statements[len(block.Block.Statements)-1]
	}
	if absent(end) || diagnostic.NodeToRange(end) == (lsp.Range{}) {
		return otherwise
	}
	return end
}
