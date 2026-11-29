package main

import (
	"slices"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// Extract every checked statement of sat_reduce through the deletion-marking
// pass. The boundary is the guard whose first action calls the I/O-bearing
// compactor. No lock scan, threshold calculation, or marking body is rebuilt.
func withReduceMarks(t *testing.T, tree *ast.Program) *ast.Program {
	t.Helper()
	for _, decl := range tree.Statements {
		fn, ok := decl.(*ast.FunctionStatement)
		if !ok || fn.Name.Value != "sat_reduce" {
			continue
		}
		body := fn.Body.(*ast.BlockExpression).Block
		for i, stmt := range body.Statements {
			expr, ok := stmt.(*ast.ExpressionStatement)
			if !ok {
				continue
			}
			guard, ok := expr.Expression.(*ast.MatchExpression)
			if !ok || guard.Scrutinee.String() != "(dropped > u32(0))" || len(guard.Arms) < 1 {
				continue
			}
			arm, ok := guard.Arms[0].Body.(*ast.BlockExpression)
			if !ok || len(arm.Block.Statements) == 0 || arm.Block.Statements[0].String() != "sat_delete_marked(l, mem)" {
				t.Fatal("sat_reduce compaction handoff changed")
			}
			projection := *fn
			name := *fn.Name
			name.Value = "sat_reduce_marks"
			projection.Name = &name
			projection.Body = &ast.BlockExpression{Block: &ast.BlockStatement{Statements: slices.Clone(body.Statements[:i])}}
			out := *tree
			out.Statements = append(slices.Clone(tree.Statements), &projection)
			return &out
		}
	}
	t.Fatal("missing sat_reduce compaction handoff")
	return nil
}
