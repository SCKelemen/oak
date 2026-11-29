package main

import (
	"slices"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// Project the binary recording prefix and evaluate the original print guard.
// When it is false the checked empty arm leads directly to the start of the
// compaction projection. The host output in the true arm is not extracted.
func withDeletionTrace(t *testing.T, tree *ast.Program) *ast.Program {
	t.Helper()
	fn := checkedDeletion(t, tree)
	stmts := fn.Body.(*ast.BlockExpression).Block.Statements
	for i, stmt := range stmts {
		expr, ok := stmt.(*ast.ExpressionStatement)
		if !ok {
			continue
		}
		guard, ok := expr.Expression.(*ast.MatchExpression)
		if !ok || guard.Scrutinee.String() != "(sat_state(l, mem, ST_PRINT) == u32(1))" {
			continue
		}
		if len(guard.Arms) != 2 || i+1 >= len(stmts) {
			t.Fatalf("deletion print guard arms changed: %s", guard)
		}
		for arm, want := range []bool{true, false} {
			pat, ok := guard.Arms[arm].Pattern.(*ast.LiteralPattern)
			if !ok {
				t.Fatal("deletion print arm must match a boolean")
			}
			value, ok := pat.Value.(*ast.Boolean)
			if !ok || value.Value != want {
				t.Fatal("deletion print arms changed order")
			}
		}
		off, empty := guard.Arms[1].Body.(*ast.BlockExpression)
		next, startsCompaction := stmts[i+1].(*ast.VariableDeclaration)
		if !empty || len(off.Block.Statements) != 0 || !startsCompaction || next.Name.Value != "kept" {
			t.Fatal("printing-disabled deletion path no longer leads directly into compaction")
		}
		name := *fn.Name
		name.Value = "sat_delete_binary_trace"
		projection := *fn
		projection.Name = &name
		projection.ReturnType = &ast.Identifier{Value: "Bool"}
		prefix := append(slices.Clone(stmts[:i]), &ast.ExpressionStatement{Expression: guard.Scrutinee})
		projection.Body = &ast.BlockExpression{Block: &ast.BlockStatement{Statements: prefix}}
		out := *tree
		out.Statements = append(slices.Clone(tree.Statements), &projection)
		return &out
	}
	t.Fatal("missing deletion print guard")
	return nil
}
