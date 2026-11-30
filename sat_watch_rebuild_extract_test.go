package main

import (
	"slices"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// Project the entire suffix after reason remapping. Only the kept count
// crosses the boundary. The two former loop counters are rebound at their
// original resets, with the checked initializers and loop bodies intact.
func withWatchRebuild(t *testing.T, tree *ast.Program) *ast.Program {
	t.Helper()
	deletion := checkedDeletion(t, tree)
	body := deletion.Body.(*ast.BlockExpression).Block.Statements
	var kept, index, clause *ast.VariableDeclaration
	for start, stmt := range body {
		decl, ok := stmt.(*ast.VariableDeclaration)
		if !ok {
			continue
		}
		switch decl.Name.Value {
		case "kept":
			kept = decl
		case "i":
			index = decl
		case "c":
			clause = decl
		case "total_lits":
			if kept == nil || index == nil || clause == nil || start == 0 || len(body)-start != 5 {
				t.Fatal("watch rebuild suffix or captured locals changed")
			}
			reason, reasonOK := body[start-1].(*ast.WhileStatement)
			resetI, iOK := body[start+1].(*ast.AssignmentStatement)
			heads, headsOK := body[start+2].(*ast.WhileStatement)
			resetC, cOK := body[start+3].(*ast.AssignmentStatement)
			rows, rowsOK := body[start+4].(*ast.WhileStatement)
			if !reasonOK || reason.Condition.String() != "(i < n)" ||
				!iOK || resetI.Name.Value != index.Name.Value || !headsOK || heads.Condition.String() != "(i < total_lits)" ||
				!cOK || resetC.Name.Value != clause.Name.Value || !rowsOK || rows.Condition.String() != "(c < kept)" {
				t.Fatal("watch rebuild boundary, counter resets, or loop order changed")
			}

			i, c := *index, *clause
			i.Value, c.Value = resetI.Value, resetC.Value
			pass := slices.Clone(body[start:])
			pass[1], pass[3] = &i, &c
			projection := *deletion
			name := *deletion.Name
			name.Value = "sat_rebuild_watches_pass"
			projection.Name = &name
			projection.Parameters = append(slices.Clone(deletion.Parameters), &ast.FunctionParameter{Name: kept.Name, Type: kept.Type})
			projection.Body = &ast.BlockExpression{Block: &ast.BlockStatement{Statements: pass}}
			out := *tree
			out.Statements = append(slices.Clone(tree.Statements), &projection)
			return &out
		}
	}
	t.Fatal("missing watch rebuild after reason remapping")
	return nil
}
