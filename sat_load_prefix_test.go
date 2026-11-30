package main

import (
	"slices"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// Use the unmodified initialization and clause-loading statements and the
// caller's own success flag. The following guard enters preprocessing, which
// includes external proof-record I/O.
func withLoadPrefix(t *testing.T, tree *ast.Program) *ast.Program {
	t.Helper()
	for _, decl := range tree.Statements {
		fn, ok := decl.(*ast.FunctionStatement)
		if !ok || fn.Name.Value != "sat_init" {
			continue
		}
		body := fn.Body.(*ast.BlockExpression).Block.Statements
		if len(body) < 4 {
			t.Fatal("sat_init loading boundary absent")
		}
		end := len(body) - 2
		guardStmt, guardOK := body[end].(*ast.ExpressionStatement)
		result, resultOK := body[end+1].(*ast.ExpressionStatement)
		test, testOK := body[end-1].(*ast.AssignmentStatement)
		if !guardOK || !resultOK || result.Expression.String() != "ok" || !testOK ||
			test.Name.Value != "ok" || test.Value.String() != "(ok && (at == end))" {
			t.Fatalf("sat_init loading boundary changed at %s", body[end-1])
		}
		guard, ok := guardStmt.Expression.(*ast.MatchExpression)
		if !ok || guard.Scrutinee.String() != "ok" || len(guard.Arms) == 0 {
			t.Fatal("sat_init no longer dispatches on the result of clause loading")
		}
		then, ok := guard.Arms[0].Body.(*ast.BlockExpression)
		if !ok || len(then.Block.Statements) < 2 || then.Block.Statements[0].String() != "sat_set(l, mem, ST_NEXT_ID, (clause_count + u32(1)))" {
			t.Fatal("sat_init handoff from loading to preprocessing changed")
		}
		projection := *fn
		name := *fn.Name
		name.Value = "sat_load_formula_pass"
		projection.Name = &name
		projection.Body = &ast.BlockExpression{Block: &ast.BlockStatement{Statements: append(slices.Clone(body[:end]), result)}}
		out := *tree
		out.Statements = append(slices.Clone(tree.Statements), &projection)
		return &out
	}
	t.Fatal("sat_init absent from checked solver")
	return nil
}
