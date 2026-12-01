package main

import (
	"slices"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// Expose the inline ITE cache accesses without pulling the scheduler and its
// mutable I/O state into a pure cache contract. Keep the actual address,
// comparison, flipped result, and stores from the checked tree.
func withBDDCache(t *testing.T, program *ast.Program) *ast.Program {
	t.Helper()
	out := *program
	out.Statements = slices.Clone(out.Statements)
	var get, put, restrict bool
	for _, stmt := range program.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok {
			continue
		}
		// Project each production write, including the slot expression and the
		// key sent to that slot. The cache proof checks both call sites.
		switch fn.Name.Value {
		case "bdd_apply":
			out.Statements = append(out.Statements, binaryCachePublication(t, fn, "apply_cache_put", "op", "x", "y", "r"))
		case "restrict_run":
			out.Statements = append(out.Statements, binaryCachePublication(t, fn, "restrict_cache_put", "e", "key", "r"))
			first := fn.Body.(*ast.BlockExpression).Block.Statements[0]
			key, ok := first.(*ast.VariableDeclaration)
			if !ok || key.Name.Value != "key" {
				t.Fatal("restrict_run no longer begins with the packed variable and value")
			}
			projection := *fn
			projection.Name = &ast.Identifier{Value: "restrict_cache_key"}
			projection.Parameters = slices.Clone(fn.Parameters[3:])
			projection.Body = key.Value
			out.Statements = append(out.Statements, &projection)
			restrict = true
		case "diagram_ite":
			visitBDDCacheBlocks(fn.Body.(*ast.BlockExpression).Block, func(body []ast.Statement) {
				for i, stmt := range body {
					slot, ok := stmt.(*ast.VariableDeclaration)
					if !ok || slot.Name.Value != "slot" {
						continue
					}
					if i+1 >= len(body) {
						t.Fatal("missing cache access after ITE slot calculation")
					}
					projection := *fn
					projection.Parameters = slices.Clone(fn.Parameters[:2])
					params := []string{"c", "t", "e"}
					var actions []ast.Statement
					switch body[i+1].(type) {
					case *ast.VariableDeclaration:
						if get || i+2 >= len(body) {
							t.Fatal("ambiguous or missing ITE cache lookup")
						}
						get = true
						projection.Name = &ast.Identifier{Value: "ite_cache_get"}
						params = append(params, "flip")
						branch := body[i+2].(*ast.ExpressionStatement).Expression.(*ast.MatchExpression)
						hit := branch.Arms[0].Body.(*ast.BlockExpression).Block.Statements[0].(*ast.AssignmentStatement)
						if hit.Name.Value != "result" || len(branch.Arms) != 2 {
							t.Fatal("ITE cache hit no longer returns cached result")
						}
						choice := *branch
						arms := slices.Clone(branch.Arms)
						hitArm, missArm := *arms[0], *arms[1]
						hitArm.Body, missArm.Body = hit.Value, &ast.Identifier{Value: "NONE"}
						choice.Arms = []*ast.MatchArm{&hitArm, &missArm}
						actions = []ast.Statement{slot, body[i+1], &ast.ExpressionStatement{Expression: &choice}}
					case *ast.IndexAssignmentStatement:
						if put || i+5 >= len(body) {
							t.Fatal("ambiguous or incomplete ITE cache publication")
						}
						put = true
						for _, store := range body[i+1 : i+5] {
							if _, ok := store.(*ast.IndexAssignmentStatement); !ok {
								t.Fatal("ITE cache stores no longer contiguous")
							}
						}
						next, ok := body[i+5].(*ast.AssignmentStatement)
						if !ok || next.Name.Value != "result" {
							t.Fatal("ITE cache publication boundary changed")
						}
						projection.Name = &ast.Identifier{Value: "ite_cache_put"}
						projection.ReturnType = &ast.Identifier{Value: "()"}
						params = append(params, "r")
						actions = slices.Clone(body[i : i+5])
					default:
						t.Fatal("unexpected ITE cache access")
					}
					for _, n := range params {
						projection.Parameters = append(projection.Parameters, &ast.FunctionParameter{
							Name: &ast.Identifier{Value: n}, Type: &ast.Identifier{Value: "u32"},
						})
					}
					projection.Body = &ast.BlockExpression{Block: &ast.BlockStatement{Statements: actions}}
					out.Statements = append(out.Statements, &projection)
				}
			})
		}
	}
	if !get || !put || !restrict {
		t.Fatal("missing production cache operations")
	}
	return &out
}

func binaryCachePublication(t *testing.T, fn *ast.FunctionStatement, name string, params ...string) *ast.FunctionStatement {
	t.Helper()
	var publication *ast.InvocationExpression
	visitBDDCacheBlocks(fn.Body.(*ast.BlockExpression).Block, func(body []ast.Statement) {
		for _, stmt := range body {
			expr, ok := stmt.(*ast.ExpressionStatement)
			if !ok {
				continue
			}
			call, ok := expr.Expression.(*ast.InvocationExpression)
			if !ok || call.Function.String() != "cache_put" {
				continue
			}
			if publication != nil {
				t.Fatalf("ambiguous cache publication in %s", fn.Name)
			}
			publication = call
		}
	})
	if publication == nil {
		t.Fatalf("missing cache publication in %s", fn.Name)
	}
	projection := *fn
	projection.Name = &ast.Identifier{Value: name}
	projection.ReturnType = &ast.Identifier{Value: "()"}
	projection.Parameters = slices.Clone(fn.Parameters[:2])
	for _, n := range params {
		projection.Parameters = append(projection.Parameters, &ast.FunctionParameter{Name: &ast.Identifier{Value: n}, Type: &ast.Identifier{Value: "u32"}})
	}
	projection.Body = publication
	return &projection
}

func visitBDDCacheBlocks(b *ast.BlockStatement, visit func([]ast.Statement)) {
	visit(b.Statements)
	for _, stmt := range b.Statements {
		switch s := stmt.(type) {
		case *ast.WhileStatement:
			visitBDDCacheBlocks(s.Body, visit)
		case *ast.ExpressionStatement:
			match, ok := s.Expression.(*ast.MatchExpression)
			if !ok {
				continue
			}
			for _, arm := range match.Arms {
				if child, ok := arm.Body.(*ast.BlockExpression); ok {
					visitBDDCacheBlocks(child.Block, visit)
				}
			}
		}
	}
}
