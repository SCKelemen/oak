package main

import (
	"slices"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// Project the exact arena updates in the successful elimination arm. The
// enclosing row construction and the final call into host I/O are separate.
func withEliminationMark(t *testing.T, original *ast.Program) *ast.Program {
	t.Helper()
	for _, declaration := range original.Statements {
		fn, ok := declaration.(*ast.FunctionStatement)
		if !ok || fn.Name.Value != "sat_eliminate" {
			continue
		}
		body := fn.Body.(*ast.BlockExpression).Block
		var variable *ast.VariableDeclaration
		var marks []*ast.BlockStatement
		var visit func(ast.Node)
		visit = func(node ast.Node) {
			switch n := node.(type) {
			case *ast.BlockExpression:
				visit(n.Block)
			case *ast.BlockStatement:
				for _, stmt := range n.Statements {
					visit(stmt)
				}
			case *ast.WhileStatement:
				visit(n.Body)
			case *ast.ExpressionStatement:
				visit(n.Expression)
			case *ast.MatchExpression:
				for i, arm := range n.Arms {
					if block, ok := arm.Body.(*ast.BlockExpression); ok && len(block.Block.Statements) != 0 {
						last := block.Block.Statements[len(block.Block.Statements)-1]
						if i == 0 && n.Scrutinee.String() == "fits" && last.String() == "any_marked = true" {
							marks = append(marks, block.Block)
						}
					}
					visit(arm.Body)
				}
			}
		}
		for _, stmt := range body.Statements {
			if decl, ok := stmt.(*ast.VariableDeclaration); ok && decl.Name.Value == "v" {
				variable = decl
			}
		}
		visit(body)
		if variable == nil || len(marks) != 1 {
			t.Fatalf("expected one successful variable elimination mark, found %d", len(marks))
		}
		mark := *fn
		name := *fn.Name
		name.Value = "sat_elimination_mark"
		mark.Name = &name
		mark.Parameters = append(slices.Clone(fn.Parameters), &ast.FunctionParameter{Name: variable.Name, Type: variable.Type})
		stmts := marks[0].Statements
		mark.Body = &ast.BlockExpression{Block: &ast.BlockStatement{Statements: slices.Clone(stmts[:len(stmts)-1])}}
		tree := *original
		tree.Statements = append(slices.Clone(original.Statements), &mark)
		return &tree
	}
	t.Fatal("sat_eliminate absent from checked solver")
	return nil
}
