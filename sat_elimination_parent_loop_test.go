package main

import (
	"slices"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// Extract the checked push-and-mark loop inside the per-pivot capacity arm.
// The surrounding elimination pass also writes a text proof through host I/O.
func withPositiveParentLoop(t *testing.T, tree *ast.Program) *ast.Program {
	t.Helper()
	for _, stmt := range tree.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok || fn.Name.Value != "sat_eliminate" {
			continue
		}
		for _, st := range fn.Body.(*ast.BlockExpression).Block.Statements {
			outer, ok := st.(*ast.WhileStatement)
			if !ok {
				continue
			}
			for _, st := range outer.Body.Statements {
				arm := firstEliminationArm(st, "")
				if arm == nil || len(arm.Statements) == 0 {
					continue
				}
				plan, ok := arm.Statements[0].(*ast.VariableDeclaration)
				if !ok || plan.Name.Value != "positives" || plan.Value.String() != "sat_positive_parents(l, mem, pos_from, pos_to)" {
					continue
				}
				projected := *fn
				projected.Name = &ast.Identifier{Value: "sat_save_positive_parents"}
				projected.Parameters = slices.Clone(fn.Parameters)
				for _, parameter := range [][2]string{{"pos", "u32"}, {"pos_from", "u32"}, {"pos_to", "u32"}, {"fits", "Bool"}} {
					projected.Parameters = append(projected.Parameters, &ast.FunctionParameter{
						Name: &ast.Identifier{Value: parameter[0]}, Type: &ast.Identifier{Value: parameter[1]},
					})
				}
				projected.ReturnType = &ast.Identifier{Value: "Bool"}
				projected.Body = positiveParentBody(t, arm)
				out := *tree
				out.Statements = append(slices.Clone(tree.Statements), &projected)
				return &out
			}
		}
	}
	t.Fatal("missing production positive parent scan")
	return nil
}

func positiveParentBody(t *testing.T, arm *ast.BlockStatement) *ast.BlockExpression {
	t.Helper()
	var index *ast.VariableDeclaration
	for _, st := range arm.Statements {
		if decl, ok := st.(*ast.VariableDeclaration); ok && decl.Name.Value == "k" {
			index = decl
		}
		commit := firstEliminationArm(st, "(admissible && capacity)")
		if commit == nil || index == nil {
			continue
		}
		body := commit.Statements
		for i, next := range body {
			reset, ok := next.(*ast.AssignmentStatement)
			if !ok || reset.Name.Value != "k" || reset.Value.String() != "pos_from" {
				continue
			}
			if i+2 >= len(body) {
				t.Fatal("missing positive parent loop and negative-side handoff")
			}
			loop, ok := body[i+1].(*ast.WhileStatement)
			if !ok || loop.Condition.String() != "((k < pos_to) && fits)" || body[i+2].String() != "k = neg_from" {
				t.Fatal("positive parent loop or handoff changed")
			}
			local := *index
			local.Value = reset.Value
			result := &ast.ExpressionStatement{Expression: &ast.Identifier{Value: "fits"}}
			return &ast.BlockExpression{Block: &ast.BlockStatement{Statements: []ast.Statement{&local, loop, result}}}
		}
	}
	t.Fatal("missing production positive parent loop")
	return nil
}

func firstEliminationArm(stmt ast.Statement, guard string) *ast.BlockStatement {
	expr, ok := stmt.(*ast.ExpressionStatement)
	if !ok {
		return nil
	}
	choice, ok := expr.Expression.(*ast.MatchExpression)
	if !ok || len(choice.Arms) == 0 || (guard != "" && choice.Scrutinee.String() != guard) {
		return nil
	}
	body, ok := choice.Arms[0].Body.(*ast.BlockExpression)
	if !ok {
		return nil
	}
	return body.Block
}
