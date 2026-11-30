package main

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
)

// Model reconstruction writes the returned assignment after CDCL has finished
// using its signed lookup table. Check that the only reconstruction call is
// immediately followed by publishing the terminal status and leaving search.
func TestOakSATModelExtensionIsTerminal(t *testing.T) {
	model, err := compiler.New().WithPackageDir(filepath.Join("prove", "solver")).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	var solve *ast.FunctionStatement
	reconstructions := 0
	for _, stmt := range model.Tree.Root.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok {
			reconstructions += strings.Count(fn.Body.String(), "sat_extend(")
			if fn.Name.Value == "sat_solve" {
				solve = fn
			}
		}
	}
	if solve == nil || reconstructions != 1 {
		t.Fatalf("expected sat_solve and a single sat_extend call, found %d calls", reconstructions)
	}

	branch := func(stmt ast.Statement) *ast.MatchExpression {
		t.Helper()
		if expr, ok := stmt.(*ast.ExpressionStatement); ok {
			if m, ok := expr.Expression.(*ast.MatchExpression); ok {
				return m
			}
		}
		t.Fatalf("expected a conditional, found %T", stmt)
		return nil
	}
	otherwise := func(m *ast.MatchExpression) []ast.Statement {
		t.Helper()
		_, no, ok := m.BoolBranches()
		block, isBlock := no.(*ast.BlockExpression)
		if !ok || !isBlock {
			t.Fatal("expected a false branch with a statement block")
		}
		return block.Block.Statements
	}

	body := solve.Body.(*ast.BlockExpression).Block.Statements
	if len(body) != 3 || body[2].String() != "sat_state(l, mem, ST_STATUS)" {
		t.Fatal("sat_solve must return status directly after its search loop")
	}
	const running = "(sat_state(l, mem, ST_STATUS) == SAT_RUNNING)"
	probe := branch(body[0])
	if probe.Scrutinee.String() != "(((sat_state(l, mem, ST_PENDING) == SAT_NONE) && "+running+") && (sat_state(l, mem, ST_CONFLICTS) == u32(0)))" || len(otherwise(probe)) != 0 {
		t.Fatalf("initial probing must require an active solver: %s", probe.String())
	}
	loop, ok := body[1].(*ast.WhileStatement)
	if !ok || loop.Condition.String() != running || len(loop.Body.Statements) == 0 {
		t.Fatal("search must require a running solver")
	}
	tail := loop.Body.Statements[len(loop.Body.Statements)-1]
	decision := otherwise(branch(tail))
	if len(decision) != 1 {
		t.Fatal("unexpected statements after the decision")
	}
	finish := otherwise(branch(decision[0]))
	if len(finish) != 2 || finish[0].String() != "sat_extend(l, mem)" ||
		finish[1].String() != "sat_set(l, mem, ST_STATUS, SAT_SATISFIABLE)" {
		t.Fatal("model extension must immediately publish the terminal status")
	}
}
