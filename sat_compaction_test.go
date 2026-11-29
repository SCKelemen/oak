package main

import (
	"slices"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// Project the checked initialization, loop, and three following state writes.
// Only the count captured at function entry crosses the projection boundary.
func withClauseCompaction(t *testing.T, tree *ast.Program) *ast.Program {
	t.Helper()
	fn := checkedDeletion(t, tree)
	stmts := fn.Body.(*ast.BlockExpression).Block.Statements
	var count, index *ast.VariableDeclaration
	for i, stmt := range stmts {
		decl, ok := stmt.(*ast.VariableDeclaration)
		if !ok {
			continue
		}
		switch decl.Name.Value {
		case "clauses":
			count = decl
		case "c":
			index = decl
		case "kept":
			if count == nil || index == nil || i+7 >= len(stmts) || count.Value.String() != "sat_state(l, mem, ST_CLAUSES)" {
				t.Fatal("compaction prelude or clause count changed")
			}
			used, ok := stmts[i+1].(*ast.VariableDeclaration)
			reset, resetOK := stmts[i+2].(*ast.AssignmentStatement)
			loop, loopOK := stmts[i+3].(*ast.WhileStatement)
			next, nextOK := stmts[i+7].(*ast.AssignmentStatement)
			if !ok || used.Name.Value != "used" || !resetOK || reset.Name.Value != index.Name.Value ||
				!loopOK || loop.Condition.String() != "(c < clauses)" || !nextOK || next.Name.Value != "i" {
				t.Fatal("compaction pass boundary changed")
			}

			// Before this pass the saved count occurs only in read-only loop
			// conditions. In particular, the projected parameter cannot have
			// been reassigned in the nested trace/record branches.
			begin, end := count.Name.Token.ByteEnd, decl.Name.Token.ByteStart
			if begin < len("clauses") || end <= begin || end > len(oakSATSource) || oakSATSource[begin-len("clauses"):begin] != "clauses" {
				t.Fatal("compaction source range no longer identifies the saved count")
			}
			scan := scanner.New(oakSATSource[begin:end])
			prev := token.ILLEGAL
			for tok := scan.NextToken(); tok.TokenKind != token.EOF; tok = scan.NextToken() {
				if tok.TokenKind == token.TRIVIA || tok.TokenKind == token.COMMENT {
					continue
				}
				if tok.TokenKind == token.IDENT && tok.Literal == count.Name.Value && prev != token.LCHEV {
					t.Fatal("unexpected use of saved clause count before compaction")
				}
				prev = tok.TokenKind
			}

			projected := *fn
			name := *fn.Name
			name.Value = "sat_compact_clauses_pass"
			projected.Name = &name
			projected.Parameters = append(slices.Clone(fn.Parameters), &ast.FunctionParameter{Name: count.Name, Type: count.Type})
			local := *index
			local.Value = reset.Value
			pass := []ast.Statement{decl, used, &local}
			pass = append(pass, stmts[i+3:i+7]...)
			projected.Body = &ast.BlockExpression{Block: &ast.BlockStatement{Statements: pass}}
			copy := *tree
			copy.Statements = append(slices.Clone(tree.Statements), &projected)
			return &copy
		}
	}
	t.Fatal("missing checked clause compaction")
	return nil
}
