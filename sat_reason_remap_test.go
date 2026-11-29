package main

import (
	"slices"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// The printed deletion trace cannot be extracted as pure Lean. Keep the
// actual checked loop, including every statement of its body and its reset.
// The saved count n is an explicit input at the point the pass begins.
func withReasonRemapPass(t *testing.T, original *ast.Program) *ast.Program {
	t.Helper()
	var fn *ast.FunctionStatement
	for _, stmt := range original.Statements {
		if f, ok := stmt.(*ast.FunctionStatement); ok && f.Name.Value == "sat_delete_marked" {
			fn = f
			break
		}
	}
	if fn == nil {
		t.Fatal("sat_delete_marked absent from checked solver")
	}
	body := fn.Body.(*ast.BlockExpression).Block
	var count, index *ast.VariableDeclaration
	countIndex, firstLoop := -1, len(body.Statements)
	var pass *ast.WhileStatement
	var reset *ast.AssignmentStatement
	for i, stmt := range body.Statements {
		switch node := stmt.(type) {
		case *ast.VariableDeclaration:
			switch node.Name.Value {
			case "n":
				count = node
				countIndex = i
			case "i":
				index = node
			}
		case *ast.WhileStatement:
			firstLoop = min(firstLoop, i)
			if node.Condition.String() != "(i < n)" {
				continue
			}
			if pass != nil || i == 0 {
				t.Fatal("ambiguous sat_delete_marked reason loop")
			}
			pass = node
			reset, _ = body.Statements[i-1].(*ast.AssignmentStatement)
		}
	}
	if pass == nil || count == nil || index == nil || reset == nil || reset.Name.Value != index.Name.Value {
		t.Fatal("sat_delete_marked reason loop, reset or captured locals changed")
	}
	// The routine snapshots the count before its first scan, hence before
	// it compacts any clauses. Its reset belongs immediately before the loop.
	if countIndex >= firstLoop || count.Value.String() != "sat_state(l, mem, ST_TRAIL_LEN)" || reset.Value.String() != "u32(0)" {
		t.Fatalf("reason pass capture/reset changed: count %s at %d, first loop %d, reset %s",
			count.Value, countIndex, firstLoop, reset.Value)
	}
	// No code between the snapshot and this pass may reassign the saved
	// count. Currently it has no intervening uses at all, even in nested arms.
	start, end := count.Name.Token.ByteEnd, pass.Token.ByteStart
	if start < 1 || start >= end || end > len(oakSATSource) || oakSATSource[start-1:start] != "n" {
		t.Fatal("reason pass source locations changed")
	}
	scan := scanner.New(oakSATSource[start:end])
	for tok := scan.NextToken(); tok.TokenKind != token.EOF; tok = scan.NextToken() {
		if tok.TokenKind == token.IDENT && tok.Literal == count.Name.Value {
			t.Fatal("reason pass saved trail length has an intervening use")
		}
	}
	projected := *fn
	name := *fn.Name
	name.Value = "sat_remap_reasons_pass"
	projected.Name = &name
	projected.Parameters = append(slices.Clone(fn.Parameters), &ast.FunctionParameter{Name: count.Name, Type: count.Type})
	local := *index
	local.Value = reset.Value
	projected.Body = &ast.BlockExpression{Block: &ast.BlockStatement{Statements: []ast.Statement{&local, pass}}}
	tree := *original
	tree.Statements = append(slices.Clone(original.Statements), &projected)
	return &tree
}
