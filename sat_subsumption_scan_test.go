package main

import (
	"crypto/sha256"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen/lean"
	"github.com/SCKelemen/oak/compiler"
)

// Find the innermost candidate block on the checked SAT solver tree.
func candidateBlock(t *testing.T, fn *ast.FunctionStatement) *ast.BlockStatement {
	t.Helper()
	var blocks []*ast.BlockStatement
	var visit func(ast.Node)
	visit = func(node ast.Node) {
		switch n := node.(type) {
		case *ast.BlockExpression:
			visit(n.Block)
		case *ast.BlockStatement:
			for _, st := range n.Statements {
				if d, ok := st.(*ast.VariableDeclaration); ok && d.Name.Value == "dstart" {
					blocks = append(blocks, n)
				}
				visit(st)
			}
		case *ast.ExpressionStatement:
			visit(n.Expression)
		case *ast.MatchExpression:
			for _, a := range n.Arms {
				visit(a.Body)
			}
		case *ast.WhileStatement:
			visit(n.Body)
		case *ast.IfStatement:
			visit(n.Consequence)
			visit(n.Alternative)
		}
	}
	visit(fn.Body)
	if len(blocks) != 1 {
		t.Fatalf("found %d subsumption candidate blocks", len(blocks))
	}
	return blocks[0]
}

// fullCandidate removes only the checked jump on a mismatch. Its remaining
// statements, including flip accounting and the increment, are shared with
// the original complete scan in specification commit 2015065a.
func fullCandidate(t *testing.T, loop *ast.WhileStatement) *ast.WhileStatement {
	t.Helper()
	stmts := loop.Body.Statements
	if len(stmts) != 4 {
		t.Fatal("candidate loop shape changed")
	}
	match := stmts[2].(*ast.ExpressionStatement).Expression.(*ast.MatchExpression)
	miss := match.Arms[1].Body.(*ast.BlockExpression)
	if len(miss.Block.Statements) != 2 || miss.Block.Statements[0].String() != "sat_subsumption_shortfall(hits, dlen, m, len) ? ? -> { m = (dlen - u32(1)) } | ? -> {  }" {
		t.Fatal("expected only the guarded short exit before flip accounting")
	}
	clone := *loop
	block := *loop.Body
	block.Statements = slices.Clone(stmts)
	clone.Body = &block
	stmt := *stmts[2].(*ast.ExpressionStatement)
	block.Statements[2] = &stmt
	choice := *match
	choice.Arms = slices.Clone(match.Arms)
	stmt.Expression = &choice
	arm := *choice.Arms[1]
	choice.Arms[1] = &arm
	expr := *miss
	nested := *miss.Block
	nested.Statements = slices.Clone(nested.Statements[1:])
	expr.Block = &nested
	arm.Body = &expr
	return &clone
}

func TestOakSATSubsumptionScanExtraction(t *testing.T) {
	model, err := compiler.New().WithPackageDir(filepath.Join("prove", "solver")).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	tree := model.Tree.Root
	staged := *tree
	staged.Statements = slices.Clone(tree.Statements)
	var subsume *ast.FunctionStatement
	for i, st := range staged.Statements {
		f, ok := st.(*ast.FunctionStatement)
		if !ok {
			continue
		}
		switch f.Name.Value {
		case "sat_subsume":
			subsume = f
		case "sat_strengthen":
			// The real callback prints through the host. Keep its checked call and
			// signature when generating the dispatcher, then parameterize its body.
			copy := *f
			copy.Body = &ast.BlockExpression{Block: &ast.BlockStatement{}}
			staged.Statements[i] = &copy
		}
	}
	if subsume == nil {
		t.Fatal("sat_subsume missing")
	}
	body := candidateBlock(t, subsume).Statements
	if len(body) != 9 {
		t.Fatal("candidate dispatch boundary changed")
	}
	// These are the entry assumptions of the equivalence theorem. Keep them
	// separate from snapshot regeneration, including the unmodified store
	// base, candidate width, cursor and all three decision locals.
	for i, want := range []string{
		"dstart: u32 = (mem[((l.starts_at) + d)])",
		"dlen: u32 = (mem[((l.lengths_at) + d)])",
		"hits: u32 = 0", "flips: u32 = 0", "flipped: u32 = 0", "m: u32 = 0",
	} {
		if got := body[i].String(); got != want {
			t.Fatalf("subsumption initialization at %d: got %q, want %q", i, got, want)
		}
	}
	params := func(names ...string) []*ast.FunctionParameter {
		out := slices.Clone(subsume.Parameters)
		for _, n := range names {
			ty := "u32"
			if n == "any_marked" {
				ty = "Bool"
			}
			out = append(out, &ast.FunctionParameter{Name: &ast.Identifier{Value: n}, Type: &ast.Identifier{Value: ty}})
		}
		return out
	}
	tail := func(n string) ast.Statement { return &ast.ExpressionStatement{Expression: &ast.Identifier{Value: n}} }
	root := map[string]bool{}
	add := func(name string, args []*ast.FunctionParameter, ret string, statements []ast.Statement) {
		fn := *subsume
		fn.Name = &ast.Identifier{Value: name}
		fn.Parameters = args
		if ret != "" {
			fn.ReturnType = &ast.Identifier{Value: ret}
		}
		fn.Body = &ast.BlockExpression{Block: &ast.BlockStatement{Statements: statements}}
		staged.Statements = append(staged.Statements, &fn)
		root[name] = true
	}
	fast := slices.Clone(body[2:7])
	full := slices.Clone(fast)
	full[4] = fullCandidate(t, fast[4].(*ast.WhileStatement))
	add("sat_scan_candidate", params("dstart", "dlen", "len"), "", fast)
	add("sat_full_candidate", params("dstart", "dlen", "len"), "", full)
	// Expose the original charge and dispatcher independently. Their return
	// values are the live work counter and loop-carried any_marked flag.
	add("sat_candidate_charge", params("work", "dlen"), "u32", []ast.Statement{body[7], tail("work")})
	add("sat_candidate_action", params("d", "c", "len", "dlen", "hits", "flips", "flipped", "any_marked"), "Bool", []ast.Statement{body[8], tail("any_marked")})
	generated, err := lean.Emit(&staged, model.TypeChecker, "Oak.SATPropagation", root)
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(generated, "sorry") {
		t.Fatal("unsupported candidate definition")
	}
	var selected []string
	for _, chunk := range strings.Split(generated, "\n\n") {
		if strings.HasPrefix(chunk, "def sat_scan_candidate") || strings.HasPrefix(chunk, "def sat_full_candidate") ||
			strings.HasPrefix(chunk, "def ST_SUBSUMED ") || strings.HasPrefix(chunk, "def sat_candidate_charge") || strings.HasPrefix(chunk, "def sat_candidate_action") {
			selected = append(selected, chunk)
		}
	}
	// Extracting specification commit 2015065a directly gives this digest of
	// the old full loop, work charge, action dispatcher and ST_SUBSUMED.
	// Regeneration of the new snapshot cannot replace the historical oracle.
	reference := sha256.New()
	for _, definition := range selected {
		if !strings.HasPrefix(definition, "def sat_scan_candidate") {
			reference.Write([]byte(definition))
			reference.Write([]byte{0})
		}
	}
	const previous = "0b69f86645a3e862ee8b8a20958b390b6068155a116a8c13de4138d3e7b04cff"
	if got := fmt.Sprintf("%x", reference.Sum(nil)); got != previous {
		t.Fatalf("full candidate or observable dispatch differs from the checked reference: %s", got)
	}
	const header = `import Oak.SATSubsumption

/-! Generated from the checked subsumption candidate and its complete-scan reference.
The host-writing strengthening continuation is an explicit parameter. -/
namespace Oak.SATPropagation
set_option linter.unusedVariables false

section
variable (sat_strengthen : SatLayout → Array UInt32 → UInt32 → UInt32 → UInt32 → Nat → Option (Unit × Array UInt32))

`
	snap := header + strings.Join(selected, "\n\n") + "\n\nend\nend Oak.SATPropagation\n"
	path := filepath.Join("spec", "lean", "Oak", "SATSubsumptionScanExtracted.lean")
	if os.Getenv("OAK_LEAN_EXTRACT_UPDATE") == "1" {
		if err := os.WriteFile(path, []byte(snap), 0644); err != nil {
			t.Fatal(err)
		}
	}
	want, err := os.ReadFile(path)
	if err != nil || string(want) != snap {
		t.Fatal("checked subsumption candidate extraction drift; regenerate with OAK_LEAN_EXTRACT_UPDATE=1")
	}
}
