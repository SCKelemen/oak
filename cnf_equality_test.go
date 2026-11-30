package main

import (
	"context"
	"crypto/sha256"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen/lean"
	"github.com/SCKelemen/oak/compiler"
)

// Restore only the full-width cursor and independently pin the checked AST of
// the complete historical body in specification commit 4d80886c.
func fullEquality(t *testing.T, fn *ast.FunctionStatement) *ast.FunctionStatement {
	t.Helper()
	body, ok := fn.Body.(*ast.BlockExpression)
	if !ok || len(body.Block.Statements) != 5 {
		t.Fatal("equality body shape changed")
	}
	cursor, ok := body.Block.Statements[1].(*ast.VariableDeclaration)
	if !ok || cursor.Name.Value != "i" {
		t.Fatal("equality cursor changed")
	}
	prev := *cursor
	prev.Value = &ast.Identifier{Value: "w"}
	block := *body.Block
	block.Statements = slices.Clone(block.Statements)
	block.Statements[1] = &prev
	expr := *body
	expr.Block = &block
	const previous = "bb352d03a1e898aec7035c7d9b236e8dcedee34217d1a794fade2e69caa12f4c"
	if got := fmt.Sprintf("%x", sha256.Sum256([]byte(expr.String()))); got != previous {
		t.Fatalf("historical equality body changed: %s", got)
	}
	copy := *fn
	copy.Name = &ast.Identifier{Value: "full_bit_equality"}
	copy.Body = &expr
	return &copy
}

// The alternate BDD dispatcher reaches the host cancellation poll. Project
// only apply's checked true arm under its actual clause-mode guard. The
// equality function and its cursor initialization are extracted unmodified.
func TestOakCNFEqualityExtraction(t *testing.T) {
	model, err := compiler.New().WithPackageDir(filepath.Join("prove", "solver")).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	tree := *model.Tree.Root
	tree.Statements = slices.Clone(tree.Statements)
	foundApply, foundEquality := false, false
	for i, st := range tree.Statements {
		fn, ok := st.(*ast.FunctionStatement)
		if ok && fn.Name.Value == "bit_equality" {
			tree.Statements = append(tree.Statements, fullEquality(t, fn))
			foundEquality = true
		}
		if !ok || fn.Name.Value != "apply" {
			continue
		}
		branch, ok := fn.Body.(*ast.MatchExpression)
		if !ok || len(branch.Arms) != 2 || branch.Scrutinee.String() != "((mem[((l.state_at) + STATE_MODE)]) == u32(1))" {
			t.Fatal("apply clause-mode dispatch changed")
		}
		pat, ok := branch.Arms[0].Pattern.(*ast.LiteralPattern)
		if !ok {
			t.Fatal("missing boolean arm")
		}
		lit, ok := pat.Value.(*ast.Boolean)
		if !ok || !lit.Value || branch.Arms[0].Body.String() != "{ cnf_apply(l, mem, op, x0, y0) }" {
			t.Fatal("apply clause-mode arm changed")
		}
		copy := *fn
		copy.Body = branch.Arms[0].Body
		tree.Statements[i] = &copy
		foundApply = true
	}
	if !foundApply || !foundEquality {
		t.Fatal("missing production apply or bit_equality")
	}
	generated, err := lean.Emit(&tree, model.TypeChecker, "Oak.CNFEmission", map[string]bool{"bit_equality": true, "full_bit_equality": true})
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(generated, "sorry") {
		t.Fatal("unsupported expression in clause equality extraction")
	}
	dir := filepath.Join("spec", "lean", "Oak")
	shared, err := os.ReadFile(filepath.Join(dir, "CNFEmissionExtracted.lean"))
	if err != nil {
		t.Fatal(err)
	}
	canonical := string(shared)
	var extra []string
	for _, def := range strings.Split(generated, "\n\n") {
		if strings.HasPrefix(def, "def ") {
			x := strings.Fields(def)[1]
			if strings.HasPrefix(x, "full_bit_equality") || strings.HasPrefix(x, "bit_equality") || strings.HasPrefix(x, "cnf_equality_width") ||
				x == "bdd_not" || x == "apply" || x == "oak_apply" || x == "STATE_MODE" || x == "OP_XOR" {
				extra = append(extra, def)
			} else if !strings.Contains(canonical, def) {
				t.Fatalf("equality extraction differs from shared dependency %s", x)
			}
		}
	}
	const prelude = "import Oak.CNFEmissionExtracted\n\n/-! Extracted from the checked equality loop and its clause-mode apply arm. -/\nnamespace Oak.CNFEqualityExtracted\nopen Oak.CNFEmission\nset_option linter.unusedVariables false\n\n"
	output := prelude + strings.Join(extra, "\n\n") + "\n\nend Oak.CNFEqualityExtracted\n"
	path := filepath.Join(dir, "CNFEqualityExtracted.lean")
	if os.Getenv("OAK_LEAN_EXTRACT_UPDATE") == "1" {
		if err := os.WriteFile(path, []byte(output), 0644); err != nil {
			t.Fatal(err)
		}
	}
	want, err := os.ReadFile(path)
	if err != nil || string(want) != output {
		t.Fatalf("CNF equality extraction drift (%v); regenerate with OAK_LEAN_EXTRACT_UPDATE=1", err)
	}
}

func TestOakCNFEqualityLean(t *testing.T) {
	lake, err := exec.LookPath("lake")
	if err != nil {
		if os.Getenv("OAK_REQUIRE_LRAT_BINDING_LEAN") != "" {
			t.Fatal("lake required for CNF equality proof")
		}
		t.Skip("lake unavailable")
	}
	ctx, cancel := context.WithTimeout(t.Context(), 3*time.Minute)
	defer cancel()
	names := []string{"cursor", "lane_address", "same_lane", "skip", "execution", "exhausted", "other_mode"}
	for _, args := range [][]string{{"build", "Oak.CNFEquality"}, {"env", "lean", "CheckCNFEquality.lean"}} {
		cmd := exec.CommandContext(ctx, lake, args...)
		cmd.Dir = filepath.Join("spec", "lean")
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("equality proof: %v\n%s", err, out)
		}
		if args[0] == "env" {
			if err := cnfAxiomAudit(string(out), "Oak.CNFEquality", names); err != nil {
				t.Fatalf("%v\n%s", err, out)
			}
		}
	}
}
