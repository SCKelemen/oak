package main

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen/lean"
	"github.com/SCKelemen/oak/compiler"
)

// Extract each checked law's Boolean body. Its sufficient-fuel statement is
// proved in the bounded model, so omit the exporter's all-fuel proof wrapper.
func TestBoundedLawsExtraction(t *testing.T) {
	path, source := latticeProductSource(t)
	model, err := compiler.New().WithSource(path, source).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	roots := map[string]bool{}
	for _, statement := range model.Tree.Root.Statements {
		fn, ok := statement.(*ast.FunctionStatement)
		if ok && fn.Theorem {
			roots[fn.Name.Value] = true
			fn.Theorem = false
		}
	}
	if len(roots) != 33 {
		t.Fatalf("expected 33 checked lattice laws, found %d", len(roots))
	}
	projection, err := lean.Emit(model.Tree.Root, model.TypeChecker, "Oak.BoundedLawsExtracted", roots)
	if err != nil {
		t.Fatal(err)
	}
	snapshot := filepath.Join("spec", "lean", "Oak", "BoundedLawsExtracted.lean")
	if os.Getenv("OAK_LEAN_EXTRACT_UPDATE") == "1" {
		if err := os.WriteFile(snapshot, []byte(projection), 0644); err != nil {
			t.Fatal(err)
		}
	}
	want, err := os.ReadFile(snapshot)
	if err != nil || string(want) != projection {
		t.Fatalf("bounded lattice law extraction drift (%v); regenerate with OAK_LEAN_EXTRACT_UPDATE=1", err)
	}
}
