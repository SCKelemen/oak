package main

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

func TestSolverWitnessExtraction(t *testing.T) {
	actual, err := compiler.New().WithPackageDir(filepath.Join("prove", "solver")).EmitLeanRoots("Oak.WitnessEvidence", []string{"witness_result"}).Get()
	if err != nil {
		t.Fatal(err)
	}
	path := filepath.Join("spec", "lean", "Oak", "WitnessEvidenceExtracted.lean")
	if os.Getenv("OAK_LEAN_EXTRACT_UPDATE") == "1" {
		if err := os.WriteFile(path, []byte(actual), 0644); err != nil {
			t.Fatal(err)
		}
	}
	expected, err := os.ReadFile(path)
	if err != nil || string(expected) != actual {
		t.Fatalf("solver witness extraction drift (%v); regenerate with OAK_LEAN_EXTRACT_UPDATE=1", err)
	}
}
