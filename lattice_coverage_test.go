package main

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

// The Lean refinement imports just the functions reached by the two lattice laws.
func TestBoundedLatticeExtraction(t *testing.T) {
	path := filepath.Join("spec", "oak", "lattice.oak")
	source, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	projection, err := compiler.New().WithSource(path, string(source)).
		EmitLeanRoots("Oak.BoundedLatticeExtracted", []string{"dnf_decide", "dnf_countermodel", "clause_covered"}).Get()
	if err != nil {
		t.Fatal(err)
	}
	path = filepath.Join("spec", "lean", "Oak", "BoundedLatticeExtracted.lean")
	if os.Getenv("OAK_LEAN_EXTRACT_UPDATE") == "1" {
		if err := os.WriteFile(path, []byte(projection), 0644); err != nil {
			t.Fatal(err)
		}
	}
	want, err := os.ReadFile(path)
	if err != nil || string(want) != projection {
		t.Fatalf("bounded lattice extraction drift (%v); regenerate with OAK_LEAN_EXTRACT_UPDATE=1", err)
	}
}
