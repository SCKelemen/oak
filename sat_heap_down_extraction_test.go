package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

// Keep the concrete loop used by the downward sift refinement byte-for-byte
// synchronized with the typechecked production solver.
func TestOakSATHeapDownExtraction(t *testing.T) {
	got, err := compiler.New().WithPackageDir(filepath.Join("prove", "solver")).
		EmitLeanRoots("Oak.SATHeapDownExtracted", []string{"sat_heap_down"}).Get()
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(got, "sorry") {
		t.Fatal("heap-down extraction contains a proof hole")
	}
	path := filepath.Join("spec", "lean", "Oak", "SATHeapDownExtracted.lean")
	if os.Getenv("OAK_LEAN_EXTRACT_UPDATE") == "1" {
		if err := os.WriteFile(path, []byte(got), 0644); err != nil {
			t.Fatal(err)
		}
	}
	want, err := os.ReadFile(path)
	if err != nil || string(want) != got {
		t.Fatalf("heap-down extraction drift (%v); regenerate with OAK_LEAN_EXTRACT_UPDATE=1", err)
	}
}
