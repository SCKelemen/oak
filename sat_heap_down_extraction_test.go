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
	checkHeapExtraction(t, "sat_heap_down", "SATHeapDownExtracted")
}

func TestOakSATHeapRebuildExtraction(t *testing.T) {
	checkHeapExtraction(t, "sat_bump", "SATHeapRebuildExtracted")
}

func checkHeapExtraction(t *testing.T, root, module string) {
	t.Helper()
	got, err := compiler.New().WithPackageDir(filepath.Join("prove", "solver")).
		EmitLeanRoots("Oak."+module, []string{root}).Get()
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(got, "sorry") {
		t.Fatalf("%s extraction contains a proof hole", root)
	}
	path := filepath.Join("spec", "lean", "Oak", module+".lean")
	if os.Getenv("OAK_LEAN_EXTRACT_UPDATE") == "1" {
		if err := os.WriteFile(path, []byte(got), 0644); err != nil {
			t.Fatal(err)
		}
	}
	want, err := os.ReadFile(path)
	if err != nil || string(want) != got {
		t.Fatalf("%s extraction drift (%v); regenerate with OAK_LEAN_EXTRACT_UPDATE=1", root, err)
	}
}
