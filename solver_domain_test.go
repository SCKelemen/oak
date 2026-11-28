package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

// Choice has 2^64+1 elements. Wide has just
// two elements, whose ranks differ in its first field.
func TestSolverFiniteDomainCoverage(t *testing.T) {
	var fields strings.Builder
	fields.WriteString("flag: Bool")
	for i := 0; i < 65; i++ {
		fmt.Fprintf(&fields, ", p%d: Single", i)
	}
	src := `Pair16: type = struct { a: u16, b: u16 }
World: type = struct { left: Pair16, right: Pair16 }
Choice: type = Safe | Other: World
Single: type = struct { }
Wide: type = struct { ` + fields.String() + ` }
only_safe: theorem (x: Choice) = x ? | .Safe => true | .Other(_) => false
never_set: theorem (v: Wide) = !v.flag
main: (): i32 = 0
`
	path := filepath.Join(t.TempDir(), "domains.oak")
	if err := os.WriteFile(path, []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	for _, solver := range []string{"go", "self"} {
		t.Run(solver, func(t *testing.T) {
			code, out := oak(t, "prove", "--solver", solver, "--cross", "none", path)
			if code != 1 || !strings.Contains(out, "refuted   only_safe:") || !strings.Contains(out, "refuted   never_set:") {
				t.Fatalf("exit %d: %s", code, out)
			}
		})
	}
}

func TestSolverDomainExtraction(t *testing.T) {
	actual, err := compiler.New().WithPackageDir(filepath.Join("prove", "solver")).EmitLeanRoots("Oak.SolverDomain", []string{"domain_product", "domain_sum"}).Get()
	if err != nil {
		t.Fatal(err)
	}
	path := filepath.Join("spec", "lean", "Oak", "SolverDomainExtracted.lean")
	if os.Getenv("OAK_LEAN_EXTRACT_UPDATE") == "1" {
		if err := os.WriteFile(path, []byte(actual), 0644); err != nil {
			t.Fatal(err)
		}
	}
	expected, err := os.ReadFile(path)
	if err != nil || string(expected) != actual {
		t.Fatalf("solver domain extraction drift (%v); regenerate with OAK_LEAN_EXTRACT_UPDATE=1", err)
	}
}
