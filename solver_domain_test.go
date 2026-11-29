package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

// Choice has 2^64+1 elements. Wide has just
// two elements, whose ranks differ in its first field. Single is a type
// with one value that is a value type: a sum with one variant. A struct
// with no fields has one value too and cannot be a field
// (docs/spec/20-types.md section 3.2).
func TestSolverFiniteDomainCoverage(t *testing.T) {
	var fields strings.Builder
	fields.WriteString("flag: Bool")
	for i := 0; i < 65; i++ {
		fmt.Fprintf(&fields, ", p%d: Single", i)
	}
	src := `Pair16: type = struct { a: u16, b: u16 }
World: type = struct { left: Pair16, right: Pair16 }
Choice: type = Safe | Other: World
Single: type = | Only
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

func TestFiniteDomainsAgreeWithCompiledValues(t *testing.T) {
	const src = `Mode: type = Off: () | On
empty: (): () { }
declares: (): () { y: u32 = 4 }
assigns: (): () { y: u32 = 0; y = 3 }
loops: (): () { i: u32 = 0; while i < 2 { i = i + 1 } }
unit: (): () { assert(true) }
one: theorem () = Mode.Off(unit()) == Mode.Off(empty()) && Mode.Off(unit()) == Mode.Off(declares()) && Mode.Off(unit()) == Mode.Off(assigns()) && Mode.Off(unit()) == Mode.Off(loops())
covers: theorem (x: Mode) = x == Mode.Off(empty()) || x == Mode.On
explicit: theorem (x: Mode) = x ? | .Off(u) => x == Mode.Off(u) | .On => true
false_claim: theorem (x: Mode) = x != Mode.Off(unit())
Box: type = struct { m: Mode }
nested: theorem (b: Box) = b.m != Mode.Off(unit())
Pair: type = struct { left: u8, right: u8 }
empty_view: theorem (p: Pair) {
  xs: [1]Pair = [1]Pair{ p }
  flat: []u8 = view_as[u8](view(&xs))
  len(flat) == u32(0)
}
ordered: theorem (p: Pair) {
  xs: [1]Pair = [1]Pair{ p }
  flat: []u8 = view_as[u8](view(&xs))
  len(flat) == u32(2) && flat[0] == p.left && flat[1] == p.right
}
main: (): i32 {
  off: Mode = .Off(unit())
  p: Pair = Pair { right: 97, left: 5 }
  one() && covers(off) && explicit(off) && !false_claim(off) && !nested(Box { m: off }) && ordered(p) && !empty_view(p) ? 0 | 1
}
`
	dir := t.TempDir()
	path := filepath.Join(dir, "values.oak")
	if err := os.WriteFile(path, []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--solver", "go", path)
	if code != 1 {
		t.Fatalf("go proof exit %d: %s", code, out)
	}
	for _, row := range []string{
		"decided   one: all 1 cases", "decided   covers: all 2 cases",
		"decided   explicit: all 2 cases", "refuted   false_claim:", "refuted   nested:",
		"decided   ordered: all 65536 cases", "refuted   empty_view:",
	} {
		if !strings.Contains(out, row) {
			t.Errorf("missing %q in %s", row, out)
		}
	}
	binary := filepath.Join(dir, "values")
	if code, out := oak(t, "build", "-o", binary, path); code != 0 {
		t.Fatalf("build: %s", out)
	}
	if out, err := exec.Command(binary).CombinedOutput(); err != nil {
		t.Fatalf("compiled values: %v: %s", err, out)
	}
}
