package compiler

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
)

// diagnostics F2: inlining a unit helper whose body is a single non-expression
// statement (e.g. an assignment) into a one-line expression-body caller must
// not panic in the source inliner and must preserve behavior.
func TestInlineUnitHelperIntoExpressionBodyCaller(t *testing.T) {
	source := `total: i32 = 0

bump: (n: i32): () = {
  total = total + n
}

caller: (n: i32): () = bump(n)

main: (): i32 = {
  caller(3)
  total - 3
}
`
	cSource, err := New().WithSource("unit_inline.oak", source).EmitC().Get()
	if err != nil {
		t.Fatalf("EmitC failed: %v", err)
	}
	dir := t.TempDir()
	cPath := filepath.Join(dir, "unit_inline.c")
	binPath := filepath.Join(dir, "unit_inline")
	if err := os.WriteFile(cPath, []byte(cSource), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command("cc", "-std=c99", "-ffp-contract=off", "-Wno-parentheses-equality", "-O1", "-o", binPath, cPath, "-lm").CombinedOutput(); err != nil {
		t.Fatalf("cc failed: %v\n%s", err, out)
	}
	if out, err := exec.Command(binPath).CombinedOutput(); err != nil {
		t.Fatalf("binary exited non-zero: %v\n%s", err, out)
	}
}

// type-system F3: compiler.New() defaults must match target.Host().DataModel()
// (32-bit int on every supported target), so oak vet and oak prove agree with
// oak build on int bounds and 32-bit wrapping arithmetic.
func TestDefaultCompilationMatchesHostDataModel(t *testing.T) {
	comp := New()
	wantInt, wantPtr := target.Host().DataModel()
	if comp.options.IntSize != wantInt || comp.options.PtrSize != wantPtr {
		t.Fatalf("New() platform sizes = (%d, %d), want (%d, %d)", comp.options.IntSize, comp.options.PtrSize, wantInt, wantPtr)
	}
	// A 32-bit overflow literal for `int` must be rejected by default Check()
	// (oak vet / oak prove), matching oak build's WithTarget().
	_, err := New().WithSource("overflow.oak", "main: (): i32 = { x: int = 2147483648; 0 }\n").Check().Get()
	if err == nil || !strings.Contains(err.Error(), "2147483648") {
		t.Fatalf("expected 32-bit int overflow diagnostic from default Check(), got: %v", err)
	}
}
