package compiler

import (
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

func TestLeanConditionalRefinementConstruction(t *testing.T) {
	const src = `Positive: type = u8 where value > u8(0)
guard_ref: (take: Bool, x: u8): Bool = !take || u8(Positive(x)) == x
alt_ref: (take: Bool, x: u8): u8 = take ? u8(Positive(x)) | u8(37)
main: (): i32 = guard_ref(false, 0) && alt_ref(false, 0) == 37 ? 42 | 1
`
	if code, abnormal := buildAndRun(t, "guarded_refinement", src); abnormal || code != 42 {
		t.Fatalf("compiled result = %d, abnormal %v", code, abnormal)
	}
	if got := interpretChecked(t, src); got != 42 {
		t.Fatalf("interpreted result = %d, want 42", got)
	}
	projection, err := New().WithSource("guards.oak", src).EmitLeanRoots("Oak.Guarded", []string{"guard_ref", "alt_ref"}).Get()
	if err != nil {
		t.Fatal(err)
	}
	lake := findLake()
	if lake == "" {
		t.Skip("lake unavailable")
	}
	driver := projection + `
open Oak.Guarded
example (n : UInt8) (fuel : Nat) : guard_ref false n fuel = some true := by rfl
example (n : UInt8) (fuel : Nat) : alt_ref false n fuel = some 37 := by rfl
example (fuel : Nat) : guard_ref true 0 fuel = none := by rfl
example (fuel : Nat) : alt_ref true 0 fuel = none := by rfl
example (fuel : Nat) : guard_ref true 11 fuel = some true := by rfl
example (fuel : Nat) : alt_ref true 11 fuel = some 11 := by rfl
`
	path := filepath.Join(t.TempDir(), "Guarded.lean")
	if err := os.WriteFile(path, []byte(driver), 0600); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command(lake, "env", "lean", path)
	cmd.Dir = filepath.Join("..", "spec", "lean")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("Lean: %v\n%s", err, out)
	}
}
