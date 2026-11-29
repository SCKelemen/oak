package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestProveMixedWidthClaims holds oak prove to the implicit widening of
// docs/spec/20-types.md section 11.1 on both deciders: the Go lowering
// and its Oak twin (prove/solver/lower.oak), which --cross go compares.
// Both lowered a narrow operand into a wider operation by zero extension
// and a narrow operation at its context's width, so nonneg (false at
// b = -2) and never_zero (false at x = 4294967295) were decided. The
// complement row runs on the interpreter (256 cases), which did not wrap
// `^x` to its u8 operand.
func TestProveMixedWidthClaims(t *testing.T) {
	dir := t.TempDir()
	src := "add: (a: i64, b: i32): i64 = a + b\n" +
		"nonneg: theorem (b: i32) { add(i64(0), b) >= i64(0) }\n" +
		"wid32: (x: u32): u64 = x + 1\n" +
		"never_zero: theorem (x: u32) { wid32(x) != u64(0) }\n" +
		"less: (a: i32, b: i64): Bool = a < b\n" +
		"less_promotes: theorem (a: i32, b: i64) { less(a, b) == (i64(a) < b) }\n" +
		"cpl: (x: u8): u64 = ^x\n" +
		"cpl_narrow: theorem (x: u8) { cpl(x) <= u64(255) }\n" +
		"main: (): i32 = 0\n"
	path := filepath.Join(dir, "mixed.oak")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--cross", "go", path)
	if code != 1 {
		t.Fatalf("exit %d, want 1 (two refuted theorems):\n%s", code, out)
	}
	if strings.Contains(out, "disagrees") {
		t.Fatalf("the Go and Oak lowerings must agree:\n%s", out)
	}
	for _, want := range []string{
		"refuted   nonneg:",
		"refuted   never_zero:",
		"decided   less_promotes:",
		"decided   cpl_narrow: all 256 cases",
	} {
		if !strings.Contains(out, want) {
			t.Errorf("output lacks %q:\n%s", want, out)
		}
	}
}
