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

// A constructor, arithmetic, or a local can lower to a constant even when
// the parser's literal-count range check does not apply. A constant count
// is refused now (OAK-T1503), so these counts are derived at run time;
// folding one cannot erase the trap obligation of a reached shift.
func TestProveFoldedShiftCount(t *testing.T) {
	path := filepath.Join(t.TempDir(), "shifts.oak")
	const source = `left: theorem (x: u32) { (x << (x - x + u32(32))) == (x << (x - x + u32(32))) }
right: theorem (x: u64) { (x >> (x - x + (u64(63) + u64(1)))) == (x >> (x - x + (u64(63) + u64(1)))) }
guarded: theorem (x: u32) { x == x || (x << (x - x + u32(32))) == x }
partial: theorem (x: u32) { x != u32(77) || (x << (x - x + u32(32))) == (x << (x - x + u32(32))) }
main: (): i32 = 0
`
	if err := os.WriteFile(path, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--cross", "go", path)
	if code != 1 || strings.Contains(out, "disagrees") {
		t.Fatalf("wrong exit or disagreeing solvers: %d\n%s", code, out)
	}
	for _, want := range []string{"refuted   left:", "refuted   right:", "decided   guarded:", "refuted   partial: counterexample x=77", "the Go lowering and decider agree"} {
		if !strings.Contains(out, want) {
			t.Errorf("missing %q:\n%s", want, out)
		}
	}
}

// Each false law conflates 2^32 with zero by narrowing a match's result.
// In sum_bad the wider width is itself the result of a promoted operation.
func TestProveCompositeOperandPromotion(t *testing.T) {
	const source = `cond_bad: theorem (gate: Bool, b: i64) {
  b != i64(4294967296) || (gate ? b | b) == i32(0)
}
cond_good: theorem (gate: Bool, b: i64) {
  b != i64(4294967296) || (gate ? b | b) != i32(0)
}
sum_bad: theorem (gate: Bool, a: i32, b: i64) {
  a != i32(0) || b != i64(4294967296) || (gate ? a+b | a+b) == i32(0)
}
sum_good: theorem (gate: Bool, a: i32, b: i64) {
  a != i32(0) || b != i64(4294967296) || (gate ? a+b | a+b) != i32(0)
}
block_bad: theorem (gate: Bool, b: i64) {
  b != i64(4294967296) || (gate ? { local: i64 = b; local } | b) == i32(0)
}
block_good: theorem (gate: Bool, b: i64) {
  b != i64(4294967296) || (gate ? { local: i64 = b; local } | b) != i32(0)
}
main: (): i32 = 0
`
	path := filepath.Join(t.TempDir(), "composites.oak")
	if err := os.WriteFile(path, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	for _, solver := range []string{"oak", "self"} {
		t.Run(solver, func(t *testing.T) {
			code, out := oak(t, "prove", "--solver", solver, "--cross", "go", path)
			if code != 1 || strings.Contains(out, "disagrees") {
				t.Fatalf("wrong exit or disagreement: %d\n%s", code, out)
			}
			for _, form := range []string{"cond", "sum", "block"} {
				if !strings.Contains(out, "refuted   "+form+"_bad: counterexample") || !strings.Contains(out, "decided   "+form+"_good:") {
					t.Errorf("wrong %s verdicts:\n%s", form, out)
				}
			}
		})
	}
}
