package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestProveQuantifierTraps holds the prover written in Oak to the
// interpreter's quantifier semantics (evaluator/quantifier.go,
// docs/spec/10-syntax.md section 3e): the body is evaluated at each
// binder value in order, from the minimum for a signed binder, and stops
// with the body's error at the first value that traps. The Oak
// enumeration read a trap obligation under the binder once, after the
// walk, so it saw only the last value's verdict and decided f_q_trap,
// which divides by x = 0 for every y. It also ran an i8 binder from 0,
// so it reached q_order's deciding x = 0 before the interpreter's
// trapping x = -1. Without the Go cross-check, nothing caught either.
func TestProveQuantifierTraps(t *testing.T) {
	dir := t.TempDir()
	src := "f_q_trap: theorem (y: u8) { forall (x: u8) { y / x <= y } }\n" +
		"q_order: theorem (y: u8) { exists (x: i8) { i8(10) / (x + i8(1)) == i8(10) || x == i8(5) } }\n" +
		"q_fine: theorem (y: u8) { forall (x: u8) { x == u8(0) || y / x <= y } }\n" +
		"main: (): i32 = 0\n"
	path := filepath.Join(dir, "quant.oak")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, args := range [][]string{
		{"prove", path},
		{"prove", "--cross", "none", path},
		{"prove", "--solver", "self", "--cross", "none", path},
	} {
		code, out := oak(t, args...)
		if code != 1 {
			t.Fatalf("%v: exit %d, want 1 (two trapping theorems open):\n%s", args, code, out)
		}
		if strings.Contains(out, "disagrees") {
			t.Fatalf("%v: the Oak enumeration must agree with the interpreter:\n%s", args, out)
		}
		for _, want := range []string{"open      f_q_trap:", "open      q_order:", "decided   q_fine:"} {
			if !strings.Contains(out, want) {
				t.Errorf("%v: output lacks %q:\n%s", args, want, out)
			}
		}
	}
}
