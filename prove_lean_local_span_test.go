package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestLeanShellRefusesLocalSpans checks the Lean projection written in Oak
// (prove/solver/lean.oak) on a write through a local span: the span aliases
// its owner, and the shell does not write the owner back from the arm that
// writes through it. It projected `let s := local_; let s :=
// s.setIfInBounds 0 x` and returned `local_` unchanged, a model in which
// `poke(x) == u8(0)` holds while Oak returns x. The shell now declines
// to project the theorem (reason 992) rather than state a wrong model.
func TestLeanShellRefusesLocalSpans(t *testing.T) {
	dir := t.TempDir()
	src := "poke: (x: u8): u8 {\n  local: [4]u8\n  true ? {\n    s: [*]u8 = span(&local)\n    s[0] = x\n  }\n  local[0]\n}\n" +
		"poke_holds: theorem (x: u8) { poke(x) == x }\nmain: (): i32 = 0\n"
	path := filepath.Join(dir, "poke.oak")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	leanOut := filepath.Join(dir, "poke.lean")
	_, out := oak(t, "prove", "--solver", "self", "--cross", "none", "--lean", leanOut, path)
	if !strings.Contains(out, "not projected (first reason 992)") {
		t.Fatalf("the shell must decline the local span:\n%s", out)
	}
	lean, err := os.ReadFile(leanOut)
	if err == nil && strings.Contains(string(lean), "setIfInBounds") {
		t.Fatalf("no projection of the write through the alias may be stated:\n%s", lean)
	}
}
