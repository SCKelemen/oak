package main

import (
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// The default C optimization level is 2: an explicit --opt still wins, and
// OAKOPT still supplies the level when the flag is absent. The level is
// what reaches the C compiler, so the default build is the optimized one
// while a fast-compile workflow asks for --opt 0 or --opt 1.
func TestDefaultOptLevel(t *testing.T) {
	t.Cleanup(func() { cOptLevel = defaultOptLevel() })
	t.Setenv("OAKOPT", "")
	if level := defaultOptLevel(); level != 2 {
		t.Fatalf("defaultOptLevel() = %d, want 2", level)
	}
	if err := applyOptLevel(""); err != nil || cOptLevel != 2 {
		t.Fatalf("applyOptLevel() = %d, %v, want 2", cOptLevel, err)
	}
	for _, level := range []string{"0", "1", "2", "3"} {
		if err := applyOptLevel(level); err != nil {
			t.Fatalf("applyOptLevel(%q): %v", level, err)
		}
		want := "-O" + level
		found := false
		for _, arg := range ccArgs() {
			found = found || arg == want
		}
		if !found {
			t.Errorf("applyOptLevel(%q) compiled with %v, want %s", level, ccArgs(), want)
		}
	}
	t.Setenv("OAKOPT", "1")
	if level := defaultOptLevel(); level != 1 {
		t.Fatalf("OAKOPT=1 defaultOptLevel() = %d, want 1", level)
	}
}

// `--opt N` sets the C compiler's optimization level for the executable
// (docs/spec/05-ergonomics-and-cost.md, the mechanical backend): the same
// C builds and runs at every level, so the -O0 versus -O2 delta on a hot
// loop measures the backend's contribution alone. An unknown level is
// refused before anything is built.
func TestBuildOptLevel(t *testing.T) {
	t.Cleanup(func() { cOptLevel = defaultOptLevel() })
	for _, level := range []string{"0", "1", "2", "3"} {
		bin := filepath.Join(t.TempDir(), "asm_example")
		if code, out := oak(t, "build", "--opt", level, "-o", bin, "examples/asm"); code != 0 || !strings.Contains(out, "Built") {
			t.Fatalf("--opt %s: exit %d\n%s", level, code, out)
		}
		if code := exitCode(t, exec.Command(bin).Run()); code != 42 {
			t.Fatalf("--opt %s: the program exited %d, want 42", level, code)
		}
	}
	cOptLevel = defaultOptLevel()
	if code, out := oak(t, "build", "--opt", "7", "-o", filepath.Join(t.TempDir(), "x"), "examples/asm"); code != 2 || !strings.Contains(out, "expected an optimization level") {
		t.Fatalf("--opt 7 must be refused with exit 2: %d\n%s", code, out)
	}
	if level, ok := parseOptLevel("2"); !ok || level != 2 {
		t.Fatalf("parseOptLevel(2) = %d %v", level, ok)
	}
	if _, ok := parseOptLevel("fast"); ok {
		t.Fatal("parseOptLevel must refuse -Ofast: fast-math is never passed")
	}
}
