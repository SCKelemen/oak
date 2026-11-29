package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

func TestBuildDeadStripsUnusedStdlibCode(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "empty_std.oak")
	if err := os.WriteFile(src, []byte("import(std)\nmain: (): i32 = 42\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	bin := filepath.Join(dir, "empty_std")
	if code, out := oak(t, "build", "-o", bin, src); code != 0 || !strings.Contains(out, "Built") {
		t.Fatalf("oak build failed (%d):\n%s", code, out)
	}
	if code := exitCode(t, exec.Command(bin).Run()); code != 42 {
		t.Fatalf("built binary exited %d, want 42", code)
	}
	info, err := os.Stat(bin)
	if err != nil {
		t.Fatal(err)
	}
	// Before linker dead-stripping, an empty import(std) binary carried 416 KB
	// and 660 text symbols of unused library code and Unicode tables.
	if runtime.GOOS == "darwin" && info.Size() > 64*1024 {
		t.Fatalf("dead-stripped darwin binary is %d bytes (> 64 KiB); unused stdlib code was not stripped", info.Size())
	}
}

func TestStdlibFlatSourceIsDerivedAndCached(t *testing.T) {
	first := stdlib.FlatSource()
	second := stdlib.FlatSource()
	if first == "" || first != second {
		t.Fatalf("FlatSource() returned inconsistent or empty text (len %d vs %d)", len(first), len(second))
	}
	if strings.Contains(first, "\npackage ") {
		t.Fatal("FlatSource() retained a package clause")
	}
}
