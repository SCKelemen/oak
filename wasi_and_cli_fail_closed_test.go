package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// cli-dx 4: `oak build ./...` checks library packages without failing in the
// linker for lacking `main`, while still failing on errors in library packages
// and still rejecting direct executable builds of a library package.
func TestBuildPatternChecksLibraryPackagesAndBuildsExecutables(t *testing.T) {
	dir := t.TempDir()
	if err := os.MkdirAll(filepath.Join(dir, "math"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Join(dir, "cmd", "hello"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "oak.mod"), []byte("module example.org/m\noak 0.1.0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "math", "math.oak"), []byte("package math\n\npub add1: (x: i32): i32 = x + 1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "cmd", "hello", "main.oak"), []byte("package main\n\nimport(\"example.org/m/math\")\n\nmain: (): i32 = math.add1(41) - 42\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	t.Chdir(dir)
	code, out := oak(t, "build", "./...")
	if code != 0 {
		t.Fatalf("oak build ./... failed (code=%d):\n%s", code, out)
	}
	if !strings.Contains(out, "(library)") {
		t.Fatalf("expected library check output, got:\n%s", out)
	}
	if _, err := os.Stat(filepath.Join(dir, "hello")); err != nil {
		t.Fatalf("expected built hello executable, got %v", err)
	}

	// Direct build of a library package (not a pattern) must still reject missing main.
	if code, out := oak(t, "build", "./math"); code == 0 {
		t.Fatalf("direct oak build ./math unexpectedly succeeded:\n%s", out)
	}

	// A type error in a library package must still fail `oak build ./...`.
	if err := os.WriteFile(filepath.Join(dir, "math", "math.oak"), []byte("package math\n\npub add1: (x: i32): i32 = true\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if code, out := oak(t, "build", "./..."); code == 0 {
		t.Fatalf("oak build ./... must fail when a library package has a type error:\n%s", out)
	}
}

// Re-verify finding: `oak fmt` must fail closed on a file that does not parse
// even when its whitespace is already canonical.
func TestFmtRejectsInvalidSyntaxEvenWhenWhitespaceCanonical(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "broken.oak")
	// Already canonical whitespace (LF, no trailing spaces, single trailing LF).
	if err := os.WriteFile(path, []byte("main: (): i32 = {\n  x := 1 +\n}\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, args := range [][]string{
		{"fmt", path},
		{"fmt", "-l", path},
		{"fmt", "-w", path},
	} {
		code, out := oak(t, args...)
		if code == 0 {
			t.Fatalf("oak %v returned 0 on unparseable canonical-whitespace file:\n%s", args, out)
		}
		if !strings.Contains(out, "does not parse") {
			t.Fatalf("oak %v output = %q, want parse error", args, out)
		}
	}
}
