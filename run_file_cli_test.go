package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestRunSingleFile checks that `oak run` takes one .oak file, as `oak
// build` and `oak vet` do and as `go run` takes a .go file: the file is
// the program, and the arguments after it are the program's.
func TestRunSingleFile(t *testing.T) {
	dir := t.TempDir()
	file := filepath.Join(dir, "echo.oak")
	if err := os.WriteFile(file, []byte(echoApp), 0o644); err != nil {
		t.Fatal(err)
	}
	if code, log := oak(t, "run", file, "--", "alpha", "--beta"); code != 3 || !strings.Contains(log, "alpha\n--beta\n") {
		t.Fatalf("oak run file.oak: exit %d, want 3 (the program's argument count)\n%s", code, log)
	}
	// Relative to the working directory, as a user types it.
	t.Chdir(dir)
	if code, log := oak(t, "run", "echo.oak", "one"); code != 2 || !strings.Contains(log, "one\n") {
		t.Fatalf("oak run echo.oak one: exit %d, want 2\n%s", code, log)
	}
	if code, log := oak(t, "run", "missing.oak"); code != 2 || !strings.Contains(log, "the package comes first") {
		t.Fatalf("oak run missing.oak: exit %d, want a usage error\n%s", code, log)
	}
}

// TestReadmeHelloWorld runs the README's printing example exactly as the
// README shows it: saved as hello.oak and run with `oak run hello.oak`.
func TestReadmeHelloWorld(t *testing.T) {
	readme, err := os.ReadFile("README.md")
	if err != nil {
		t.Fatal(err)
	}
	const intro = "Save this as `hello.oak`"
	_, after, found := strings.Cut(string(readme), intro)
	if !found {
		t.Fatalf("README.md no longer introduces the hello.oak example with %q", intro)
	}
	_, block, found := strings.Cut(after, "```oak\n")
	program, _, closed := strings.Cut(block, "```")
	if !found || !closed {
		t.Fatal("README.md: the hello.oak example is not an oak code block")
	}
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "hello.oak"), []byte(program), 0o644); err != nil {
		t.Fatal(err)
	}
	t.Chdir(dir)
	if code, log := oak(t, "run", "hello.oak"); code != 0 || !strings.Contains(log, "hello, world\n") {
		t.Fatalf("oak run hello.oak: exit %d\n%s", code, log)
	}
}
