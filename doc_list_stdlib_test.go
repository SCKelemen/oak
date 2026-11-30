package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// cli-dx 8 & 15: `oak doc` and `oak list` must document and enumerate standard
// library packages without an oak.mod, work from package subdirectories inside
// a module, and reject file arguments cleanly.
func TestDocAndListSupportStdlibAndSubdirectories(t *testing.T) {
	empty := t.TempDir()
	t.Chdir(empty)

	// `oak doc bytes` outside any module works and includes doc comments.
	code, out := oak(t, "doc", "bytes")
	if code != 0 {
		t.Fatalf("oak doc bytes failed (code=%d):\n%s", code, out)
	}
	if !strings.Contains(out, "package bytes") || !strings.Contains(out, "pub equal:") {
		t.Fatalf("oak doc bytes missing expected declarations:\n%s", out)
	}
	if strings.Contains(out, "__") {
		t.Fatalf("oak doc bytes leaked mangled name:\n%s", out)
	}

	// Filtering one symbol from stdlib works both positionally and with --package.
	code, out = oak(t, "doc", "bytes", "equal")
	if code != 0 || !strings.Contains(out, "pub equal:") {
		t.Fatalf("oak doc bytes equal failed (code=%d):\n%s", code, out)
	}
	code, out = oak(t, "doc", "--package", "host")
	if code != 0 || !strings.Contains(out, "package host") {
		t.Fatalf("oak doc --package host failed (code=%d):\n%s", code, out)
	}
	code, out = oak(t, "doc", "std")
	if code != 0 || !strings.Contains(out, "package std") {
		t.Fatalf("oak doc std failed (code=%d):\n%s", code, out)
	}

	// `oak list std` and `oak list --json std` enumerate embedded stdlib packages.
	code, out = oak(t, "list", "std")
	if code != 0 || !strings.Contains(out, "bytes") || !strings.Contains(out, "strings") || !strings.Contains(out, "host") {
		t.Fatalf("oak list std failed (code=%d):\n%s", code, out)
	}
	code, out = oak(t, "list", "--json", "std")
	if code != 0 {
		t.Fatalf("oak list --json std failed (code=%d):\n%s", code, out)
	}
	var listed []struct {
		Path   string `json:"path"`
		Module string `json:"module"`
	}
	if err := json.Unmarshal([]byte(out), &listed); err != nil {
		t.Fatalf("oak list --json std invalid JSON: %v\n%s", err, out)
	}
	if len(listed) < 20 || listed[0].Module != "std" {
		t.Fatalf("unexpected stdlib listing: count=%d first=%+v", len(listed), listed[:min(len(listed), 3)])
	}

	// Subdirectory support (cli-dx 15): both `oak list` and `oak doc` work from
	// a nested package directory inside a module.
	modDir := t.TempDir()
	geomDir := filepath.Join(modDir, "geometry")
	if err := os.MkdirAll(geomDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(modDir, "oak.mod"), []byte("module example.org/demo\noak 0.1.0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	geomFile := filepath.Join(geomDir, "point.oak")
	if err := os.WriteFile(geomFile, []byte("package geometry\n\npub origin: (): i32 = 0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	t.Chdir(geomDir)
	code, out = oak(t, "list")
	if code != 0 || !strings.Contains(out, "example.org/demo/geometry") {
		t.Fatalf("oak list from subdir failed (code=%d):\n%s", code, out)
	}
	code, out = oak(t, "doc")
	if code != 0 || !strings.Contains(out, "pub origin:") {
		t.Fatalf("oak doc from subdir failed (code=%d):\n%s", code, out)
	}
	// File arguments fail with a clear error.
	if code, out := oak(t, "list", geomFile); code == 0 || !strings.Contains(out, "is a file") {
		t.Fatalf("oak list <file> = (%d, %q), want file error", code, out)
	}
	if code, out := oak(t, "doc", geomFile); code == 0 || !strings.Contains(out, "is a file") {
		t.Fatalf("oak doc <file> = (%d, %q), want file error", code, out)
	}
}
