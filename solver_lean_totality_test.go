package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestLeanProjectionNeedsSourceTotality(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "partial.oak")
	const source = `
read_at: (xs: []u8, pos: u32): u8 = xs[pos]
divide: (x: u8, den: u8): u8 = x / den
bad_read: theorem () { xs: [1]u8 = [1]u8{u8(7)}; read_at(view(&xs),u32(3)) == u8(0) }
bad_div: theorem () = divide(u8(7), u8(0)) == u8(0)
safe_div: theorem (a: u32, b: u32) { !(a < b) || a + (b-a)/u32(3) < b }
main: (): i32 = 0
`
	if err := os.WriteFile(path, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--solver", "go", "--cross", "none", "--lean", filepath.Join(dir, "Theorems.lean"), "--check", "--lean-binary", leanBinary(t), path)
	if code != 1 {
		t.Fatalf("status %d: %s", code, out)
	}
	for _, want := range []string{"open      bad_read:", "open      bad_div:", "source totality for array or view indexing", "source totality for division or remainder", "proved    safe_div:"} {
		if !strings.Contains(out, want) {
			t.Errorf("missing %q in %s", want, out)
		}
	}
}
