package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The parser written in Oak skips a top-level declaration outside its
// subset and goes on at the next one (prove/solver/tree.oak px_recover):
// the theorems that do not need it are decided in Oak, a theorem that
// calls it is declined, and a theorem the parser skipped itself is an
// open row with the reason. Before, the first such declaration refused
// the whole file (the parity census: 78 of 267 probe files).
func TestOakParserSkipsADeclarationOutsideItsSubset(t *testing.T) {
	const source = `identity[T]: (x: T): T = x

double: (x: u8): u8 = x + x

double_is_shift: theorem (x: u8) { double(x) == x << u8(1) }
uses_generic: theorem (x: u8) { identity(x) == x }
stops: theorem (x: u8) {
  i: u8 = 0
  while i < u8(3) {
    break
  }
  i == u8(0)
}
twice_commutes: theorem (x: u8, y: u8) { double(x) + double(y) == double(y) + double(x) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "skip.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	_, text := oak(t, "prove", "--solver", "self", "--cross", "none", file)
	for _, want := range []string{
		"decided   double_is_shift:",
		"decided   twice_commutes:",
		"open      uses_generic: outside the Oak lowering's subset",
		"open      stops: outside the Oak parser's subset (reason 389)",
	} {
		if !strings.Contains(text, want) {
			t.Fatalf("want %q in:\n%s", want, text)
		}
	}
	if strings.Contains(text, "refuted") || strings.Contains(text, "the file is outside") {
		t.Fatalf("a skipped declaration refuted a theorem or refused the file:\n%s", text)
	}
}
