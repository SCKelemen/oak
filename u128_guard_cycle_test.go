package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A refinement may take the name of a primitive type
// (compiler/e2e_refinement_globals_test.go), its own base's among them:
// the checker gives the base of `u8: type = byte where value > 5` as u8.
// The prover's walk for a u128 theorem (prove/u128_bits.go
// theoremMentionsU128) followed that guard's base back to the guard
// without end, and `oak prove` died of a stack overflow in every mode on
// a u128 theorem that names `u8` first. sam/prove-oak-skipped-names
// sends one more such program there in the default mode, through the Go
// witness pass: an annotated parameter whose body constructs the
// refinement (TestGoHalfReadsARefinementSpelledLikeAPrimitiveByItsBinding).
func TestProveEndsBesideARefinementNamedLikeItsBase(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "guard.oak")
	src := `u8: type = byte where value > 5
f: (y: u8, x: u128): u128 = x
named: theorem (y: u8, x: u128) { x == x }
called: theorem (y: u8, x: u128) { f(y, x) == x }
main: (): i32 {
  y: u8 = 3
  f(y, u128(42)) == u128(42) ? 42 | 7
}
`
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	if code, out := oak(t, "run", path); code != 42 {
		t.Fatalf("the program exits %d, not 42:\n%s", code, out)
	}
	for _, mode := range [][]string{nil, {"--solver", "go"}, {"--solver", "sat", "--cross", "none"}} {
		code, text := oak(t, append(append([]string{"prove"}, mode...), path)...)
		if code != 0 || strings.Contains(text, "stack overflow") {
			t.Errorf("%v: exit %d:\n%s", mode, code, text)
			continue
		}
		for _, name := range []string{"named", "called"} {
			if !strings.Contains(text, "decided   "+name+":") {
				t.Errorf("%v: %s is not decided:\n%s", mode, name, text)
			}
		}
	}
}
