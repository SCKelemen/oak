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

// The same walk under a theorem with no u128 in it: the default mode's
// witness pass asks it of every theorem (prove/u128_bdd.go
// witnessU128Theorem, from CrossCheck.Witness). Beside
// `u8: type = byte where value > 5`, a closed theorem over a local
// annotated `u8` and the construction `u8(7)` died of a stack overflow in
// the default mode, while `--solver go` decided it; it is the program
// D70's repair of the checker's recursion check met with `u8` for the
// base. A refinement whose own predicate writes the builtin's name
// (`u8(5)` there is the builtin) took the walk through the predicate.
func TestProveEndsBesideARefinementNamedLikeItsBaseWithoutU128(t *testing.T) {
	for _, test := range []struct{ name, src, verdict string }{
		{"construction", `u8: type = byte where value > 5
row: (): Bool {
  x: u8 = 3
  y := u8(7)
  x == 3 && y == 7
}
kept: theorem () { row() }
main: (): i32 = row() ? 42 | 7
`, "decided   kept:"},
		{"predicate", `u8: type = u16 where value > 5 && u8(5) > 4
low: theorem (x: u8) { x > 0 }
main: (): i32 {
  x: u8 = 0
  x > 0 ? 7 | 42
}
`, "refuted   low:"},
	} {
		t.Run(test.name, func(t *testing.T) {
			path := filepath.Join(t.TempDir(), "guard.oak")
			if err := os.WriteFile(path, []byte(test.src), 0o644); err != nil {
				t.Fatal(err)
			}
			if code, out := oak(t, "run", path); code != 42 {
				t.Fatalf("the program exits %d, not 42:\n%s", code, out)
			}
			for _, mode := range [][]string{nil, {"--solver", "go"}, {"--solver", "sat", "--cross", "none"}} {
				_, text := oak(t, append(append([]string{"prove"}, mode...), path)...)
				if strings.Contains(text, "stack overflow") || !strings.Contains(text, test.verdict) {
					t.Errorf("%v: want %q:\n%s", mode, test.verdict, text)
				}
			}
		})
	}
}
