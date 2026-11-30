package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A counterexample spells each parameter as a value of its type, in every
// solver mode alike: a signed parameter from its least value (an i64's
// type mark used to wrap into the next leaf's slot), a float in Go's exact
// 'x' spelling with a NaN's bits kept, and a trap as "the body traps at"
// its input, or "the body traps" for a theorem without parameters. The
// parser written in Oak takes `pub` declarations, so --solver self proves
// the file too (review findings redteam-arith "noticed" 2, r23, r27).
func TestCounterexamplesSpellTheirTypes(t *testing.T) {
	t.Setenv("OAK_SAT_SOLVER", "")
	path := filepath.Join(t.TempDir(), "spell.oak")
	source := `pub cut: (x: f64): i32 = i32_trunc_f64(x)
pub left8: (x: u8, n: u8): u8 = x << n
signed32: theorem (b: i32) { i64(b) >= i64(-1) }
signed64: theorem (a: i64) { a > i64(-9223372036854775807) }
nan32: theorem (x: f32) { x == x }
exact: theorem (x: f64) { u64_bits_f64(x) != u64(0x3FF8000000000000) }
total: theorem (x: f64) { cut(x) == cut(x) }
boundary: theorem () { left8(u8(1), u8(8)) == u8(0) }
main: (): i32 = 0
`
	if err := os.WriteFile(path, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	for _, mode := range [][]string{nil, {"--solver", "go"}, {"--solver", "self"}} {
		_, out := oak(t, append(append([]string{"prove"}, mode...), path)...)
		for _, want := range []string{
			"refuted   signed32: counterexample b=-2",
			"refuted   signed64: counterexample a=-9223372036854775808",
			"refuted   nan32: counterexample x=NaN(0x",
			"refuted   exact: counterexample x=0x1.8p+00",
			"refuted   total: the body traps at x=",
			"refuted   boundary: the body traps",
		} {
			if !strings.Contains(out, want) {
				t.Errorf("%v: missing %q in:\n%s", mode, want, out)
			}
		}
		if strings.Contains(out, "boundary: the body traps at") {
			t.Errorf("%v: a theorem without parameters has no input to name:\n%s", mode, out)
		}
		if len(mode) == 2 && mode[1] == "self" && !strings.Contains(out, "the Go ladder agrees on 6 of 6 rows") {
			t.Errorf("--solver self disagrees with its Go ladder:\n%s", out)
		}
	}
}
