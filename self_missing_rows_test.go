package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A theorem the Oak shell makes no row for is never passed over in silence.
// Under --solver self --cross none, a law's obligation, which the shell does
// not state yet (the parser written in Oak skips a function with a `laws`
// clause, reason 354), is an open row of its own, and the run exits 1 even
// beside a theorem the shell decides. Before, the file gave `1 decided`
// and exit status 0, and the false law went unseen.
func TestSelfProveReportsTheoremsTheShellLeaves(t *testing.T) {
	const source = `bad_sub: (a: u32, b: u32): u32 laws { associative } = a - b
twice: theorem (x: u8) { x + x == x * u8(2) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "law.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	code, text := oak(t, "prove", "--solver", "self", "--cross", "none", file)
	if code != 1 || !strings.Contains(text, "decided   twice:") || !strings.Contains(text, "open      law_bad_sub_associative: a law of bad_sub, whose obligation the Oak shell does not state yet") {
		t.Fatalf("exit %d:\n%s", code, text)
	}
}
