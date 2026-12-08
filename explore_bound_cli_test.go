package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The explorer written in Oak holds as many reachable states as the Go
// explorer (docs/spec/125-verification.md section 2a, prove/solver/
// explore.oak): a protocol of exactly 65,536 states, two wrapping u8
// counters and a third that stays zero, is explored whole by both, and one
// state more is past both. The Oak explorer refused at a full table before
// looking a successor up, so the first protocol was "more than 65536
// reachable states" there while Go decided it, and the run exited 1 on the
// disagreement (replace-tla-modelcheck F6). k_small holds on every
// reachable state and is not inductive, so only the exploration decides it.
func TestOakExplorerHoldsAFullTable(t *testing.T) {
	const protocol = `
Wrap: protocol = {
  data { n: u8, m: u8, k: u8 }
  init { n: u8(0), m: u8(0), k: u8(0) }
  initial Run
  bump: Run -> Run then { data.n = data.n + u8(1) }
  drop: Run -> Run then { data.m = data.m - u8(1) }
  twice: Run -> Run then { data.k = data.k * u8(2) }
%s}

k_small: invariant (s: WrapState, d: WrapData) { d.k < u8(2) }

main: (): i32 = 0
`
	dir := t.TempDir()
	write := func(name, extra string) string {
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, []byte(strings.Replace(protocol, "%s", extra, 1)), 0o644); err != nil {
			t.Fatal(err)
		}
		return path
	}
	full := write("full.oak", "")
	code, out := oak(t, "prove", "--solver", "self", full)
	if code != 0 {
		t.Fatalf("65,536 states: exit %d, want 0:\n%s", code, out)
	}
	for _, want := range []string{
		"decided   k_small: invariant: holds on all 65536 reachable states",
		"oak prove: the Go ladder agrees on 1 of 1 rows",
	} {
		if !strings.Contains(out, want) {
			t.Errorf("65,536 states: missing %q in:\n%s", want, out)
		}
	}
	// Done at n = 5, m = 7 is the 65,537th state.
	over := write("over.oak", "  halt: Run -> Done when data.n == u8(5) && data.m == u8(7)\n")
	code, out = oak(t, "prove", "--solver", "self", over)
	if code != 1 {
		t.Fatalf("65,537 states: exit %d, want 1:\n%s", code, out)
	}
	for _, want := range []string{
		"open      k_small: ",
		"more than 65536 reachable states",
		"oak prove: the Go ladder agrees on 3 of 3 rows",
	} {
		if !strings.Contains(out, want) {
			t.Errorf("65,537 states: missing %q in:\n%s", want, out)
		}
	}
}
