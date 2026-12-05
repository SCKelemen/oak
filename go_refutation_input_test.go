package main

import (
	"os"
	"path/filepath"
	"testing"
)

// The Go deciders' refutations were printed as they came: the bit-level
// rung of --solver go (blastOr), the u128 decider's refutation the default
// mode returns at the bit-level rung without the Oak side or --cross go
// seeing it, and the Go decider's verdict where the Oak solver does not
// take a term. Beside a refinement declared as u128 over u8, a callee's
// parameter annotated u128 is the builtin (docs/spec/20-types.md section
// 11.0c), and take(300) holds; the Go lowering restated the callee by the
// annotation's spelling, and the default mode refuted `kept` and `direct`
// with "counterexample " and no input. Each Go refutation is held to the
// interpreter at its input now (prove.holdGoRefutation): neither is
// refuted, and the false `wrapped` still is.
func TestProveHoldsAGoRefutationToItsInput(t *testing.T) {
	path := filepath.Join(t.TempDir(), "callee.oak")
	src := `u128: type = u8 where value > 5
pub take: (k: u128): Bool = k == 300
pub narrow: (k: u128): Bool = k == 44
row: (): Bool {
  take(300)
}
kept: theorem () { row() }
direct: theorem () { take(300) }
wrapped: theorem () { narrow(300) }
`
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	_, text := oak(t, "prove", path)
	for _, name := range []string{"kept", "direct"} {
		if _, refuted := refutedRow(text, name); refuted {
			t.Errorf("the true %s is refuted:\n%s", name, text)
		}
	}
	if _, refuted := refutedRow(text, "wrapped"); !refuted {
		t.Errorf("the false wrapped is not refuted:\n%s", text)
	}
}
