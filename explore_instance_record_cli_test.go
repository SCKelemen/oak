package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The explorer packs a protocol's data into its state key field by field
// (prove/explore/domains.go flattenPackFields). A field that holds an
// instance of a generic record, `held: Pair[3]`, has a record type named
// for the instance (Pair_3): the checker gives the type with its fields
// and declares it under no name of the program. The packer looked the
// record up by that name, found none, and `oak prove --explore` stopped
// ("packing GateData: record Pair_3 at d.held did not resolve") where the
// default mode decides and refutes. It now reads an instance's fields from
// its type, and the explorer's verdicts are the default mode's.
func TestExploreTakesAnInstanceOfAGenericRecord(t *testing.T) {
	const source = `Pair[M: u8]: type = struct { low: u8, high: u8 }

Gate: protocol = {
  data { held: Pair[3], level: u16 }
  init { held: Pair { low: u8(1), high: u8(2) }, level: u16(9) }
  initial Idle
  set(to: u8): Idle -> Idle then {
    data.level = u16(to) + u16(data.held.low) + u16(6)
    data.held.low = to < u8(4) ? { to } | { data.held.low }
  }
}

high_kept: theorem (s: GateState, d: GateData) { d.held.high == u8(2) }
low_small: theorem (s: GateState, d: GateData) { d.held.low < u8(4) }
level_high: theorem (s: GateState, d: GateData) { d.level > u16(9) }
`
	path := filepath.Join(t.TempDir(), "pair.oak")
	if err := os.WriteFile(path, []byte(source), 0o600); err != nil {
		t.Fatal(err)
	}
	for _, mode := range [][]string{{"--explore"}, nil} {
		code, out := oak(t, append(append([]string{"prove"}, mode...), path)...)
		if code != 1 {
			t.Fatalf("%v: exit %d, want 1:\n%s", mode, code, out)
		}
		wants := []string{"decided   high_kept: ", "decided   low_small: ", "refuted   level_high: "}
		if mode != nil {
			wants = []string{
				"decided   high_kept: holds on all 1024 reachable states",
				"decided   low_small: holds on all 1024 reachable states",
				"refuted   level_high: invariant level_high violated at depth 0",
			}
		}
		for _, want := range wants {
			if !strings.Contains(out, want) {
				t.Errorf("%v: missing %q:\n%s", mode, want, out)
			}
		}
	}
}
