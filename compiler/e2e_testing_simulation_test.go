package compiler

import (
	"os"
	"path/filepath"
	"testing"
)

// Deterministic simulation is deterministic across realizations
// (docs/spec/110-testing.md, "Simulated network"): the digests of a
// simulated-network run and of a scheduler run in
// examples/testing/simulation/digest.oak are pinned twice — by
// TestDigestPinned in that directory, which `oak test` compiles through the
// C backend, and here, where the interpreter evaluates the same text. Equal
// constants on both sides are bit-for-bit agreement of the two. The
// interpreted program calls no test reporter, so it needs no host hooks.
const (
	simulationNetDigest   = uint64(1381762866422099872)
	simulationSchedDigest = uint64(9660439868442720225)
)

func TestE2ETestingSimulationDigestInterpreted(t *testing.T) {
	digest, err := os.ReadFile(filepath.Join("..", "examples", "testing", "simulation", "digest.oak"))
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct {
		name string
		call string
		want uint64
	}{
		{"net", "net_digest", simulationNetDigest},
		{"sched", "sched_digest", simulationSchedDigest},
	} {
		t.Run(c.name, func(t *testing.T) {
			module := writeModule(t, map[string]string{
				"oak.mod":    "module example.com/simulation_digest\noak 0.1.0\n",
				"digest.oak": string(digest),
				"main.oak": "package main\n\nmain: (): i64 = i64_bits_u64(" + c.call +
					"(u32(2463534242)))\n",
			})
			if got := uint64(interpretModule(t, module)); got != c.want {
				t.Fatalf("interpreter: %s = %d, want %d (the C backend's value, pinned in examples/testing/simulation/net_test.oak)", c.call, got, c.want)
			}
		})
	}
}
