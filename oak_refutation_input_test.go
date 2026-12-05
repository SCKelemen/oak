package main

import (
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"
)

// The default mode took a refutation from the Oak solver when the Go side
// agreed on the verdict, or when the Go decider did not take the theorem
// and its domain was too wide to enumerate; neither checked the input the
// refutation names (prove_cmd.go). The Oak side reads the source with a
// parser and serializer of its own, and a reading unlike the checker's
// printed counterexamples at which the claim holds:
//   - beside a refinement declared as u8 over u16, `u8(x)` is its
//     construction (docs/spec/20-types.md, a refinement under the name of
//     a builtin type). The Oak parser skips the declaration, and the
//     serializer took the call for the builtin conversion: the false
//     `x <= 5 || u8(x) < 256` was refuted at x = 6, where it holds, with
//     "the Go interpreter agrees" (the interpreter refutes it at 256).
//   - a method on a binding named arm64 was read as the instruction, and
//     the true `holds` over a u32 was refuted at x = 0, with "the Go
//     decider does not take it".
//
// Each refutation still standing is held to the interpreter at its input
// now (prove.CrossCheck.HoldsAtOakInput): where the claim holds there, the
// row is open. A refutation at a counterexample stands.
func TestProveHoldsAnOakRefutationToItsInput(t *testing.T) {
	for _, test := range []struct {
		name, src string
		// least: a row refuted must name an x of at least this value.
		least map[string]uint64
		// refuted: rows that must be refuted; notRefuted: rows that must not.
		refuted, notRefuted []string
	}{
		{name: "refinement declared as u8", src: `u8: type = u16 where value > 5
fits: theorem (x: u16) { x <= 5 || u8(x) < 256 }
`, least: map[string]uint64{"fits": 256}},
		{name: "refinement under a name of its own", src: `Ow: type = u16 where value > 5
fits: theorem (x: u16) { x <= 5 || Ow(x) < 256 }
`, least: map[string]uint64{"fits": 256}, refuted: []string{"fits"}},
		{name: "method on a binding named arm64", src: `Arm: type = | Big | Little

fn (a: Arm) rev32(x: u32) -> u32 { x + u32(1) }

f: (x: u32): u32 {
  arm64: Arm = Arm.Big
  arm64.rev32(x)
}

holds: theorem (x: u32) { f(x) == x + u32(1) }
`, notRefuted: []string{"holds"}},
		{name: "counterexamples", src: `small: theorem (x: u8) { x != u8(77) }
wide: theorem (x: u32) { x != u32(77) }
pair: theorem (x: u32, y: u32) { x + y != u32(9) || x < u32(5) }
`, least: map[string]uint64{"small": 77, "wide": 77}, refuted: []string{"small", "wide", "pair"}},
	} {
		t.Run(test.name, func(t *testing.T) {
			path := filepath.Join(t.TempDir(), "refutation.oak")
			if err := os.WriteFile(path, []byte(test.src), 0o644); err != nil {
				t.Fatal(err)
			}
			_, text := oak(t, "prove", path)
			for name, least := range test.least {
				row, refuted := refutedRow(text, name)
				if !refuted {
					continue
				}
				if x, named := counterexampleX(row); !named || x < least {
					t.Errorf("%s is refuted at an input where the claim holds (x of at least %d falsifies it):\n%s", name, least, text)
				}
			}
			for _, name := range test.refuted {
				if _, refuted := refutedRow(text, name); !refuted {
					t.Errorf("%s is not refuted:\n%s", name, text)
				}
			}
			for _, name := range test.notRefuted {
				if _, refuted := refutedRow(text, name); refuted {
					t.Errorf("the true %s is refuted:\n%s", name, text)
				}
			}
		})
	}
}

// refutedRow is the row `oak prove` printed refuting the named theorem.
func refutedRow(text, name string) (string, bool) {
	for _, line := range strings.Split(text, "\n") {
		if strings.HasPrefix(line, "refuted   "+name+":") {
			return line, true
		}
	}
	return "", false
}

var counterexampleXPattern = regexp.MustCompile(`counterexample x ?= ?(\d+)`)

// counterexampleX is the value of x a refuted row's counterexample names.
func counterexampleX(row string) (uint64, bool) {
	m := counterexampleXPattern.FindStringSubmatch(row)
	if m == nil {
		return 0, false
	}
	x, err := strconv.ParseUint(m[1], 10, 64)
	return x, err == nil
}
