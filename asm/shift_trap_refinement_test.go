package asm

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
	"time"
)

func shiftLaw(width int, op, count string) string {
	return fmt.Sprintf("law: (gate: Bool, x, n: u%d) -> Bool = !gate || (x %s %s) == x\n", width, op, count)
}

// Exercise lowerTheorem itself: compare both the presence of a trap root and
// its value on the path, for folded and symbolic counts of each width.
func TestShiftTrapGuardRefinement(t *testing.T) {
	var rows []byte
	for _, width := range []int{8, 16, 32, 64} {
		w := uint64(width)
		counts := []uint64{0, 1, w - 1, w, w + 1, mask(width)}
		if width == 8 {
			counts = make([]uint64, 256)
			for i := range counts {
				counts[i] = uint64(i)
			}
		}
		for _, op := range []string{"<<", ">>"} {
			dynamic := lowerTheoremRootFixture(t, shiftLaw(width, op, "n"))
			for _, n := range counts {
				constant := lowerTheoremRootFixture(t, shiftLaw(width, op, fmt.Sprintf("u%d(%d)", width, n)))
				for mode, terms := range []*loweredTheorem{dynamic, constant} {
					wantRoot := mode == 0 || n >= w
					if (len(terms.traps) != 0) != wantRoot || len(terms.traps) > 1 {
						t.Fatalf("u%d %s %d, folded=%t: %d trap roots, want root=%t", width, op, n, mode == 1, len(terms.traps), wantRoot)
					}
					for _, gate := range []uint64{0, 1} {
						observation := byte('-')
						if wantRoot {
							fired := terms.traps[0].eval(map[string]uint64{"gate": gate, "n": n}) != 0
							if fired != (gate != 0 && n >= w) {
								t.Fatalf("u%d %s %d, folded=%t, gate=%d: trap=%t", width, op, n, mode == 1, gate, fired)
							}
							observation = '0'
							if fired {
								observation = '1'
							}
						}
						rows = append(rows, observation)
					}
				}
			}
		}
	}
	t.Run("Lean", func(t *testing.T) {
		lake, err := exec.LookPath("lake")
		if err != nil {
			if os.Getenv("OAK_REQUIRE_SHIFT_GUARD_LEAN") != "" {
				t.Fatal("lake required for shift guard correspondence")
			}
			t.Skip("lake unavailable for shift guard correspondence")
		}
		ctx, cancel := context.WithTimeout(t.Context(), 2*time.Minute)
		defer cancel()
		run := func(args ...string) []byte {
			t.Helper()
			cmd := exec.CommandContext(ctx, lake, args...)
			cmd.Dir = filepath.Join("..", "spec", "lean")
			out, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("lake %v: %v\n%s", args, err, out)
			}
			return out
		}
		run("build", "Oak.Shifts")
		got := bytes.TrimSpace(run("env", "lean", "--run", "CheckShiftTrapGuards.lean"))
		if !bytes.Equal(got, rows) {
			t.Fatalf("Lean guard table differs from the %d production outcomes", len(rows))
		}
		t.Logf("Go and Lean agree on %d trap-root observations", len(rows))
	})
}

func BenchmarkShiftTrapTheoremLowering(b *testing.B) {
	for _, count := range []string{"n", "u32(31)", "u32(32)"} {
		b.Run(count, func(b *testing.B) {
			sig, functions := parseTheoremRootProgram(b, shiftLaw(32, "<<", count), "law")
			b.ReportAllocs()
			for b.Loop() {
				if _, refused := lowerTheorem(sig, functions, nil, Declarations{}); refused != nil {
					b.Fatal(refused.Message)
				}
			}
		})
	}
}
