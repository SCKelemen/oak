package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// A refinement call is a construction (docs/spec/20-types.md section
// 11.0c): where the predicate admits the argument every lane returns the
// value, and where it does not the program traps. `prove` must say the
// same: decided for the valid call, refuted ("the body traps") for the
// invalid one. The self-hosted solver does not lower a refinement
// construction; it declines the theorem and the Go solver decides.
func TestRefinementCallsAgreeAcrossLanesAndProvers(t *testing.T) {
	for _, tc := range []struct {
		name    string
		payload int
		want    int
		traps   bool
	}{
		{name: "holds", payload: 50, want: 50},
		{name: "fails", payload: 150, traps: true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := fmt.Sprintf(`u16: type = u32 where value < 100
f: (x: u8): u32 = u16(x)
main: (): i32 = i32_bits_u32(f(%d))
gives: theorem () { f(%d) == %d }
`, tc.payload, tc.payload, tc.payload)
			file := writeRefinementProbe(t, tc.name, src)
			assertRefinementLanes(t, file, tc.want, tc.traps)
			assertRefinementProvers(t, file, tc.traps)
		})
	}
}

// D115's second face: a data-less protocol whose guard calls a name the
// program declares as a refinement. The table lowering used to read
// `u16(x)` as the conversion and answer 42 for a payload the refinement
// refuses; the compiled lanes now trap like the prover.
func TestProtocolRefinementGuardAgreesAcrossLanesAndProvers(t *testing.T) {
	for _, tc := range []struct {
		name    string
		payload int
		traps   bool
	}{
		{name: "holds", payload: 50},
		{name: "fails", payload: 150, traps: true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := fmt.Sprintf(`u16: type = u32 where value < 100
Gate: protocol = {
  initial Idle
  go(x: u8): Idle -> Idle when u16(x) < 200
}
legal: (): u32 = gate_legal(gate_initial(), .Go(%d)) ? 42 | 7
gives: theorem () { legal() == 42 }
main: (): i32 = i32_bits_u32(legal())
`, tc.payload)
			file := writeRefinementProbe(t, "protocol_"+tc.name, src)
			assertRefinementLanes(t, file, 42, tc.traps)
			assertRefinementProvers(t, file, tc.traps)
		})
	}
}

func writeRefinementProbe(t *testing.T, name, src string) string {
	t.Helper()
	file := filepath.Join(t.TempDir(), name+".oak")
	if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	return file
}

// assertRefinementLanes runs the program through `oak run`, the C lane
// and the native lane, requiring the same outcome in each.
func assertRefinementLanes(t *testing.T, file string, want int, traps bool) {
	t.Helper()
	if code, out := oak(t, "run", file); traps {
		if code == 0 {
			t.Fatalf("interpreter: exit 0, want the refinement's trap:\n%s", out)
		}
	} else if code != want {
		t.Fatalf("interpreter: exit %d, want %d:\n%s", code, want, out)
	}
	for _, lane := range []struct {
		name string
		args []string
	}{
		{name: "C", args: nil},
		{name: "native", args: []string{"--native"}},
	} {
		bin := filepath.Join(t.TempDir(), "program")
		args := append([]string{"build"}, lane.args...)
		args = append(args, "-o", bin, file)
		if code, out := oak(t, args...); code != 0 {
			t.Fatalf("%s build: exit %d:\n%s", lane.name, code, out)
		}
		cmd := exec.Command(bin)
		_ = cmd.Run()
		if cmd.ProcessState == nil {
			t.Fatalf("%s: the program did not run", lane.name)
		}
		code := cmd.ProcessState.ExitCode()
		if traps {
			if code == 0 {
				t.Fatalf("%s: exit 0, want the refinement's trap", lane.name)
			}
		} else if code != want {
			t.Fatalf("%s: exit %d, want %d", lane.name, code, want)
		}
	}
}

// assertRefinementProvers requires the Go solver and the default solver
// to agree with the executed program, and the self-hosted solver to
// decline the refinement construction rather than decide it.
func assertRefinementProvers(t *testing.T, file string, traps bool) {
	t.Helper()
	for _, mode := range []struct {
		name string
		args []string
	}{
		{name: "default"},
		{name: "go", args: []string{"--solver", "go"}},
	} {
		args := append([]string{"prove"}, mode.args...)
		args = append(args, file)
		code, out := oak(t, args...)
		if traps {
			if code != 1 || !strings.Contains(out, "refuted   gives: the body traps") || strings.Contains(out, "open") {
				t.Fatalf("prove %s: exit %d, want the trap refutation:\n%s", mode.name, code, out)
			}
		} else if code != 0 || !strings.Contains(out, "decided   gives: all 1 cases") {
			t.Fatalf("prove %s: exit %d, want the valid call decided:\n%s", mode.name, code, out)
		}
	}
	code, out := oak(t, "prove", "--solver", "self", "--cross", "none", file)
	if code != 1 || !strings.Contains(out, "outside the Oak lowering's subset (reason 114)") {
		t.Fatalf("self solver: exit %d, want the refinement declined:\n%s", code, out)
	}
}
