package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestFiniteProofShiftsUseOperandWidth(t *testing.T) {
	path := filepath.Join(t.TempDir(), "shifts.oak")
	var source strings.Builder
	for _, width := range []int{8, 16, 32, 64} {
		typ := fmt.Sprintf("u%d", width)
		for _, op := range []struct{ name, symbol string }{{"left", "<<"}, {"right", ">>"}} {
			fmt.Fprintf(&source, "%s%d: (x: %s, count: %s): %s = x %s count\n", op.name, width, typ, typ, typ, op.symbol)
			fmt.Fprintf(&source, "%s%d_boundary: theorem () = %s%d(%s(1), %s(%d)) == %s(0)\n", op.name, width, op.name, width, typ, typ, width, typ)
		}
		fmt.Fprintf(&source, "safe%d: theorem () = right%d(left%d(%s(1), %s(%d)), %s(%d)) == %s(1)\n", width, width, width, typ, typ, width-1, typ, width-1, typ)
	}
	source.WriteString("main: (): i32 = 0\n")
	if err := os.WriteFile(path, []byte(source.String()), 0600); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--solver", "go", "--cross", "none", path)
	if code != 1 {
		t.Fatalf("status %d: %s", code, out)
	}
	for _, width := range []int{8, 16, 32, 64} {
		for _, op := range []string{"left", "right"} {
			// A shift by the full width traps, so the theorem is refuted
			// (125-verification.md section 3), not left open.
			want := fmt.Sprintf("refuted   %s%d_boundary: the body traps", op, width)
			if !strings.Contains(out, want) {
				t.Errorf("missing %q in %s", want, out)
			}
		}
		want := fmt.Sprintf("decided   safe%d:", width)
		if !strings.Contains(out, want) {
			t.Errorf("missing %q in %s", want, out)
		}
	}
}

// A theorem whose body traps on some input is refuted at that input in
// every solver mode (125-verification.md section 3). The exhaustive rungs
// in Go and in Oak reported such a body open, and --solver self then
// disagreed with its Go ladder (review findings prove-engine F2, cli-dx 1,
// redteam-arith r06).
func TestTrappingTheoremIsRefutedInEveryMode(t *testing.T) {
	// The certificate rung runs the solver written in Oak, whatever SAT
	// solver the host has.
	t.Setenv("OAK_SAT_SOLVER", "")
	const theorem = "shl8: theorem (x: u8, s: u8) { s != u8(8) || (x << s) == u8(0) }\nmain: (): i32 = 0\n"
	// The package form: the parser written in Oak declined a file that
	// starts with a package clause, so --solver self printed no row.
	for _, source := range []string{theorem, "package main\n\n" + theorem} {
		path := filepath.Join(t.TempDir(), "shl8.oak")
		if err := os.WriteFile(path, []byte(source), 0600); err != nil {
			t.Fatal(err)
		}
		for _, mode := range [][]string{nil, {"--solver", "go"}, {"--solver", "oak"}, {"--solver", "sat"}, {"--solver", "self"}} {
			code, out := oak(t, append(append([]string{"prove"}, mode...), path)...)
			if code != 1 || !strings.Contains(out, "refuted   shl8: the body traps") || !strings.Contains(out, "s=8, x=0") {
				t.Errorf("%v on %q: exit %d:\n%s", mode, source[:12], code, out)
			}
			if len(mode) == 2 && mode[1] == "self" && !strings.Contains(out, "the Go ladder agrees on 1 of 1 rows") {
				t.Errorf("--solver self on %q disagrees with its Go ladder:\n%s", source[:12], out)
			}
		}
	}
}

// A constant index past the end of a fixed array traps wherever the read
// is reached, so its theorem is refuted in every mode alike; both
// lowerings declined such a read and left the theorem open. A read the
// body never reaches, behind a short-circuit, is no trap.
func TestConstantIndexPastTheEndIsRefuted(t *testing.T) {
	t.Setenv("OAK_SAT_SOLVER", "")
	path := filepath.Join(t.TempDir(), "past.oak")
	const source = `read_at: (xs: []u8, pos: u32): u8 = xs[pos]
bad_read: theorem () { xs: [1]u8 = [1]u8{u8(7)}; read_at(view(&xs), u32(3)) == u8(0) }
local_read: theorem (k: u8) { xs: [2]u8 = [2]u8{k, k}; xs[3] == k }
guarded: theorem (k: u8) { xs: [2]u8 = [2]u8{k, k}; k == k || xs[3] == k }
main: (): i32 = 0
`
	if err := os.WriteFile(path, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	for _, mode := range [][]string{nil, {"--solver", "go"}, {"--solver", "self"}} {
		code, out := oak(t, append(append([]string{"prove"}, mode...), path)...)
		for _, want := range []string{"refuted   bad_read: the body traps", "refuted   local_read: the body traps", "decided   guarded:"} {
			if !strings.Contains(out, want) {
				t.Errorf("%v: exit %d, missing %q in:\n%s", mode, code, want, out)
			}
		}
		if len(mode) == 2 && mode[1] == "self" && !strings.Contains(out, "the Go ladder agrees on 3 of 3 rows") {
			t.Errorf("--solver self disagrees with its Go ladder:\n%s", out)
		}
	}
}
