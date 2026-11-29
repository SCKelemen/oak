package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestOakSolverJoinsValueArmEffects(t *testing.T) {
	const source = `Pair: type = struct { val: u32 }
bad: theorem (gate: Bool, x: u32) {
  n: u32 = 0
  v: u32 = gate ? { n = x + u32(1); n } | { n = x + u32(2); n }
  n == x + u32(2)
}
scalar: theorem (gate: Bool, x: u32) {
  n: u32 = 0
  v: u32 = gate ? { n = x + u32(1); n } | { n = x + u32(2); n }
  n == v && n == (gate ? x + u32(1) | x + u32(2))
}
aggregate: theorem (gate: Bool, x: u32) {
  r: Pair = Pair { val: x }
  v: Pair = gate ? { r.val = r.val + u32(1); r } | { r.val = r.val + u32(2); r }
  r.val == v.val && v.val == (gate ? x + u32(1) | x + u32(2))
}
multi: theorem (k, x: u32) {
  n: u32 = x
  v: u32 = k ? | 0 => { n = n + u32(1); n } | 1 => { n = n + u32(2); n } | _ => { n = n + u32(3); n }
  n == v && n == x + (k ? | 0 => u32(1) | 1 => u32(2) | _ => u32(3))
}
multi_aggregate: theorem (k, x: u32) {
  r: Pair = Pair { val: x }
  v: Pair = k ? | 0 => { r.val = r.val + u32(1); r } | _ => { r.val = r.val + u32(2); r }
  r.val == v.val && r.val == x + (k == u32(0) ? u32(1) | u32(2))
}
main: (): i32 = 0
`
	path := filepath.Join(t.TempDir(), "branches.oak")
	if err := os.WriteFile(path, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	for _, solver := range []string{"oak", "self"} {
		t.Run(solver, func(t *testing.T) {
			// The independent run must refute the false law on its own.
			cross := "go"
			if solver == "self" {
				cross = "none"
			}
			code, out := oak(t, "prove", "--solver", solver, "--cross", cross, path)
			if code != 1 || strings.Contains(out, "disagrees") || !strings.Contains(out, "refuted   bad: counterexample gate=1, x=0") {
				t.Fatalf("wrong verdicts: exit %d\n%s", code, out)
			}
			for _, law := range []string{"scalar", "aggregate", "multi", "multi_aggregate"} {
				if !strings.Contains(out, "decided   "+law+":") {
					t.Errorf("missing true law %s:\n%s", law, out)
				}
			}
		})
	}
}

// The owner can reside in a caller's frame, outside the branch snapshot.
func TestOakSolverLeavesConditionalAliasStoreOpen(t *testing.T) {
	const source = `touch: (dest: [*]u32): u32 {
  dest[0] = u32(9)
  dest[0]
}
bad_alias: theorem (gate: Bool, x: u32) {
  a: [1]u32 = [1]u32{x}
  y: u32 = gate ? touch(span(&a)) | x
  a[0] == x
}

main: (): i32 = 0
`
	path := filepath.Join(t.TempDir(), "alias.oak")
	if err := os.WriteFile(path, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--solver", "self", "--cross", "none", path)
	if code != 1 || !strings.Contains(out, "open      bad_alias:") {
		t.Fatalf("alias store outside the snapshot: exit %d\n%s", code, out)
	}
	code, out = oak(t, "prove", "--cross", "go", path)
	if code != 1 || !strings.Contains(out, "refuted   bad_alias: counterexample gate=1, x=0") {
		t.Fatalf("default solver missed the caller-visible write: exit %d\n%s", code, out)
	}
}
