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

// Stores through a helper can reach a local of the split itself, a view of
// one, or an ancestor outside the captured frame. Only the last escapes.
func TestOakSolverConditionalAliasScope(t *testing.T) {
	const source = `touch: (dest: [*]u32): u32 {
  dest[0] = u32(9)
  dest[0]
}
maybe_touch: (gate: Bool, dest: [*]u32, x: u32): u32 =
  gate ? touch(dest) | x
captured: theorem (gate: Bool, x: u32) {
  a: [1]u32 = [1]u32{x}
  y: u32 = gate ? touch(span(&a)) | x
  a[0] == x
}
captured_ok: theorem (gate: Bool, x: u32) {
  a: [1]u32 = [1]u32{x}
  y: u32 = gate ? touch(span(&a)) | x
  a[0] == (gate ? u32(9) | x)
}
escaped: theorem (gate: Bool, x: u32) {
  a: [1]u32 = [1]u32{x}
  y: u32 = maybe_touch(gate, span(&a), x)
  a[0] == x
}
view_ok: theorem (gate: Bool, x: u32) {
  a: [1]u32 = [1]u32{x}
  v: [*]u32 = span(&a)
  y: u32 = gate ? touch(v) | x
  v[0] == (gate ? u32(9) | x)
}
multi_view_ok: theorem (k, x: u32) {
  a: [1]u32 = [1]u32{x}
  v: [*]u32 = span(&a)
  y: u32 = k ? | 0 => touch(v) | _ => x
  v[0] == (k == u32(0) ? u32(9) | x)
}
main: (): i32 = 0
`
	path := filepath.Join(t.TempDir(), "alias.oak")
	if err := os.WriteFile(path, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	for _, solver := range []string{"self", "oak"} {
		t.Run(solver, func(t *testing.T) {
			cross, escaped := "none", "open      escaped:"
			if solver == "oak" {
				cross, escaped = "go", "refuted   escaped: counterexample gate=1, x=0"
			}
			code, out := oak(t, "prove", "--solver", solver, "--cross", cross, path)
			if code != 1 || strings.Contains(out, "disagrees") {
				t.Fatalf("unexpected verdicts: exit %d\n%s", code, out)
			}
			for _, want := range []string{"refuted   captured: counterexample gate=1, x=0", "decided   captured_ok:", "decided   view_ok:", "decided   multi_view_ok:", escaped} {
				if !strings.Contains(out, want) {
					t.Errorf("missing %q:\n%s", want, out)
				}
			}
		})
	}
}
