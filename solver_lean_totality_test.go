package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestLeanProjectionNeedsSourceTotality(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "partial.oak")
	const source = `
read_at: (xs: []u8, pos: u32): u8 = xs[pos]
divide: (x: u8, den: u8): u8 = x / den
bad_read: theorem () { xs: [1]u8 = [1]u8{u8(7)}; read_at(view(&xs),u32(3)) == u8(0) }
view_read: theorem (xs: []u8) { read_at(xs, u32(0)) == read_at(xs, u32(0)) }
bad_div: theorem () = divide(u8(7), u8(0)) == u8(0)
safe_div: theorem (a: u32, b: u32) { !(a < b) || a + (b-a)/u32(3) < b }
main: (): i32 = 0
`
	if err := os.WriteFile(path, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--solver", "go", "--cross", "none", "--lean", filepath.Join(dir, "Theorems.lean"), "--check", "--lean-binary", leanBinary(t), path)
	if code != 1 {
		t.Fatalf("status %d: %s", code, out)
	}
	// bad_read reads past a one-element array and bad_div divides by zero:
	// each trap refutes its theorem on the ladder (125-verification.md
	// section 3) before the Lean rung is asked, so no projection can award
	// it. view_read indexes a view the ladder cannot decide, so the Lean
	// rung's totality refusal is what keeps it open.
	for _, want := range []string{"refuted   bad_read: the body traps", "open      view_read:", "refuted   bad_div: the body traps", "source totality for array or view indexing", "proved    safe_div:"} {
		if !strings.Contains(out, want) {
			t.Errorf("missing %q in %s", want, out)
		}
	}
}

// TestLeanProjectionRefusesTrappingViewAndCallbackTheorems holds the Lean
// rung to prove-engine F3: theorems whose bodies trap on unchecked view
// indexing, zero division, shift counts, or higher-order trapping callbacks
// must never be awarded `proved` through the totalized Lean projection.
func TestLeanProjectionRefusesTrappingViewAndCallbackTheorems(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "f3.oak")
	const source = `
div0: (x: u8): u8 = x / u8(0)
add1: (x: u8): u8 = x + u8(1)
apply_cb: (f: (u8) -> u8, x: u8): u8 = f(x)

idx_div: theorem (xs: []u8, d: u8) { xs[u32(0)] / d <= xs[u32(0)] }
shift_view: theorem (xs: []u8, n: u8) { (xs[u32(0)] >> n) <= xs[u32(0)] }
len_div: theorem (xs: []u8) { u32(1000) / len(xs) <= u32(1000) }
cb_div: theorem (xs: []u8, x: u8) { apply_cb(div0, x) == u8(0) }
cb_pure: theorem (xs: []u8, x: u8) { apply_cb(add1, x) == x + u8(1) }

main: (): i32 = 0
`
	if err := os.WriteFile(path, []byte(source), 0o600); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--solver", "go", "--cross", "none", "--lean", filepath.Join(dir, "Theorems.lean"), "--check", "--lean-binary", leanBinary(t), path)
	if code != 1 {
		t.Fatalf("status %d, want 1:\n%s", code, out)
	}
	for _, mustStayOpen := range []string{"idx_div", "shift_view", "len_div", "cb_div"} {
		if strings.Contains(out, "proved    "+mustStayOpen+":") {
			t.Errorf("SOUNDNESS VIOLATION: trapping theorem %s was awarded proved:\n%s", mustStayOpen, out)
		}
		if !strings.Contains(out, "open      "+mustStayOpen+":") {
			t.Errorf("%s should stay open:\n%s", mustStayOpen, out)
		}
	}
	if !strings.Contains(out, "source totality for division or remainder") {
		t.Errorf("expected division totality note in:\n%s", out)
	}
	if !strings.Contains(out, "proved    cb_pure:") {
		t.Errorf("pure higher-order theorem cb_pure should be proved by Lean:\n%s", out)
	}
}
