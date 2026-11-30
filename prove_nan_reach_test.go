package main

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// The ways a claim reaches a package global computed at load from which
// NaN an operation yielded (docs/spec/125-verification.md section 3): from
// another package, through a borrow, through an initializer that writes
// package state, and through the Lean projection, which defines the global
// by its initializer and computes it with Lean's own floats. None may be
// decided, refuted, or proved.

// nanReachRows returns each row's verdict and the row itself.
func nanReachRows(out string) (verdicts, rows map[string]string) {
	verdicts, rows = map[string]string{}, map[string]string{}
	row := regexp.MustCompile(`(?m)^(decided|refuted|open|proved)\s+([A-Za-z0-9_]+):.*$`)
	for _, m := range row.FindAllStringSubmatch(out, -1) {
		verdicts[m[2]], rows[m[2]] = m[1], m[0]
	}
	return verdicts, rows
}

// TestProveNaNDerivedGlobalAcrossPackages: the globals are another
// package's, read directly and through that package's functions, over a
// u8 (the exhaustive rung) and over a u64 (the bit-level and word-level
// rungs). The row of the exhaustive rung names the global as the source
// spells it.
func TestProveNaNDerivedGlobalAcrossPackages(t *testing.T) {
	root := writeTree(t, map[string]string{
		"oak.mod": "module example.com/reach\noak 0.1.0\n",
		"nums/nums.oak": `package nums
pub GI: u64 = u64_bits_f64(f64(0.0) / f64(0.0))
pub GB: Bool = (u64_bits_f64(f64(0.0) / f64(0.0)) >> u64(63)) == u64(0)
pub G: f64 = f64(0.0) / f64(0.0)
pub CI: u64 = u64(40) + u64(2)
pub gi: (): u64 = GI
pub gb: (): Bool = GB
pub g_bits: (): u64 = u64_bits_f64(G)
pub ci: (): u64 = CI
`,
		"main.oak": `nums := import("example.com/reach/nums")
direct_int_narrow: theorem (k: u8) { (nums.GI >> u64(63)) == u64(0) }
direct_int_wide: theorem (x: u64) { (nums.GI >> u64(63)) == u64(0) || x == u64(5) }
direct_bool_narrow: theorem (k: u8) { nums.GB }
direct_bool_wide: theorem (x: u64) { nums.GB || x == u64(5) }
direct_float_narrow: theorem (k: u8) { (u64_bits_f64(nums.G) >> u64(63)) == u64(0) }
direct_float_wide: theorem (x: u64) { (u64_bits_f64(nums.G) >> u64(63)) == u64(0) || x == u64(5) }
call_int_narrow: theorem (k: u8) { (nums.gi() >> u64(63)) == u64(0) }
call_int_wide: theorem (x: u64) { (nums.gi() >> u64(63)) == u64(0) || x == u64(5) }
call_bool_narrow: theorem (k: u8) { nums.gb() }
call_bool_wide: theorem (x: u64) { nums.gb() || x == u64(5) }
call_float_narrow: theorem (k: u8) { (nums.g_bits() >> u64(63)) == u64(0) }
call_float_wide: theorem (x: u64) { (nums.g_bits() >> u64(63)) == u64(0) || x == u64(5) }
control_narrow: theorem (k: u8) { nums.CI == u64(42) && nums.ci() == u64(42) }
control_wide: theorem (x: u64) { nums.CI == u64(42) || x == u64(5) }
main: (): i32 = 0
`,
	})
	_, out := oak(t, "prove", "--cross", "go", root)
	if strings.Contains(out, "disagrees") {
		t.Fatalf("the lowerings or the rungs disagree:\n%s", out)
	}
	verdicts, rows := nanReachRows(out)
	if len(verdicts) != 14 {
		t.Fatalf("oak prove reported %d of 14 theorems:\n%s", len(verdicts), out)
	}
	for name, verdict := range verdicts {
		want := "open"
		if strings.HasPrefix(name, "control_") {
			want = "decided"
		}
		if verdict != want {
			t.Errorf("%s is %q, want %s:\n%s", name, verdict, want, rows[name])
		}
	}
	for name, global := range map[string]string{"direct_int_narrow": "GI", "direct_bool_narrow": "GB", "call_int_narrow": "GI", "call_bool_narrow": "GB"} {
		if want := "the claim reads example.com/reach/nums." + global + ", computed at load from which NaN an operation yielded"; !strings.Contains(rows[name], want) {
			t.Errorf("%s does not name the global it read (%q):\n%s", name, want, rows[name])
		}
	}
}

// TestProveNaNDerivedGlobalThroughBorrowsAndState: an array global built
// from the bits is read through a view and by value; and an initializer
// that calls a function writing another global is not a value the finite
// decider has at all — the theorem is open for that reason, as before.
func TestProveNaNDerivedGlobalThroughBorrowsAndState(t *testing.T) {
	const src = `GA: [2]u64 = [2]u64{u64_bits_f64(f64(0.0) / f64(0.0)), u64(1)}
first_viewed: (): u64 {
  v: []u64 = view(&GA)
  v[0]
}
first_copied: (): u64 {
  a: [2]u64 = GA
  a[0]
}
view_narrow: theorem (k: u8) { (first_viewed() >> u64(63)) == u64(0) }
view_wide: theorem (x: u64) { (first_viewed() >> u64(63)) == u64(0) || x == u64(5) }
value_narrow: theorem (k: u8) { (first_copied() >> u64(63)) == u64(0) }
value_wide: theorem (x: u64) { (first_copied() >> u64(63)) == u64(0) || x == u64(5) }

counter: u64 = 0
set: (): u64 {
  counter = u64_bits_f64(f64(0.0) / f64(0.0))
  counter
}
GS: u64 = set()
written_narrow: theorem (k: u8) { (GS >> u64(63)) == u64(0) }
written_wide: theorem (x: u64) { (GS >> u64(63)) == u64(0) || x == u64(5) }
counter_narrow: theorem (k: u8) { (counter >> u64(63)) == u64(0) }
main: (): i32 = 0
`
	path := filepath.Join(t.TempDir(), "borrows.oak")
	if err := os.WriteFile(path, []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	_, out := oak(t, "prove", "--cross", "go", path)
	if strings.Contains(out, "disagrees") {
		t.Fatalf("the lowerings or the rungs disagree:\n%s", out)
	}
	verdicts, rows := nanReachRows(out)
	if len(verdicts) != 7 {
		t.Fatalf("oak prove reported %d of 7 theorems:\n%s", len(verdicts), out)
	}
	for name, verdict := range verdicts {
		if verdict != "open" {
			t.Errorf("%s is %q, want open:\n%s", name, verdict, rows[name])
		}
	}
	for _, name := range []string{"view_narrow", "value_narrow"} {
		if !strings.Contains(rows[name], "the claim reads GA, computed at load from which NaN an operation yielded") {
			t.Errorf("%s does not name GA:\n%s", name, rows[name])
		}
	}
	for _, name := range []string{"written_narrow", "counter_narrow"} {
		if !strings.Contains(rows[name], "package state counter is not quantified by the finite decider") {
			t.Errorf("%s is open for another reason than unquantified package state:\n%s", name, rows[name])
		}
	}
}

// TestProveNaNDerivedGlobalIsNotProvedByLean: `--lean` defines GI as
// `(Float.ofBits 0 / Float.ofBits 0).toBits`, and Lean evaluates that
// with its own floats — bool_wide and bits_of_a_nan_wide below checked,
// and sign_narrow and sign_wide were held back only by an unrelated
// totality condition. A Lean proof over such a global is about Lean's NaN:
// the row stays open, and says so. The control is proved or decided as
// ever.
func TestProveNaNDerivedGlobalIsNotProvedByLean(t *testing.T) {
	if testing.Short() {
		t.Skip("runs Lean")
	}
	const src = `GI: u64 = u64_bits_f64(f64(0.0) / f64(0.0))
GB: Bool = (u64_bits_f64(f64(0.0) / f64(0.0)) >> u64(63)) == u64(0)
G2: u64 = GI + u64(1)
G: f64 = f64(0.0) / f64(0.0)
CI: u64 = u64(40) + u64(2)
read_gi: (): u64 = GI
sign_narrow: theorem (k: u8) { (GI >> u64(63)) == u64(0) }
sign_wide: theorem (x: u64) { (GI >> u64(63)) == u64(0) || x == u64(5) }
sign_set_wide: theorem (x: u64) { (GI >> u64(63)) == u64(1) || x == u64(5) }
bool_wide: theorem (x: u64) { GB || x == u64(5) }
bool_not_wide: theorem (x: u64) { !GB || x == u64(5) }
transitive_wide: theorem (x: u64) { (G2 & u64(1)) == u64(1) || x == u64(5) }
through_function_wide: theorem (x: u64) { (read_gi() & u64(0x8000000000000000)) == u64(0) || x == u64(5) }
float_global_wide: theorem (x: u64) { (u64_bits_f64(G) & u64(0x8000000000000000)) == u64(0) || x == u64(5) }
bits_of_a_nan_wide: theorem (x: u64) { (GI & u64(0x7ff0000000000000)) == u64(0x7ff0000000000000) || x == u64(5) }
control_wide: theorem (x: u64, y: u64) { CI + x + y == y + x + u64(42) }
main: (): i32 = 0
`
	dir := t.TempDir()
	path := filepath.Join(dir, "lean.oak")
	if err := os.WriteFile(path, []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	_, out := oak(t, "prove", "--solver", "go", "--timeout", "8m", "--lean", filepath.Join(dir, "lean.lean"), "--check", "--lean-binary", leanBinary(t), path)
	verdicts, rows := nanReachRows(out)
	if len(verdicts) != 10 {
		t.Fatalf("oak prove reported %d of 10 theorems:\n%s", len(verdicts), out)
	}
	for name, verdict := range verdicts {
		if name == "control_wide" {
			if verdict != "decided" && verdict != "proved" {
				t.Errorf("control_wide is %q, want decided or proved:\n%s", verdict, rows[name])
			}
			continue
		}
		if verdict != "open" {
			t.Errorf("%s is %q, want open: it names a global computed at load from an operation's NaN:\n%s", name, verdict, rows[name])
		}
	}
	// Lean did check these two: what keeps them open is the rule, not a
	// failed proof.
	for name, global := range map[string]string{"bool_wide": "GB", "bits_of_a_nan_wide": "GI"} {
		if want := "Lean checked the projection, but " + global + " is computed at load from an operation's NaN"; !strings.Contains(rows[name], want) {
			t.Errorf("%s is not held open by the rule for globals (%q):\n%s", name, want, rows[name])
		}
	}
}
