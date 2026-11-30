package main

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// Lean checks a projection with Lean's own floats, whose NaN for an
// operation is one implementation's (docs/spec/20-types.md section
// 11.3.3). `(u64_bits_f64(0.0 / 0.0) >> 63) == 0` checked in Lean and came
// back "proved by Lean, from the projection": a claim about which NaN
// 0.0 / 0.0 is. Until the projection gives each application's NaN a free
// value, a row Lean upgrades is held back when the code the theorem
// reaches holds both a use that can mint a NaN and a use that can read
// which NaN an operand is (prove/lean_nan.go; docs/spec/
// 125-verification.md section 3).

// leanWithFloatLibrary is leanBinary with the Oak Lean library on Lean's
// path: a projection that uses floats imports Oak.FloatOps. It builds the
// module as the other Lean tests do, or skips without lake.
func leanWithFloatLibrary(t *testing.T) string {
	t.Helper()
	lean := leanBinary(t)
	lake, err := exec.LookPath("lake")
	if err != nil {
		home, _ := os.UserHomeDir()
		lake = filepath.Join(home, ".elan", "bin", "lake")
		if _, err := os.Stat(lake); err != nil {
			t.Skip("lake not found (PATH or ~/.elan/bin)")
		}
	}
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Minute)
	defer cancel()
	cmd := exec.CommandContext(ctx, lake, "build", "Oak.FloatOps")
	cmd.Dir = filepath.Join("spec", "lean")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("lake build Oak.FloatOps: %v\n%s", err, out)
	}
	library, err := filepath.Abs(filepath.Join("spec", "lean", ".lake", "build", "lib", "lean"))
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("LEAN_PATH", library+string(os.PathListSeparator)+os.Getenv("LEAN_PATH"))
	return lean
}

func TestLeanDoesNotProveWhichNaN(t *testing.T) {
	if testing.Short() {
		t.Skip("runs Lean")
	}
	const src = `R: type = struct { x: f64, n: u8 }
mk: (x: f64): R {
  r: R
  r.x = x
  r.n = u8(1)
  r
}
nan: (): f64 = f64(0.0) / f64(0.0)
nan_bits: (): u64 = u64_bits_f64(f64(0.0) / f64(0.0))
sign_of: (x: f64): u64 = u64_bits_f64(x) >> u64(63)
first: (x: f64): f64 {
  a: [2]f64 = [2]f64{x, 1.0}
  a[0]
}

// Each reads which NaN 0.0 / 0.0 is. Lean checked the first six.
inline: theorem (x: u64) { (u64_bits_f64(f64(0.0) / f64(0.0)) >> u64(63)) == u64(0) || x == u64(5) }
through_function: theorem (x: u64) { (nan_bits() >> u64(63)) == u64(0) || x == u64(5) }
record_field: theorem (x: u64) { (u64_bits_f64(mk(f64(0.0) / f64(0.0)).x) & u64(0x8000000000000000)) == u64(0) || x == u64(5) }
array_element: theorem (x: u64) { (u64_bits_f64(first(f64(0.0) / f64(0.0))) & u64(0x8000000000000000)) == u64(0) || x == u64(5) }
copysign_source: theorem (x: u64) { copysign(f64(1.0), f64(0.0) / f64(0.0)) == f64(1.0) || x == u64(5) }
split_functions: theorem (x: u64) { sign_of(nan()) == u64(0) || x == u64(5) }
width_conversion: theorem (x: u64) { (u32_bits_f32(f32_round_f64(f64(0.0) / f64(0.0))) & u32(0x80000000)) == u32(0) || x == u64(5) }
total_order_of: theorem (x: u64) { total_order(f64(1.0), f64(0.0) / f64(0.0)) || x == u64(5) }
min_num_bits: theorem (x: u64) { (u64_bits_f64(min_num(f64(0.0) / f64(0.0), f64(0.0) / f64(0.0))) & u64(0x8000000000000000)) == u64(0) || x == u64(5) }

// Controls Lean proves and the ladder does not, which the guard leaves
// alone: no floats; the bits of a parameter with no operation that makes
// a NaN; a NaN made and only allowlisted uses of it.
float_free: theorem (a: u32, b: u32) { !(a < b) || a + (b - a) / u32(3) < b }
bits_of_a_parameter: theorem (x: f64, a: u32, b: u32) { u64_bits_f64(x) == u64_bits_f64(x) && (!(a < b) || a + (b - a) / u32(3) < b) }
allowlisted: theorem (x: u64) { is_nan(f64(0.0) / f64(0.0)) && !(f64(0.0) / f64(0.0) == f64(0.0) / f64(0.0)) && is_nan(sqrt(f64(0.0) / f64(0.0)) + 1.0) || x == u64(5) }
allowlisted_parameter: theorem (x: f64, a: u32, b: u32) { (is_nan(x + 1.0) == is_nan(x) || is_nan(x * 2.0)) || (!(a < b) || a + (b - a) / u32(3) < b) }
main: (): i32 = 0
`
	dir := t.TempDir()
	path := filepath.Join(dir, "nan.oak")
	if err := os.WriteFile(path, []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	lean := leanWithFloatLibrary(t)
	_, out := oak(t, "prove", "--solver", "go", "--timeout", "8m", "--lean", filepath.Join(dir, "nan.lean"), "--check", "--lean-binary", lean, path)
	verdicts, rows := nanReachRows(out)
	if len(verdicts) != 13 {
		t.Fatalf("oak prove reported %d of 13 theorems:\n%s", len(verdicts), out)
	}
	if strings.Contains(out, "unknown module prefix") {
		t.Fatalf("Lean did not find the Oak library:\n%s", out)
	}
	// Lean checks these; the guard is what keeps them open.
	const held = "Lean checked the projection, but the claim can read which NaN `(f64(0.0) / f64(0.0))` yields"
	for _, name := range []string{"inline", "through_function", "record_field", "array_element", "copysign_source", "split_functions"} {
		if verdicts[name] != "open" || !strings.Contains(rows[name], held) {
			t.Errorf("%s is %q, want open and held by the guard (%q):\n%s", name, verdicts[name], held, rows[name])
		}
	}
	// Lean does not prove these today (the last is outside the projected
	// subset); whatever it comes to prove, they are not proved.
	for _, name := range []string{"width_conversion", "total_order_of", "min_num_bits"} {
		if verdicts[name] != "open" {
			t.Errorf("%s is %q, want open: it reads which NaN an operation yields:\n%s", name, verdicts[name], rows[name])
		}
	}
	for _, name := range []string{"float_free", "bits_of_a_parameter", "allowlisted", "allowlisted_parameter"} {
		if verdicts[name] != "proved" {
			t.Errorf("%s is %q, want proved by Lean: the code it reaches cannot read which NaN an operation yields:\n%s", name, verdicts[name], rows[name])
		}
	}
}
