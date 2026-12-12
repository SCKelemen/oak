package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestProveConstantShiftCountTraps checks the bit-level obligation for a
// shift whose count reaches the width at run time: Oak traps there
// (docs/spec/10-syntax.md section 3b), and every compiled lane does. A
// constant count is refused by the checker (OAK-T1503), so the count is
// derived at run time (`v - v + u32(32)`, which is 32 for every v); neither
// the Go lowering nor its Oak twin recorded the trap under the theorem
// decider, so `unchanged` was decided for every input. Likewise
// `i32_trunc_f64` traps on NaN and outside the target's range on every
// lane, and the bit level modeled only fcvtzs's value, so `total` was
// decided (review: redteam-arith-types finding 7).
func TestProveConstantTraps(t *testing.T) {
	dir := t.TempDir()
	src := "shr: (v: u32): u32 = v >> (v - v + u32(32))\n" +
		"unchanged: theorem (v: u32) { shr(v) == v }\n" +
		"shr_ok: (v: u32): u32 = v >> (8 + 8)\n" +
		"halves: theorem (v: u32) { shr_ok(v) <= v }\n" +
		"cut: (x: f64): i32 = i32_trunc_f64(x)\n" +
		"total: theorem (x: f64) { cut(x) == cut(x) }\n" +
		"guarded: theorem (x: f64) { !(x > 0.5 && x < 100.0) || cut(x) == cut(x) }\n" +
		"main: (): i32 = 0\n"
	path := filepath.Join(dir, "shift.oak")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, args := range [][]string{
		{"prove", path},
		{"prove", "--cross", "none", path},
		{"prove", "--solver", "self", "--cross", "none", path},
	} {
		code, out := oak(t, args...)
		if code != 1 {
			t.Fatalf("%v: exit %d, want 1:\n%s", args, code, out)
		}
		for _, want := range []string{"refuted   unchanged: the body traps", "decided   halves:", "refuted   total: the body traps", "decided   guarded:"} {
			if !strings.Contains(out, want) {
				t.Errorf("%v: output lacks %q:\n%s", args, want, out)
			}
		}
	}
}
