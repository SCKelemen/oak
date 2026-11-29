package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestProveWordLevel holds the word-level layer of the theorem decider
// (asm/wordlevel.go) to what its normal forms prove and no more. The bit
// level blasts a 64-bit product before comparing anything, so these were
// all open on an exceeded node budget, polynomial identities included
// (distributivity, a square, a cubic). The false neighbors (a wrap that
// differs, an operand swapped under subtraction, a square missing its
// middle term) must still be refuted by the bit level, never decided by
// the forms.
func TestProveWordLevel(t *testing.T) {
	dir := t.TempDir()
	src := "refl_mul: theorem (x: u64, y: u64) { x * y == x * y }\n" +
		"comm_mul: theorem (x: u64, y: u64) { x * y == y * x }\n" +
		"comm_sum: theorem (x: u64, y: u64, z: u64) { (x * y) + z == z + (x * y) }\n" +
		"six: theorem (a: u64, b: u64, c: u64, d: u64, e: u64, f: u64) { ((((a + b) + c) + d) + e) + f == a + (b + (c + (d + (e + f)))) }\n" +
		"bitwise: theorem (x: u64, y: u64) { (x & y) ^ (y | x) == (y | x) ^ (y & x) }\n" +
		"shift_scale: theorem (x: u64, y: u64) { (x * y) << u64(3) == (y * x) * u64(8) }\n" +
		"never_equal: theorem (x: u64, y: u64) { x * y + u64(1) != x * y }\n" +
		"sum_to: (x: u32): u32 {\n  acc: u32 = 0\n  i: u32 = 0\n  while i < u32(64) {\n    acc = acc + x\n    i = i + u32(1)\n  }\n  acc\n}\n" +
		"loop64: theorem (x: u32) { sum_to(x) == x * u32(64) }\n" +
		"distrib: theorem (x: u64, y: u64, z: u64) { (x + y) * z == x * z + y * z }\n" +
		"square: theorem (x: u64) { (x + u64(1)) * (x + u64(1)) == x * x + u64(2) * x + u64(1) }\n" +
		"cube: theorem (x: u32) { (x - u32(1)) * (x * x + x + u32(1)) == x * x * x - u32(1) }\n" +
		"not_square: theorem (x: u64) { (x + u64(1)) * (x + u64(1)) == x * x + u64(1) }\n" +
		"sub_swapped: theorem (x: u64, y: u64) { x * y - x == x - x * y }\n" +
		"wrap_differs: theorem (x: u32) { u64(x + u32(1)) == u64(x) + u64(1) }\n" +
		"main: (): i32 = 0\n"
	path := filepath.Join(dir, "word.oak")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", path)
	if code != 1 {
		t.Fatalf("exit %d, want 1 (three refuted theorems):\n%s", code, out)
	}
	for _, name := range []string{"refl_mul", "comm_mul", "comm_sum", "six", "bitwise", "shift_scale", "never_equal", "loop64", "distrib", "square", "cube"} {
		if !strings.Contains(out, "decided   "+name+": by word-level normalization") {
			t.Errorf("%s is not decided word-level:\n%s", name, out)
		}
	}
	for _, name := range []string{"sub_swapped", "wrap_differs", "not_square"} {
		if !strings.Contains(out, "refuted   "+name+":") {
			t.Errorf("%s must be refuted, not decided:\n%s", name, out)
		}
	}
}
