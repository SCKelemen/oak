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

// TestProveWordLevelDivisionBitwiseAndHypotheses exercises 64-bit division,
// remainder, associative/commutative bitwise identities, and constant-pinned
// arithmetic hypotheses end to end through `oak prove` (both the default Oak
// path and `--solver go`), verifying zero-BDD word-level discharge.
func TestProveWordLevelDivisionBitwiseAndHypotheses(t *testing.T) {
	dir := t.TempDir()
	const src = `
u64_divmod: theorem (x: u64, y: u64) { y == u64(0) || (x / y) * y + (x % y) == x }
i64_divmod: theorem (x: i64, y: i64) { y == i64(0) || (x / y) * y + (x % y) == x }
i64_divmod_min: theorem (x: i64, y: i64) {
  y == i64(0) || (x == (i64(-9223372036854775807) - i64(1)) && y == i64(-1)) || (x / y) * y + (x % y) == x
}
u64_div_le: theorem (x: u64, y: u64) { y == u64(0) || x / y <= x }
u64_rem_lt: theorem (x: u64, y: u64) { y == u64(0) || x % y < y }
u64_diff_sq: theorem (x: u64, y: u64) { (x + y) * (x - y) == x * x - y * y }
u64_xor_assoc: theorem (x: u64, y: u64, z: u64) { (x ^ y) ^ z == x ^ (y ^ z) }
u64_and_assoc: theorem (x: u64, y: u64, z: u64) { (x & y) & z == x & (y & z) }
u64_or_assoc: theorem (x: u64, y: u64, z: u64) { (x | y) | z == x | (y | z) }
u64_xor_cancel: theorem (x: u64, y: u64) { (x ^ y) ^ y == x }
u64_absorb: theorem (x: u64, y: u64) { x & (x | y) == x }
pin_u32_mul: theorem (x: u32, y: u32) { x == u32(7) && y == u32(9) ? x * y == u32(63) | true }
pin_u32_div: theorem (x: u32, y: u32) { x != u32(7) || y != u32(9) || x / y == u32(0) }
pin_u64_mul: theorem (x: u64, y: u64) { x != u64(1000003) || y != u64(999983) || x * y == u64(999985999949) }
pin_u64_rem: theorem (x: u64, y: u64) { x == u64(1000000007) && y == u64(97) ? x % y == u64(41) | true }
pin_i64_div: theorem (x: i64, y: i64) { x == i64(-7) && y == i64(2) ? x / y == i64(-3) && x % y == i64(-1) | true }
main: (): i32 = 0
`
	path := filepath.Join(dir, "word_div_bit_hyp.oak")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	wantNames := []string{
		"u64_divmod", "i64_divmod", "i64_divmod_min", "u64_div_le", "u64_rem_lt",
		"u64_diff_sq", "u64_xor_assoc", "u64_and_assoc", "u64_or_assoc", "u64_xor_cancel", "u64_absorb",
		"pin_u32_mul", "pin_u32_div", "pin_u64_mul", "pin_u64_rem", "pin_i64_div",
	}
	for _, args := range [][]string{
		{"prove", path},
		{"prove", "--solver", "go", path},
	} {
		code, out := oak(t, args...)
		if code != 0 {
			t.Fatalf("%v: exit %d, want 0:\n%s", args, code, out)
		}
		for _, name := range wantNames {
			if !strings.Contains(out, "decided   "+name+": by word-level normalization") {
				t.Errorf("%v: %s not decided word-level:\n%s", args, name, out)
			}
		}
	}
}

// TestProveSoundnessWordLevelAndHypotheses verifies that trapping and false
// theorems — including unguarded division/remainder, traps inside hypotheses,
// constant-pinned wrong/trapping claims, truncated parameter hypotheses,
// shift-count traps, and signed/unsigned confusion — are always refuted and
// never falsely decided under both default and Go solvers.
func TestProveSoundnessWordLevelAndHypotheses(t *testing.T) {
	dir := t.TempDir()
	const src = `
trap_div_le: theorem (x: u64, y: u64) { x / y <= x }
trap_rem_lt: theorem (x: u64, y: u64) { x % y < y }
trap_divmod: theorem (x: u64, y: u64) { (x / y) * y + (x % y) == x }
trap_i64_divmod: theorem (x: i64, y: i64) { (x / y) * y + (x % y) == x }
trap_in_hyp: theorem (x: u32, y: u32) { x / y == u32(0) && y == u32(9) ? true | true }
trap_pin_div0: theorem (x: u32, y: u32) { x != u32(7) || y != u32(0) || x / y == u32(0) }
trap_shift: theorem (x: u64, n: u64) { (x >> n) <= x }
trap_shift_off1: theorem (x: u64, n: u64) { n > u64(64) || (x >> n) <= x }
false_pin_mul: theorem (x: u32, y: u32) { x != u32(7) || y != u32(9) || x * y == u32(64) }
false_pin_mul_ite: theorem (x: u32, y: u32) { x == u32(7) && y == u32(9) ? x * y == u32(64) | true }
false_pin_div: theorem (x: u64, y: u64) { x != u64(7) || y != u64(9) || x / y == u64(1) }
false_trunc_hyp: theorem (x: u64) { u32_trunc_u64(x) != u32(7) || x == u64(7) }
false_signed_div_le: theorem (x: i64, y: i64) { y == i64(0) || x / y <= x }
false_signed_rem_lt: theorem (x: i64, y: i64) { y == i64(0) || x % y < y }
false_strict_div: theorem (x: u64, y: u64) { y == u64(0) || x / y < x }
false_bit_and_xor: theorem (x: u64, y: u64) { x & (x ^ y) == x }
main: (): i32 = 0
`
	path := filepath.Join(dir, "soundness.oak")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	names := []string{
		"trap_div_le", "trap_rem_lt", "trap_divmod", "trap_i64_divmod",
		"trap_in_hyp", "trap_pin_div0", "trap_shift", "trap_shift_off1",
		"false_pin_mul", "false_pin_mul_ite", "false_pin_div", "false_trunc_hyp",
		"false_signed_div_le", "false_signed_rem_lt", "false_strict_div", "false_bit_and_xor",
	}
	for _, args := range [][]string{
		{"prove", path},
		{"prove", "--solver", "go", path},
	} {
		code, out := oak(t, args...)
		if code != 1 {
			t.Fatalf("%v: exit %d, want 1:\n%s", args, code, out)
		}
		if strings.Contains(out, "decided   ") {
			t.Fatalf("%v: SOUNDNESS VIOLATION (a false or trapping theorem was decided):\n%s", args, out)
		}
		for _, name := range names {
			if !strings.Contains(out, "refuted   "+name+":") {
				t.Errorf("%v: %s must be refuted:\n%s", args, name, out)
			}
		}
	}
}
