package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The word-level rung written in Oak folds an IEEE comparison of two
// constants (prove/solver/word.oak wl_cmp_form, as the evaluator compares:
// lower.oak fold_float_cmp), so a test vector over a float conversion, its
// trap two comparisons, decides there as in the Go rung; it left the
// comparison an atom, and the diagrams, where the conversion is an
// uninterpreted operation, exceeded their budget. A NaN is unordered and
// unequal to itself whatever its pattern, and -0.0 equals 0.0: the false
// claims here are never decided, the true ones are.
func TestOakWordLevelRungFoldsFloatComparisons(t *testing.T) {
	const source = `trunc_in_range: theorem (x: u32) { !(x == u32(0x42fc0000)) || u32_trunc_f32(f32_bits_u32(x)) == u32(126) }
below: theorem (x: u32) { !(x == u32(0x42fc0000)) || f32_bits_u32(x) < 200.0 }
nan_not_below: theorem (x: u32) { !(x == u32(0x7fc00000)) || !(f32_bits_u32(x) < 1.0) }
nan_unequal: theorem (x: u32) { !(x == u32(0x7fc00000)) || f32_bits_u32(x) != f32_bits_u32(x) }
nan_equal: theorem (x: u32) { !(x == u32(0x7fc00000)) || f32_bits_u32(x) == f32_bits_u32(x) }
signaling_unordered: theorem (x: u32) { !(x == u32(0x7f800001)) || !(f32_bits_u32(x) >= f32_bits_u32(x)) }
signaling_ordered: theorem (x: u32) { !(x == u32(0x7f800001)) || f32_bits_u32(x) <= f32_bits_u32(x) }
negative_zero_equal: theorem (x: u32) { !(x == u32(0x80000000)) || f32_bits_u32(x) == 0.0 }
negative_zero_below: theorem (x: u32) { !(x == u32(0x80000000)) || f32_bits_u32(x) < 0.0 }
nan64_unequal: theorem (x: u64) { !(x == u64(0xfff8000000000001)) || !(f64_bits_u64(x) == f64_bits_u64(x)) }
nan64_above: theorem (x: u64) { !(x == u64(0xfff8000000000001)) || f64_bits_u64(x) > -1.0 }
trunc64_traps: theorem (x: u64) { !(x == u64(0x41f0000000000000)) || u32_trunc_f64(f64_bits_u64(x)) == u32(0) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "compare.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	_, text := oak(t, "prove", "--solver", "self", "--cross", "go", file)
	rows := map[string]string{}
	for _, line := range strings.Split(text, "\n") {
		if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
			rows[strings.TrimSuffix(fields[1], ":")] = line
		}
	}
	for name, want := range map[string]string{
		"trunc_in_range": "decided   trunc_in_range: by word-level normalization", "below": "decided   below: by word-level normalization",
		"nan_not_below": "decided", "nan_unequal": "decided", "nan_equal": "refuted", "signaling_unordered": "decided",
		"signaling_ordered": "refuted", "negative_zero_equal": "decided", "negative_zero_below": "refuted",
		// The shell's bit level reads a trap's assignment as a counterexample;
		// the Go ladder says the body traps there.
		"nan64_unequal": "decided", "nan64_above": "refuted", "trunc64_traps": "refuted",
	} {
		if !strings.HasPrefix(rows[name], want) {
			t.Errorf("want %q, got %q", want, rows[name])
		}
	}
	if !strings.Contains(text, "the Go ladder agrees on 12 of 12 rows") {
		t.Errorf("the Go ladder does not agree on every row")
	}
	if t.Failed() {
		t.Fatalf("the output:\n%s", text)
	}
}
