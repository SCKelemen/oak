package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// An integer rounds once to f32 in every evaluation the prover makes
// (docs/spec/20-types.md section 11): the interpreter (the exhaustive rung),
// the Go lowering's and the Oak lowering's folds of a conversion over
// constant operands (asm/floats_ops.go floatEval, prove/solver/lower.oak
// float_eval), and the word-level rung's substitution of a guard's
// equality. Each rounded a 64-bit integer through float64, twice, so
// `twice_vector` below, false of the compiled program (which computes
// 0x5f000001), was decided by word-level normalization.
func TestProveRoundsAnIntegerToF32Once(t *testing.T) {
	const source = `once: theorem () { u32_bits_f32(f32_round_u64(u64(0x8000008000000001))) == u32(0x5f000001) }
twice: theorem () { u32_bits_f32(f32_round_u64(u64(0x8000008000000001))) == u32(0x5f000000) }
signed_once: theorem () { u32_bits_f32(f32_round_i64(i64(-4611686293305294849))) == u32(0xde800001) }
once_vector: theorem (x: u64) { x != u64(0x8000008000000001) || u32_bits_f32(f32_round_u64(x)) == u32(0x5f000001) }
twice_vector: theorem (x: u64) { x != u64(0x8000008000000001) || u32_bits_f32(f32_round_u64(x)) == u32(0x5f000000) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "rounding.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, mode := range [][]string{nil, {"--solver", "go"}, {"--solver", "self", "--cross", "none"}} {
		args := append(append([]string{"prove"}, mode...), file)
		_, text := oak(t, args...)
		rows := map[string]string{}
		for _, line := range strings.Split(text, "\n") {
			fields := strings.Fields(line)
			if len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
				rows[strings.TrimSuffix(fields[1], ":")] = fields[0]
			}
		}
		for name, want := range map[string]string{"once": "decided", "twice": "refuted", "signed_once": "decided"} {
			if rows[name] != want {
				t.Fatalf("%v: want %s %s in:\n%s", mode, name, want, text)
			}
		}
		if rows["twice_vector"] == "decided" || rows["twice_vector"] == "" {
			t.Fatalf("%v: twice_vector is false of the program and must not be decided:\n%s", mode, text)
		}
		if mode != nil && mode[1] == "go" && (rows["once_vector"] != "decided" || rows["twice_vector"] != "refuted") {
			t.Fatalf("%v: want once_vector decided and twice_vector refuted:\n%s", mode, text)
		}
		// The word-level rung written in Oak substitutes the guard's
		// equality and folds the conversion (prove/solver/word.oak).
		if mode != nil && mode[1] == "self" && !strings.Contains(text, "decided   once_vector: by word-level normalization") {
			t.Fatalf("%v: want once_vector decided by word-level normalization:\n%s", mode, text)
		}
	}
}
