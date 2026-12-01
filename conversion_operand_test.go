package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A named conversion's operand is read at its own type. An integer literal
// that `{f32|f64}_round_{int}` turns into a float is of the named integer
// type, as the checker types it (and as asm/floats_lowering.go
// floatConversionTrapping reads it since #1256); alone it had no width in
// the Oak lowering (reason 47). A float operand whose node has a float type
// is at that type: float_shape stops at a literal, so `255.0 * x` or
// `16777217.0 + x` looked like a literal (reason 46). Both serializers now
// wrap such an integer literal in the named type's conversion
// (prove/solver/syntax.oak, asm/syntax.go), and the lowering reads a
// float operand's node type first (lower.oak step_float_conv). The model
// differential's bodies refused 1,008 and 360 rows so.
func TestOakReadsAConversionOperandsOwnType(t *testing.T) {
	const source = `lit_round: theorem () { u64_bits_f64(f64_round_i8(5)) == u64(0x4014000000000000) }
lit_round_f: theorem () { u64_bits_f64(f64_round_i8(5)) == u64(0x4014000000000001) }
neg_round: theorem () { u64_bits_f64(f64_round_i64(-3)) == u64(0xc008000000000000) }
neg_round_f: theorem () { u64_bits_f64(f64_round_i64(-3)) == u64(0xc008000000000001) }
u_round: theorem () { u32_bits_f32(f32_round_u64(2)) == u32(0x40000000) }
u_round_f: theorem () { u32_bits_f32(f32_round_u64(2)) == u32(0x40000001) }
sum_trunc: theorem (a: u32) { a != u32(7) || i32_saturating_f64(16777217.0 + f64_round_u32(a)) == i32(16777224) }
sum_trunc_f: theorem (a: u32) { a != u32(7) || i32_saturating_f64(16777217.0 + f64_round_u32(a)) == i32(16777223) }
scaled: theorem (a: u32) { a != u32(3) || u32_saturating_f32(255.0 * f32_round_u32(a)) == u32(765) }
scaled_f: theorem (a: u32) { a != u32(3) || u32_saturating_f32(255.0 * f32_round_u32(a)) == u32(764) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "operands.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, mode := range [][]string{{"--solver", "self", "--cross", "none"}, nil, {"--solver", "go"}} {
		_, text := oak(t, append(append([]string{"prove"}, mode...), file)...)
		rows := map[string]string{}
		for _, line := range strings.Split(text, "\n") {
			if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
				rows[strings.TrimSuffix(fields[1], ":")] = fields[0]
			}
		}
		self := mode != nil && mode[1] == "self"
		for _, stem := range []string{"lit_round", "neg_round", "u_round", "sum_trunc", "scaled"} {
			if rows[stem] != "decided" {
				t.Errorf("%v: want %s decided, got %q", mode, stem, rows[stem])
			}
			// Self's word-level rung decides but never refutes, and its
			// diagrams take the float operations as uninterpreted: a false
			// twin over a parameter may stay open there, never decided.
			if got := rows[stem+"_f"]; got != "refuted" && !(self && got == "open") {
				t.Errorf("%v: want %s_f refuted, got %q", mode, stem, got)
			}
		}
		if strings.Contains(text, "disagree") {
			t.Errorf("%v: a disagreement", mode)
		}
		if t.Failed() {
			t.Fatalf("%v:\n%s", mode, text)
		}
	}
}
