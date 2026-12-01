package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The context a conversion's operand, and a conditional with none, are
// typed in. A named conversion `{T}_{row}_{S}` checks its argument against
// S (docs/spec/20-types.md section 11.3.4), so a conditional under it, or
// under a negation there, is at S: `u16_trunc_u32(-(a ? b | b))` over a u8
// negates at u32. And a conditional of float literals with no context is
// an f64, as a literal with no context at all is (section 11.3.2): beside
// an f32 in `min`, or on the left of a comparison, it widens the f32. The
// serializer written in Oak (prove/solver/syntax.oak) pushed a conversion's
// operand with no context and left such a conditional untyped, so it took
// the narrower width. On specification `--solver self` decides each `_f`
// claim here, the value at the narrower width or an f32's pattern read as
// an f64, and refutes each true one; the default mode leaves both open on
// the disagreement with the Go interpreter, and `--solver go` gets them
// right. The model differential's dump found the first three bodies.
func TestOakTypesAnOperandByItsContext(t *testing.T) {
	const source = `trunc_neg: (a: Bool, b: u8): u16 = u16_trunc_u32((-(a ? b | b)))
round_neg: (a: Bool, b: i8): f32 = f32_round_i64((-(a ? b | b)))
clamp_neg: (a: Bool, b: u8): u8 = u8_saturating_u16(-(a ? b | b))
min_lit: (a: Bool, b: f32): f64 = min(b, (a ? 0.1 | 2.5))
left_cmp: (a: Bool, x: f32): Bool = (a ? 0.1 | 2.5) < x

trunc_at_u32: theorem () { trunc_neg(false, u8(1)) == u16(65535) }
trunc_at_u32_f: theorem () { trunc_neg(false, u8(1)) == u16(255) }
round_at_i64: theorem () { u32_bits_f32(round_neg(false, i8_bits_u8(u8(128)))) == u32_bits_f32(128.0) }
round_at_i64_f: theorem () { u32_bits_f32(round_neg(false, i8_bits_u8(u8(128)))) == u32_bits_f32(-128.0) }
clamp_at_u16: theorem () { clamp_neg(true, u8(2)) == u8(255) }
clamp_at_u16_f: theorem () { clamp_neg(true, u8(2)) == u8(254) }
min_at_f64: theorem () { u64_bits_f64(min_lit(true, f32_bits_u32(u32(0x3f800000)))) == u64_bits_f64(0.1) }
min_at_f64_f: theorem () { u64_bits_f64(min_lit(true, f32_bits_u32(u32(0x3f800000)))) == u64_bits_f64(f64(f32_round_f64(0.1))) }
min_sign: theorem () { u64_bits_f64(min_lit(false, f32_bits_u32(u32(0x80000000)))) == u64(0x8000000000000000) }
min_sign_f: theorem () { u64_bits_f64(min_lit(false, f32_bits_u32(u32(0x80000000)))) == u64(0x80000000) }
cmp_at_f64: theorem () { left_cmp(true, f32_round_f64(0.1)) }
cmp_at_f64_f: theorem () { !left_cmp(true, f32_round_f64(0.1)) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "context.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	stems := []string{"trunc_at_u32", "round_at_i64", "clamp_at_u16", "min_at_f64", "min_sign", "cmp_at_f64"}
	modes := [][]string{{"--solver", "self", "--cross", "none"}, nil, {"--solver", "go"}, {"--solver", "self", "--cross", "go"}}
	for _, mode := range modes {
		_, text := oak(t, append(append([]string{"prove"}, mode...), file)...)
		rows := map[string]string{}
		for _, line := range strings.Split(text, "\n") {
			if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
				rows[strings.TrimSuffix(fields[1], ":")] = fields[0]
			}
		}
		for _, stem := range stems {
			if rows[stem] != "decided" {
				t.Errorf("%v: want %s decided, got %q", mode, stem, rows[stem])
			}
			if rows[stem+"_f"] != "refuted" {
				t.Errorf("%v: want %s_f refuted, got %q", mode, stem, rows[stem+"_f"])
			}
		}
		if strings.Contains(text, "disagree") {
			t.Errorf("%v: a disagreement", mode)
		}
		if len(mode) == 4 && mode[3] == "go" && !strings.Contains(text, "the Go ladder agrees on 12 of 12 rows") {
			t.Errorf("%v: want the Go ladder to agree on every row", mode)
		}
		if t.Failed() {
			t.Fatalf("%v:\n%s", mode, text)
		}
	}
}
