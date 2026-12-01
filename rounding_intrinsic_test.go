package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The rounding intrinsics floor, ceil, trunc, round (ties away from zero)
// and round_even (ties to even) are operation terms of the lowering written
// in Oak (docs/spec/20-types.md section 11.3.3; prove/solver/lower.oak
// FI_FLOOR through FI_ROUND_EVEN, bdd.oak FOP_FRINTM through FOP_FRINTN),
// folded to their IEEE value over known operands as sqrt is, with an
// operation's NaN for a NaN result. Both serializers refused them (reason
// 112), so --solver self left every theorem over one open. Go's decider
// takes them only through its interpreter, which decides a theorem it
// enumerates; the exhaustive rung written in Oak now does too. Each claim
// here has its false twin: each intrinsic at a tie or on a negative, the
// sign of a zero, a NaN, and two parameters' enumerations, the
// counterexample the same in every mode. On specification self leaves all
// eighteen open.
func TestOakFoldsTheRoundingIntrinsics(t *testing.T) {
	const source = `q: (x: u8): f64 = f64_round_u8(x) / 4.0
h: (x: u8): f32 = (f32_round_u8(x) - 128.0) / 2.0

fl: theorem () { u64_bits_f64(floor(2.5)) == u64_bits_f64(2.0) }
fl_f: theorem () { u64_bits_f64(floor(2.5)) == u64_bits_f64(3.0) }
ce: theorem () { u64_bits_f64(ceil(-2.5)) == u64_bits_f64(-2.0) }
ce_f: theorem () { u64_bits_f64(ceil(-2.5)) == u64_bits_f64(-3.0) }
tr: theorem () { u64_bits_f64(trunc(-2.7)) == u64_bits_f64(-2.0) }
tr_f: theorem () { u64_bits_f64(trunc(-2.7)) == u64_bits_f64(-3.0) }
ro: theorem () { u64_bits_f64(round(-2.5)) == u64_bits_f64(-3.0) }
ro_f: theorem () { u64_bits_f64(round(-2.5)) == u64_bits_f64(-2.0) }
re: theorem () { u64_bits_f64(round_even(2.5)) == u64_bits_f64(2.0) }
re_f: theorem () { u64_bits_f64(round_even(2.5)) == u64_bits_f64(3.0) }
negz: theorem () { u64_bits_f64(ceil(-0.5)) == u64(0x8000000000000000) }
negz_f: theorem () { u64_bits_f64(ceil(-0.5)) == u64(0) }
nan: theorem () { is_nan(floor(0.0 / 0.0)) }
nan_f: theorem () { !is_nan(floor(0.0 / 0.0)) }
quarter: theorem (x: u8) { floor(q(x)) == f64_round_u8(x / 4) }
quarter_f: theorem (x: u8) { ceil(q(x)) == f64_round_u8(x / 4) }
half32: theorem (x: u8) { round_even(h(x)) == round_even(h(x)) || is_nan(h(x)) }
half32_f: theorem (x: u8) { u32_bits_f32(round(h(x))) == u32_bits_f32(round_even(h(x))) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "rounding.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	stems := []string{"fl", "ce", "tr", "ro", "re", "negz", "nan", "quarter", "half32"}
	details := map[string]string{"quarter_f": "counterexample x = 1", "half32_f": "counterexample x = 3"}
	modes := [][]string{{"--solver", "self", "--cross", "none"}, nil, {"--solver", "go"}, {"--solver", "self", "--cross", "go"}}
	for _, mode := range modes {
		_, text := oak(t, append(append([]string{"prove"}, mode...), file)...)
		rows, lines := map[string]string{}, map[string]string{}
		for _, line := range strings.Split(text, "\n") {
			if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
				name := strings.TrimSuffix(fields[1], ":")
				rows[name], lines[name] = fields[0], line
			}
		}
		for _, stem := range stems {
			if rows[stem] != "decided" || rows[stem+"_f"] != "refuted" {
				t.Errorf("%v: want %s decided and %s_f refuted, got %q and %q", mode, stem, stem, rows[stem], rows[stem+"_f"])
			}
		}
		for name, detail := range details {
			if !strings.Contains(lines[name], detail) {
				t.Errorf("%v: %s: want %q, got %q", mode, name, detail, lines[name])
			}
		}
		if strings.Contains(text, "disagree") {
			t.Errorf("%v: a disagreement", mode)
		}
		if len(mode) == 4 && mode[3] == "go" && !strings.Contains(text, "the Go ladder agrees on 18 of 18 rows") {
			t.Errorf("%v: want the Go ladder to agree on every row", mode)
		}
		if t.Failed() {
			t.Fatalf("%v:\n%s", mode, text)
		}
	}
}
