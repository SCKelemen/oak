package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The saturating, trapping and checked products at 64 bits. Whether such
// a product overflows needs its high half, a 128-bit value no term
// models, so both lowerings refused them (reason 201; "its high half is
// not modeled at the bit level"), and only Go's interpreter decided a
// theorem over one, by enumerating it. The overflow now comes from the
// operands' 32-bit halves (prove/solver/lower.oak wide_product_overflow,
// asm/verify.go wideProductOverflow, in a theorem): each product of two
// halves is exact in 64 bits. The claims are the edges: a product of
// exactly 2^64, one just below it, a carry out of the middle halves, the
// signed minimum times one and minus one, the signed edges either side of
// zero, a trapping product that traps and one that does not, and the
// checked form either way. Each has its false twin where it is not a trap.
// On specification self leaves all eighteen open, and --solver go leaves
// the trap open.
func TestOakDecidesSixtyFourBitProducts(t *testing.T) {
	const source = `Overflow: type = | Overflow
Result[T, E]: type = Ok: T | Err: E

big: theorem () { u64_saturating_mul(u64(0x100000000), u64(0x100000000)) == u64(0xFFFFFFFFFFFFFFFF) }
big_f: theorem () { u64_saturating_mul(u64(0x100000000), u64(0x100000000)) == u64(0) }
fits: theorem () { u64_saturating_mul(u64(0xFFFFFFFF), u64(0x100000001)) == u64(0xFFFFFFFFFFFFFFFF) }
fits_f: theorem () { u64_saturating_mul(u64(0xFFFFFFFF), u64(0x100000001)) == u64(0xFFFFFFFFFFFFFFFE) }
carry: theorem () { u64_saturating_mul(u64(3), u64(0x5555555555555556)) == u64(0xFFFFFFFFFFFFFFFF) }
carry_f: theorem () { u64_saturating_mul(u64(3), u64(0x5555555555555556)) == u64(2) }
min_one: theorem () { i64_saturating_mul(i64_bits_u64(u64(0x8000000000000000)), i64(1)) == i64_bits_u64(u64(0x8000000000000000)) }
min_one_f: theorem () { i64_saturating_mul(i64_bits_u64(u64(0x8000000000000000)), i64(1)) == i64_bits_u64(u64(0x7FFFFFFFFFFFFFFF)) }
min_neg: theorem () { i64_saturating_mul(i64_bits_u64(u64(0x8000000000000000)), i64(-1)) == i64_bits_u64(u64(0x7FFFFFFFFFFFFFFF)) }
min_neg_f: theorem () { i64_saturating_mul(i64_bits_u64(u64(0x8000000000000000)), i64(-1)) == i64_bits_u64(u64(0x8000000000000000)) }
edge: theorem () { i64_saturating_mul(i64(4294967296), i64(2147483648)) == i64_bits_u64(u64(0x7FFFFFFFFFFFFFFF)) }
edge_f: theorem () { i64_saturating_mul(i64(4294967296), i64(2147483648)) == i64_bits_u64(u64(0x8000000000000000)) }
neg_edge: theorem () { i64_saturating_mul(i64(-4294967296), i64(2147483648)) == i64_bits_u64(u64(0x8000000000000000)) }
neg_edge_f: theorem () { i64_saturating_mul(i64(-4294967296), i64(2147483648)) == i64_bits_u64(u64(0x7FFFFFFFFFFFFFFF)) }
traps: theorem () { u64_trapping_mul(u64(0x200000000), u64(0x80000000)) == u64(0) }
wraps_ok: theorem () { u64_trapping_mul(u64(0x200000000), u64(0x7FFFFFFF)) == u64(0xFFFFFFFE00000000) }
checked_err: theorem () { (u64_checked_mul(u64(0x100000000), u64(0x100000000)) ? .Ok(v) => u32(1) | .Err(e) => u32(2)) == u32(2) }
checked_ok: theorem () { (u64_checked_mul(u64(0x100000000), u64(0xFFFFFFFF)) ? .Ok(v) => v | .Err(e) => u64(0)) == u64(0xFFFFFFFF00000000) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "products.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	pairs := []string{"big", "fits", "carry", "min_one", "min_neg", "edge", "neg_edge"}
	decided := []string{"wraps_ok", "checked_err", "checked_ok"}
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
		for _, stem := range pairs {
			if rows[stem] != "decided" || rows[stem+"_f"] != "refuted" {
				t.Errorf("%v: want %s decided and %s_f refuted, got %q and %q", mode, stem, stem, rows[stem], rows[stem+"_f"])
			}
		}
		for _, name := range decided {
			if rows[name] != "decided" {
				t.Errorf("%v: want %s decided, got %q", mode, name, rows[name])
			}
		}
		if rows["traps"] != "refuted" || !strings.Contains(lines["traps"], "the body traps") {
			t.Errorf("%v: want traps refuted by the trap, got %q", mode, lines["traps"])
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
