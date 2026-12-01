package main

import (
	"fmt"
	"math"
	"math/rand"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

// The lexer written in Oak reads every decimal literal exactly, rounded
// once to each format, ties to even (docs/spec/20-types.md section
// 11.3.2), as Go's strconv.ParseFloat reads it for the checker
// (typechecker.FloatLiteralValue) and the Go serializer. It took only the
// fast path, a mantissa below 2^53 scaled by an exact power of ten
// (prove/solver/tree.oak decimal_float_value), and declined the rest
// (reason 280): `1.0e30`, `1.0e-40`, a literal of more than 15 digits.
// Those literals now go through an exact conversion (decimal_float_big).
// A declined literal skipped its function, so every theorem calling the
// function was a call to an unknown name (reasons 113 and 114).
//
// Each literal here is claimed in f64 and, where it fits, in f32, at the
// patterns Go reads, each with its false twin. The literals are the hard
// cases of decimal conversion: halves between two floats on either side,
// the subnormal and overflow edges, f32 values whose f64 lands on an f32
// tie, physical constants, and random literals of up to 40 digits with
// exponents from -350 to 350. On specification the file is refused.
func TestOakLexerReadsEveryDecimalExactly(t *testing.T) {
	lits := []string{
		"1.0e30", "1.0e-40", "1.0000000596046448", "1.000000059604644775390625",
		"1.0000000596046447", "4.9e-324", "2.4703282292062327e-324", "2.4703282292062328e-324",
		"1.7976931348623157e308", "1.7976931348623158e308", "2.2250738585072014e-308",
		"2.2250738585072011e-308", "3.4028234663852886e38", "3.4028235677973366e38",
		"1.401298464324817e-45", "7.006492321624085e-46", "7.006492321624086e-46",
		"1.1754943508222875e-38", "0.1", "0.30000000000000004", "123456789012345678901234567890.0",
		"9007199254740993.0", "9007199254740993.0000000000000000001", "8.46465253829956",
		"1e23", "1e22", "5e-324", "1e-320", "0.000000000000000000000000000001",
		"6.02214076e23", "1.602176634e-19", "6.62607015e-34", "1e308", "1e-300", "1e-400",
		"1_000.000_1e1_0",
	}
	r := rand.New(rand.NewSource(20261201))
	for range 120 {
		var b strings.Builder
		b.WriteByte(byte('1' + r.Intn(9)))
		for range r.Intn(40) {
			b.WriteByte(byte('0' + r.Intn(10)))
		}
		digits := b.String()
		point := r.Intn(len(digits) + 1)
		text := digits[:point] + "." + digits[point:]
		if point == 0 {
			text = "0" + text
		}
		if point == len(digits) {
			text += "0"
		}
		lits = append(lits, text+"e"+strconv.Itoa(r.Intn(700)-350))
	}
	var src strings.Builder
	want := map[string]string{}
	for i, text := range lits {
		v64, ok64 := literalBits(text, 64)
		if !ok64 {
			continue
		}
		claim := func(name, body string, bits uint64, hex string) {
			fmt.Fprintf(&src, "%s: theorem () { %s == %s }\n", name, body, fmt.Sprintf(hex, bits))
			fmt.Fprintf(&src, "%s_f: theorem () { %s == %s }\n", name, body, fmt.Sprintf(hex, bits^1))
			want[name], want[name+"_f"] = "decided", "refuted"
		}
		claim(fmt.Sprintf("d%d_64", i), fmt.Sprintf("u64_bits_f64(%s)", text), v64, "u64(0x%016x)")
		if v32, ok32 := literalBits(text, 32); ok32 {
			claim(fmt.Sprintf("d%d_32", i), fmt.Sprintf("u32_bits_f32(f32(%s))", text), v32, "u32(0x%08x)")
		}
	}
	src.WriteString("\nmain: (): i32 = 0\n")
	file := filepath.Join(t.TempDir(), "decimals.oak")
	if err := os.WriteFile(file, []byte(src.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	_, text := oak(t, "prove", "--solver", "self", "--cross", "none", file)
	rows := map[string]string{}
	for _, line := range strings.Split(text, "\n") {
		if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
			rows[strings.TrimSuffix(fields[1], ":")] = line
		}
	}
	bad := 0
	for name, status := range want {
		if !strings.HasPrefix(rows[name], status+" ") {
			bad++
			if bad <= 20 {
				t.Errorf("want %s %s, got %q", name, status, rows[name])
			}
		}
	}
	if bad > 0 {
		t.Fatalf("%d of %d rows", bad, len(want))
	}
}

// literalBits is the pattern Go reads a float literal as, in a format of
// the given width, and whether it fits (typechecker.FloatLiteralValue).
func literalBits(text string, width int) (uint64, bool) {
	value, err := strconv.ParseFloat(strings.ReplaceAll(text, "_", ""), width)
	if (err != nil && !strings.Contains(err.Error(), "out of range")) || math.IsInf(value, 0) {
		return 0, false
	}
	if width == 32 {
		return uint64(math.Float32bits(float32(value))), true
	}
	return math.Float64bits(value), true
}

// A float literal a named row converts from a float is of the row's source
// format, as the checker types the argument (docs/spec/20-types.md section
// 11.3.4): `f32_round_f64(1.0000000596046448)` rounds the literal's f64
// pattern, exactly 1 + 2^-24, a tie, to 1.0, where the literal rounded
// once to f32 is the next f32 up; `i16_saturating_f64(4294967296.0)` and
// `i32_trunc_f64(2.5)` convert an f64. The lowering written in Oak took a
// bare literal at the target's format (lower.oak step_float_conv), which
// is right for the constructor `f32(1.0000000596046448)`, whose literal is
// in an f32 context, and refused one toward an integer (reason 46). Both
// serializers now make such a literal the source format's conversion of
// it. On specification self left all of these open: the lexer declined
// the 17-digit literal, which hid the f32 reading, and reason 46 the rest.
func TestOakReadsAFloatLiteralAtItsRowsSource(t *testing.T) {
	const source = `body41: (a: f64): f32 = f32_round_f64(1.0000000596046448)
neg41: (a: f64): f32 = f32_round_f64(-1.0000000596046448)
sat46: (a: Bool): i16 = i16_saturating_f64(4294967296.0)
trunc46: (a: Bool): i32 = i32_trunc_f64(2.5)
ctor: (a: Bool): f32 = f32(1.0000000596046448)

k41: theorem () { u32_bits_f32(body41(0.0)) == u32(0x3f800000) }
k41_f: theorem () { u32_bits_f32(body41(0.0)) == u32(0x3f800001) }
n41: theorem () { u32_bits_f32(neg41(0.0)) == u32(0xbf800000) }
n41_f: theorem () { u32_bits_f32(neg41(0.0)) == u32(0xbf800001) }
s46: theorem () { sat46(true) == i16(32767) }
s46_f: theorem () { sat46(true) == i16(32766) }
t46: theorem () { trunc46(true) == i32(2) }
t46_f: theorem () { trunc46(true) == i32(3) }
once: theorem () { u32_bits_f32(ctor(true)) == u32(0x3f800001) }
once_f: theorem () { u32_bits_f32(ctor(true)) == u32(0x3f800000) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "sources.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	modes := [][]string{{"--solver", "self", "--cross", "none"}, nil, {"--solver", "go"}, {"--solver", "self", "--cross", "go"}}
	for _, mode := range modes {
		_, text := oak(t, append(append([]string{"prove"}, mode...), file)...)
		rows := map[string]string{}
		for _, line := range strings.Split(text, "\n") {
			if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
				rows[strings.TrimSuffix(fields[1], ":")] = fields[0]
			}
		}
		for _, stem := range []string{"k41", "n41", "s46", "t46", "once"} {
			if rows[stem] != "decided" || rows[stem+"_f"] != "refuted" {
				t.Errorf("%v: want %s decided and %s_f refuted, got %q and %q", mode, stem, stem, rows[stem], rows[stem+"_f"])
			}
		}
		if strings.Contains(text, "disagree") {
			t.Errorf("%v: a disagreement", mode)
		}
		if len(mode) == 4 && mode[3] == "go" && !strings.Contains(text, "the Go ladder agrees on 10 of 10 rows") {
			t.Errorf("%v: want the Go ladder to agree on every row", mode)
		}
		if t.Failed() {
			t.Fatalf("%v:\n%s", mode, text)
		}
	}
}
