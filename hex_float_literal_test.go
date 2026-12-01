package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The lexer written in Oak reads a hexadecimal float literal (docs/spec/
// 20-types.md section 11.3.2: a `0x` mantissa with its `p` exponent), exact
// when its value is exact in f64 (prove/solver/tree.oak hex_float_value).
// It refused the whole file (reason 252). The true claims are decided under
// --solver self as under Go, the false twins refuted, and a literal the Oak
// lexer cannot read exactly (more than 53 significant bits) is declined,
// never read wrong.
func TestOakLexerReadsHexFloats(t *testing.T) {
	const source = `three: theorem () { u64_bits_f64(0x1.8p1) == u64(0x4008000000000000) }
tiny: theorem () { u32_bits_f32(f32(0x1p-126)) == u32(0x00800000) }
half: theorem () { u64_bits_f64(0x8p-4) == u64(0x3fe0000000000000) }
sep: theorem () { u64_bits_f64(0x1_0p0) == u64(0x4030000000000000) }
three_wrong: theorem () { u64_bits_f64(0x1.8p1) == u64(0x4000000000000000) }
tiny_wrong: theorem () { u32_bits_f32(f32(0x1p-126)) == u32(0x00400000) }
wide: theorem () { u64_bits_f64(0x1.00000000000001p0) == u64(0x3ff0000000000000) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "hex.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, mode := range [][]string{{"--solver", "self", "--cross", "none"}, {"--solver", "go"}} {
		_, text := oak(t, append(append([]string{"prove"}, mode...), file)...)
		if strings.Contains(text, "the file is outside the Oak parser's subset") {
			t.Fatalf("%v: the file was refused:\n%s", mode, text)
		}
		rows := map[string]string{}
		for _, line := range strings.Split(text, "\n") {
			if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
				rows[strings.TrimSuffix(fields[1], ":")] = fields[0]
			}
		}
		for name, want := range map[string]string{"three": "decided", "tiny": "decided", "half": "decided", "sep": "decided", "three_wrong": "refuted", "tiny_wrong": "refuted"} {
			if rows[name] != want {
				t.Fatalf("%v: want %s %s in:\n%s", mode, name, want, text)
			}
		}
		// 0x1.00000000000001p0 is 1 + 2^-56, which rounds to 1.0 in f64:
		// true, and never refuted.
		if rows["wide"] == "refuted" {
			t.Fatalf("%v: wide is refuted:\n%s", mode, text)
		}
	}
}
