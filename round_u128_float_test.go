package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A u128 converts to a float in the interpreter, so the exhaustive rung
// decides a claim over the conversion (default path and --solver go) where it
// left it open on an evaluation failure ("f32_round_u128 requires a u128
// operand, got U128"), and refutes a false one. Self, whose lowering does
// not take a u128 (reason 103), leaves both open and decides neither.
func TestProveConvertsAU128ToAFloat(t *testing.T) {
	const source = `five: theorem () { u32_bits_f32(f32_round_u128(u128(5))) == u32(0x40a00000) }
four: theorem () { u32_bits_f32(f32_round_u128(u128(5))) == u32(0x40800000) }
past: theorem () { u64_bits_f64(f64_round_u128((u128(u64(1)) << u128(64)) | u128(u64(1)))) == u64(0x43f0000000000000) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "u128.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, mode := range [][]string{nil, {"--solver", "go"}, {"--solver", "self", "--cross", "none"}} {
		_, text := oak(t, append(append([]string{"prove"}, mode...), file)...)
		rows := map[string]string{}
		for _, line := range strings.Split(text, "\n") {
			if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
				rows[strings.TrimSuffix(fields[1], ":")] = fields[0]
			}
		}
		self := mode != nil && mode[1] == "self"
		for name, want := range map[string]string{"five": "decided", "four": "refuted", "past": "decided"} {
			if self {
				if rows[name] == "decided" && name == "four" || rows[name] == "refuted" && name != "four" {
					t.Fatalf("%v: %s is %s:\n%s", mode, name, rows[name], text)
				}
				continue
			}
			if rows[name] != want {
				t.Fatalf("%v: want %s %s in:\n%s", mode, name, want, text)
			}
		}
	}
}
