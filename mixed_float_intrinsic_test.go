package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A float intrinsic over an f32 and an f64 is at f64, the f32 widened
// exactly first (docs/spec/20-types.md section 11.3.4), as an operator over
// them is since #1231. The serializer written in Oak passed the f32
// argument as it was, and the lowering read every argument at the first
// typed one's width: an f32 read at 64 bits is its pattern zero-extended,
// not its value. On specification --solver self refutes every true row
// here and decides the false copysign and total_order rows; the default
// mode leaves them open. The model differential's body
// `fma(0.5, (b / b), a)` (asm TestModelDifferentialDump) found it. Now the
// serializer widens the narrower argument (syntax.oak) and the lowering
// takes the widest argument's width (lower.oak step_float_call).
func TestOakWidensANarrowerFloatArgument(t *testing.T) {
	const source = `f13380: (a: f32, b: f64, c: u32, d: i64): i64 = (i64_saturating_f64(fma(0.5, (b / b), a)) * i64(i32_bits_u32(c)))
fm: (a: f32, b: f64, c: f32): f64 = fma(a, b, c)
mn: (a: f32, b: f64): f64 = min(a, b)
mx: (a: f64, b: f32): f64 = max(a, b)
cs: (a: f64, b: f32): f64 = copysign(a, b)
to: (a: f32, b: f64): Bool = total_order(a, b)
k1_t: theorem () { f13380(f32_bits_u32(u32(1065353216)), f64_bits_u64(u64(4611686018427387904)), u32(3), i64(0)) == i64(3) }
k1_f: theorem () { f13380(f32_bits_u32(u32(1065353216)), f64_bits_u64(u64(4611686018427387904)), u32(3), i64(0)) == i64(2) }
fm_t: theorem () { u64_bits_f64(fm(f32_bits_u32(u32(0x3fc00000)), f64_bits_u64(u64(0x4000000000000000)), f32_bits_u32(u32(0x3f800000)))) == u64(0x4010000000000000) }
fm_f: theorem () { u64_bits_f64(fm(f32_bits_u32(u32(0x3fc00000)), f64_bits_u64(u64(0x4000000000000000)), f32_bits_u32(u32(0x3f800000)))) == u64(0x4010000000000001) }
mn_t: theorem () { u64_bits_f64(mn(f32_bits_u32(u32(0x3fc00000)), f64_bits_u64(u64(0x4000000000000000)))) == u64(0x3ff8000000000000) }
mn_f: theorem () { u64_bits_f64(mn(f32_bits_u32(u32(0x3fc00000)), f64_bits_u64(u64(0x4000000000000000)))) == u64(0x3ff8000000000001) }
mx_t: theorem () { u64_bits_f64(mx(f64_bits_u64(u64(0x3ff0000000000000)), f32_bits_u32(u32(0x40400000)))) == u64(0x4008000000000000) }
mx_f: theorem () { u64_bits_f64(mx(f64_bits_u64(u64(0x3ff0000000000000)), f32_bits_u32(u32(0x40400000)))) == u64(0x4008000000000001) }
cs_t: theorem () { u64_bits_f64(cs(f64_bits_u64(u64(0x3ff0000000000000)), f32_bits_u32(u32(0xbf800000)))) == u64(0xbff0000000000000) }
cs_f: theorem () { u64_bits_f64(cs(f64_bits_u64(u64(0x3ff0000000000000)), f32_bits_u32(u32(0xbf800000)))) == u64(0x3ff0000000000000) }
to_t: theorem () { to(f32_bits_u32(u32(0x3fc00000)), f64_bits_u64(u64(0x4000000000000000))) }
to_f: theorem () { !to(f32_bits_u32(u32(0x3fc00000)), f64_bits_u64(u64(0x4000000000000000))) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "mixed.oak")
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
		for _, stem := range []string{"k1", "fm", "mn", "mx", "cs", "to"} {
			if rows[stem+"_t"] != "decided" || rows[stem+"_f"] != "refuted" {
				t.Errorf("%v: want %s_t decided and %s_f refuted, got %q and %q", mode, stem, stem, rows[stem+"_t"], rows[stem+"_f"])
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
