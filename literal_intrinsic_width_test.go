package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A float intrinsic over literals alone is an f64 call: a literal with no
// context of its own is an f64 (docs/spec/20-types.md section 11.3.2), and
// the checker types the call so in any context. The lowering written in
// Oak read the arguments at its context's width, f32 under a Bool result,
// and both serializers left the call untyped, so beside an f32 the
// comparison ran at f32. On specification --solver self refutes
// `is_normal(0x1p-130)`, true of the f64 and false of the subnormal f32,
// and decides `x == sqrt(2.0)` for the f32 nearest the root, which no f32
// equals at f64; the default mode leaves both open on the disagreement.
// Now the call is typed f64 (prove/solver/syntax.oak, asm/syntax.go) and
// its arguments are lowered at f64 (lower.oak step_float_call), where none
// has a float type of its own: `sqrt(1.0 * x)` over an f32 stays an f32.
func TestOakReadsALiteralOnlyIntrinsicAtF64(t *testing.T) {
	const source = `normal: theorem () { is_normal(0x1p-130) }
normal_f32: theorem () { !is_normal(0x1p-130) }
finite: theorem () { is_finite(0x1p1000) }
finite_f32: theorem () { !is_finite(0x1p1000) }
not_infinite: theorem () { !is_infinite(0x1p1000) }
not_infinite_f32: theorem () { is_infinite(0x1p1000) }
ordered: theorem () { total_order(0x1p-149, 0x1p-140) }
root: theorem () { u64_bits_f64(sqrt(2.0)) == u64(0x3ff6a09e667f3bcd) }
root_wrong: theorem () { u64_bits_f64(sqrt(2.0)) == u64(0x3ff6a09e667f3bce) }
narrowed: theorem () { !is_normal(f32(0x1p-130)) }
beside_f32: theorem (x: u32) { x != u32(0x3fb504f3) || f32_bits_u32(x) == sqrt(2.0) }
beside_f32_unequal: theorem (x: u32) { x != u32(0x3fb504f3) || !(f32_bits_u32(x) == sqrt(2.0)) }
typed_by_peer: theorem () { u32_bits_f32(sqrt(1.0 * f32_round_i32(i32(4)))) == u32(0x40000000) }
typed_by_peer_wrong: theorem () { u32_bits_f32(sqrt(1.0 * f32_round_i32(i32(4)))) == u32(0x40000001) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "literal.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	want := map[string]string{
		"normal": "decided", "normal_f32": "refuted", "finite": "decided", "finite_f32": "refuted",
		"not_infinite": "decided", "not_infinite_f32": "refuted", "ordered": "decided",
		"root": "decided", "root_wrong": "refuted", "narrowed": "decided",
		// `1.0 * x` over an f32 is an f32, typed by its peer: its node's
		// type, though float_shape stops at the literal.
		"typed_by_peer": "decided", "typed_by_peer_wrong": "refuted",
	}
	for _, mode := range [][]string{{"--solver", "self", "--cross", "none"}, nil, {"--solver", "go"}} {
		_, text := oak(t, append(append([]string{"prove"}, mode...), file)...)
		rows := map[string]string{}
		for _, line := range strings.Split(text, "\n") {
			if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
				rows[strings.TrimSuffix(fields[1], ":")] = fields[0]
			}
		}
		for name, status := range want {
			if rows[name] != status {
				t.Errorf("%v: want %s %s, got %q", mode, name, status, rows[name])
			}
		}
		// The comparison at f64 is false at the f32 nearest the root; the Oak
		// rung does not fold the comparison, so self may leave both open, but
		// never decides the false one or refutes the true one.
		if rows["beside_f32"] == "decided" || rows["beside_f32_unequal"] == "refuted" {
			t.Errorf("%v: beside_f32 %s, beside_f32_unequal %s", mode, rows["beside_f32"], rows["beside_f32_unequal"])
		}
		if mode == nil || mode[1] == "go" {
			if rows["beside_f32"] != "refuted" || rows["beside_f32_unequal"] != "decided" {
				t.Errorf("%v: want beside_f32 refuted and beside_f32_unequal decided", mode)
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
