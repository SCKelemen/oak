package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The word-level rung written in Oak (prove/solver/word.oak) decides under
// --solver self what the Go ladder decides by word-level normalization,
// before any diagram: products, quotients and remainders under a nonzero
// divisor, distributivity, bitwise identities, shifts by constants. Before
// it, each of these blew the diagram's node budget and the certificate
// rung ground on without a verdict (types-as-proofs/q4/builtins.oak: 139 s
// and four rows open). False theorems of the same shapes are refuted and
// never decided, and the Go ladder gives every row the same verdict. (The
// comparison runs the Go ladder alone: --cross go adds the certificate
// rung on every obligation, which grinds on the products' clauses.)
func TestOakWordLevelRungDecidesWhatGoDecides(t *testing.T) {
	const source = `t_mul: theorem (a: u32, b: u32) { a * b == b * a }
t_mul16: theorem (a: u16, b: u16) { u32(a) * u32(b) == u32(b) * u32(a) }
t_div: theorem (a: u32, b: u32) { b == u32(0) || (a / b) * b + a % b == a }
t_div_bound: theorem (a: u32, b: u32) { b == u32(0) || a / b <= a }
t_dist: theorem (a: u64, b: u64, c: u64) { a * (b + c) == a * b + a * c }
t_xor: theorem (a: u64, b: u64) { (a ^ b) ^ b == a }
t_absorb: theorem (a: u64, b: u64) { (a & (a | b)) == a }
t_shl: theorem (a: u64) { (a << u64(3)) == a * u64(8) }
f_mul: theorem (a: u32, b: u32) { a * b == a * a }
f_add: theorem (a: u64, b: u64) { a + b == a }
f_square: theorem (a: u64) { a * a - a == a }
f_div: theorem (a: u32, b: u32) { a / b <= a }
f_xor: theorem (a: u64, b: u64) { (a ^ b) == (a | b) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "word.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	_, text := oak(t, "prove", "--solver", "self", "--cross", "none", file)
	rows := proveRows(text)
	_, goText := oak(t, "prove", "--solver", "go", file)
	goRows := proveRows(goText)
	for name, row := range rows {
		if strings.Fields(row)[0] != strings.Fields(goRows[name] + " missing")[0] {
			t.Fatalf("%s: self and Go differ:\n%s\n%s", name, row, goRows[name])
		}
	}
	for _, name := range []string{"t_mul", "t_mul16", "t_div", "t_div_bound", "t_dist", "t_xor", "t_absorb", "t_shl"} {
		if !strings.HasPrefix(rows[name], "decided   "+name+": by word-level normalization") {
			t.Fatalf("want %s decided by word-level normalization in:\n%s", name, text)
		}
	}
	for _, name := range []string{"f_mul", "f_add", "f_square", "f_div", "f_xor"} {
		if !strings.HasPrefix(rows[name], "refuted   "+name+":") {
			t.Fatalf("want %s refuted in:\n%s", name, text)
		}
	}
	if len(rows) != 13 {
		t.Fatalf("want 13 rows, got %d:\n%s", len(rows), text)
	}
}

// proveRows maps each theorem of `oak prove` output to its row.
func proveRows(text string) map[string]string {
	rows := map[string]string{}
	for _, line := range strings.Split(text, "\n") {
		fields := strings.Fields(line)
		if len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
			rows[strings.TrimSuffix(fields[1], ":")] = line
		}
	}
	return rows
}

// A guard that pins parameters to constants is substituted into the rest
// of the claim (asm/wordlevel.go propagateHypotheses; in Oak, a binding
// the rung derives from the facts it assumes, prove/solver/word.oak
// wl_bind_view): a test vector written as a theorem, `!(a == K1 && b ==
// K2) || f(a, b) == R`, decides by evaluating f over the constants,
// through integer division and floating-point operations too. A false
// vector is refuted. The NaN of an operation stays the lane's: the
// spec's example (125-verification.md, the NaN of an operation), a
// signaling NaN times one compared with Arm's quieted pattern, is never
// decided.
func TestOakWordLevelRungSubstitutesAGuardsEqualities(t *testing.T) {
	const source = `f_add: (a: u16, b: u16): u16 = a + b
w_add: (a: u64, b: u64, c: u64): u64 = u64(f_add(u16_trunc_u64(a), u16_trunc_u64(b)))

v_add: theorem (a: u64, b: u64, c: u64) { !(a == u64(0xffff) && b == u64(0x1) && c == u64(0x0)) || w_add(a, b, c) == u64(0x0) }
v_div: theorem (a: u32, b: u32) { !(a == u32(100) && b == u32(7)) || a / b == u32(14) }
v_float: theorem (a: u32, b: u32) { !(a == u32(0x3f800000) && b == u32(0x40000000)) || u32_bits_f32(f32_bits_u32(a) + f32_bits_u32(b)) == u32(0x40400000) }
x_add: theorem (a: u64, b: u64, c: u64) { !(a == u64(0xffff) && b == u64(0x1) && c == u64(0x0)) || w_add(a, b, c) == u64(0x1) }
x_div: theorem (a: u32, b: u32) { !(a == u32(100) && b == u32(7)) || a / b == u32(15) }
x_float: theorem (a: u32, b: u32) { !(a == u32(0x3f800000) && b == u32(0x40000000)) || u32_bits_f32(f32_bits_u32(a) + f32_bits_u32(b)) == u32(0x40000000) }
nan_payload: theorem (p: u32) { p != u32(0x7fa00000) || u32_bits_f32(f32_bits_u32(p) * f32_bits_u32(u32(0x3f800000))) == u32(0x7fe00000) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "vectors.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	_, text := oak(t, "prove", "--solver", "self", "--cross", "none", file)
	rows := proveRows(text)
	for _, name := range []string{"v_add", "v_div", "v_float"} {
		if !strings.HasPrefix(rows[name], "decided   "+name+": by word-level normalization") {
			t.Fatalf("want %s decided by word-level normalization in:\n%s", name, text)
		}
	}
	for _, name := range []string{"x_add", "x_div", "x_float"} {
		if strings.HasPrefix(rows[name], "decided") || rows[name] == "" {
			t.Fatalf("want %s not decided in:\n%s", name, text)
		}
	}
	if !strings.HasPrefix(rows["nan_payload"], "open      nan_payload:") {
		t.Fatalf("want the NaN payload claim open in:\n%s", text)
	}
}
