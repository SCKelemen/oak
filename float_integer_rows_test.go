package main

import (
	"fmt"
	"math"
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// floatIntegerTarget is an integer type a float converts to.
type floatIntegerTarget struct {
	name   string
	bits   int
	signed bool
}

var floatIntegerTargets = []floatIntegerTarget{
	{"u8", 8, false}, {"u16", 16, false}, {"u32", 32, false}, {"u64", 64, false},
	{"i8", 8, true}, {"i16", 16, true}, {"i32", 32, true}, {"i64", 64, true},
}

// floatIntegerErr is what the test's checked functions return for Err: odd
// and above 2^53 in magnitude both as a u64 and as an i64, so no float
// converts to it, and above every narrower target's range.
const floatIntegerErr = uint64(0x8000000000000001)

// floatIntegerReference is the spec's value of a float x converted toward
// zero to the target (docs/spec/20-types.md section 11), computed exactly
// with math/big: the value toward zero, whether it is in the target's range
// (else trunc traps and checked is Err; NaN never is), and the saturating
// row's value (NaN to zero, else clamped).
func floatIntegerReference(x float64, target floatIntegerTarget) (value *big.Int, inRange bool, saturated *big.Int) {
	lo, hi := new(big.Int), new(big.Int)
	if target.signed {
		lo.Neg(new(big.Int).Lsh(big.NewInt(1), uint(target.bits-1)))
		hi.Sub(new(big.Int).Lsh(big.NewInt(1), uint(target.bits-1)), big.NewInt(1))
	} else {
		hi.Sub(new(big.Int).Lsh(big.NewInt(1), uint(target.bits)), big.NewInt(1))
	}
	switch {
	case math.IsNaN(x):
		return nil, false, big.NewInt(0)
	case math.IsInf(x, 1):
		return nil, false, hi
	case math.IsInf(x, -1):
		return nil, false, lo
	}
	value, _ = new(big.Float).SetFloat64(math.Trunc(x)).Int(nil)
	switch {
	case value.Cmp(lo) < 0:
		return value, false, lo
	case value.Cmp(hi) > 0:
		return value, false, hi
	}
	return value, true, value
}

// floatIntegerPattern is v's bits at the target's width, zero-extended to
// 64: what the test's functions return.
func floatIntegerPattern(v *big.Int, bits int) uint64 {
	m := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(bits)), big.NewInt(1))
	return new(big.Int).And(v, m).Uint64()
}

// floatIntegerInputs are the bit patterns of a w-bit float the test
// converts: the specials, both zeros, values near ±1, and every target's
// bounds with their neighbors one unit in the last place away.
func floatIntegerInputs(w int) []uint64 {
	bits := func(x float64) uint64 {
		if w == 32 {
			return uint64(math.Float32bits(float32(x)))
		}
		return math.Float64bits(x)
	}
	next := func(x, toward float64) float64 {
		if w == 32 {
			return float64(math.Nextafter32(float32(x), float32(toward)))
		}
		return math.Nextafter(x, toward)
	}
	var out []uint64
	add := func(x float64) {
		for _, p := range out {
			if p == bits(x) {
				return
			}
		}
		out = append(out, bits(x))
	}
	for _, x := range []float64{0, math.Copysign(0, -1), 0.5, -0.5, 1, -1, 1.5, -1.5, 100.75, -100.75, math.Inf(1), math.Inf(-1)} {
		add(x)
	}
	add(next(1, 0))
	add(next(-1, 0))
	add(next(-1, -2))
	for _, k := range []int{7, 8, 15, 16, 31, 32, 63, 64} {
		for _, edge := range []float64{math.Ldexp(1, k), -math.Ldexp(1, k), math.Ldexp(1, k) + 1, -math.Ldexp(1, k) - 1} {
			if w == 32 && float64(float32(edge)) != edge {
				continue
			}
			add(edge)
			add(next(edge, math.Inf(1)))
			add(next(edge, math.Inf(-1)))
		}
	}
	// NaNs: quiet, negative, and signaling (a NaN pattern with the quiet
	// bit clear), and the largest finite values.
	if w == 32 {
		out = append(out, 0x7fc00000, 0xffc00000, 0x7f800001, 0x7f7fffff, 0xff7fffff)
	} else {
		out = append(out, 0x7ff8000000000000, 0xfff8000000000000, 0x7ff0000000000001, 0x7fefffffffffffff, 0xffefffffffffffff)
	}
	return out
}

// The float-to-integer rows `{target}_{trunc|saturating|checked}_{f32|f64}`
// under every lowering: each target and source, every row, at the bounds
// of every target, against an exact reference. The 8- and 16-bit targets
// convert at 32 bits and narrow (trunc, checked) or clamp (saturating), and
// the checked row is a Result: the Oak lowering (prove/solver/lower.oak
// step_float_conv) and the Go lowering's theorem decider
// (asm/floats_lowering.go floatToInteger, asm/verify.go
// checkedFloatConversion) each refused all of these but the trunc and
// saturating rows to 32 and 64 bits. Each true theorem is decided, its
// false twin refuted, and a trunc outside the range refutes its theorem
// because the body traps; the laws relate the rows over every f32 at the
// bit level.
func TestFloatToIntegerRowsInEveryLowering(t *testing.T) {
	var src strings.Builder
	src.WriteString("Result[T, E]: type = Ok: T | Err: E\nOverflow: type = | Overflow\n\n")
	// widen is the target's value as its bits, zero-extended to u64.
	widen := func(target floatIntegerTarget, v string) string {
		switch {
		case target.name == "u64":
			return v
		case target.name == "i64":
			return "u64_bits_i64(" + v + ")"
		case target.signed:
			return fmt.Sprintf("u64(u%d_bits_%s(%s))", target.bits, target.name, v)
		}
		return "u64(" + v + ")"
	}
	for _, source := range []string{"f32", "f64"} {
		for _, target := range floatIntegerTargets {
			for _, op := range []string{"trunc", "saturating"} {
				fmt.Fprintf(&src, "c_%s_%s_%s: (a: %s): u64 = %s\n", target.name, op, source, source, widen(target, fmt.Sprintf("%s_%s_%s(a)", target.name, op, source)))
			}
			fmt.Fprintf(&src, "c_%s_checked_%s: (a: %s): u64 = %s_checked_%s(a) ? | .Ok(v) => %s | .Err(e) => u64(%d)\n", target.name, source, source, target.name, source, widen(target, "v"), floatIntegerErr)
		}
	}
	src.WriteString("\n")
	// Each theorem's text and verdict; self marks the ones the Oak shell,
	// which takes about a tenth of a second for each, decides too: every
	// eleventh case, with its false twin, every fourth trap, and the laws.
	type row struct {
		text, name, want string
		self             bool
	}
	var rows []row
	n := 0
	for _, w := range []int{32, 64} {
		source := fmt.Sprintf("f%d", w)
		for _, input := range floatIntegerInputs(w) {
			x := math.Float64frombits(input)
			if w == 32 {
				x = float64(math.Float32frombits(uint32(input)))
			}
			operand := fmt.Sprintf("%s_bits_u%d(u%d(%d))", source, w, w, input)
			for _, target := range floatIntegerTargets {
				value, inRange, saturated := floatIntegerReference(x, target)
				checked := floatIntegerErr
				if inRange {
					checked = floatIntegerPattern(value, target.bits)
				}
				cases := []struct {
					op   string
					want uint64
				}{{"saturating", floatIntegerPattern(saturated, target.bits)}, {"checked", checked}}
				if inRange {
					cases = append(cases, struct {
						op   string
						want uint64
					}{"trunc", floatIntegerPattern(value, target.bits)})
				}
				for _, c := range cases {
					n++
					call := fmt.Sprintf("c_%s_%s_%s(%s)", target.name, c.op, source, operand)
					rows = append(rows, row{fmt.Sprintf("k%d: theorem () { %s == u64(%d) }\n", n, call, c.want), fmt.Sprintf("k%d", n), "decided", n%11 == 0})
					// Every fifth case's false twin, and the self cases'.
					if n%5 == 0 || n%11 == 0 {
						rows = append(rows, row{fmt.Sprintf("k%d_false: theorem () { %s == u64(%d) }\n", n, call, c.want^1), fmt.Sprintf("k%d_false", n), "refuted", n%11 == 0})
					}
				}
				if !inRange && !math.IsNaN(x) && (target.bits < 32 || n%3 == 0) {
					n++
					rows = append(rows, row{fmt.Sprintf("k%d_traps: theorem () { c_%s_trunc_%s(%s) == u64(0) }\n", n, target.name, source, operand), fmt.Sprintf("k%d_traps", n), "refuted", n%4 == 0})
				}
			}
		}
	}
	// The laws over every f32. checked is Err exactly outside the target's
	// open interval, written with float constants, and Ok of the saturating
	// row's value inside it; the narrow saturating row is the 32-bit one
	// clamped. The powers of two from 2^31 up are spelled as their f32
	// patterns.
	pow := func(pattern uint32) string { return fmt.Sprintf("f32_bits_u32(u32(%d))", pattern) }
	interval := map[string]string{
		"u8": "a > -1.0 && a < 256.0", "u16": "a > -1.0 && a < 65536.0", "u32": "a > -1.0 && a < " + pow(0x4f800000),
		"u64": "a > -1.0 && a < " + pow(0x5f800000), "i8": "a > -129.0 && a < 128.0", "i16": "a > -32769.0 && a < 32768.0",
		// f32 holds no value between -2^31 - 1 and -2^31, nor between
		// -2^63 - 1 and -2^63.
		"i32": "a >= " + pow(0xcf000000) + " && a < " + pow(0x4f000000), "i64": "a >= " + pow(0xdf000000) + " && a < " + pow(0x5f000000),
	}
	// The bit level takes fcvtz* as an uninterpreted operation, so a law
	// whose truth depends on the range of its value (the narrow clamp is
	// the identity inside the interval) is beyond it; inside the interval a
	// narrow target's Ok is the 32-bit row's low bits. The constant cases
	// above check the values.
	inside := map[string]string{
		"u8": "u64(u8_trunc_u32(u32_saturating_f32(a)))", "u16": "u64(u16_trunc_u32(u32_saturating_f32(a)))",
		"i8": "u64(u8_bits_i8(i8_trunc_i32(i32_saturating_f32(a))))", "i16": "u64(u16_bits_i16(i16_trunc_i32(i32_saturating_f32(a))))",
	}
	for _, target := range floatIntegerTargets {
		ok := "c_" + target.name + "_saturating_f32(a)"
		if target.bits < 32 {
			ok = inside[target.name]
		}
		text := fmt.Sprintf("law_checked_%s: theorem (x: u32) { a: f32 = f32_bits_u32(x)\n  c_%s_checked_f32(a) == ((%s) ? { %s } | { u64(%d) }) }\n",
			target.name, target.name, interval[target.name], ok, floatIntegerErr)
		rows = append(rows, row{text, "law_checked_" + target.name, "decided", true})
	}
	saturating := map[string]string{"u8": `law_saturating_u8: theorem (x: u32) { a: f32 = f32_bits_u32(x)
  c_u8_saturating_f32(a) == (u32_saturating_f32(a) > u32(255) ? { u64(255) } | { u64(u32_saturating_f32(a)) }) }
`, "u16": `law_saturating_u16: theorem (x: u32) { a: f32 = f32_bits_u32(x)
  c_u16_saturating_f32(a) == (u32_saturating_f32(a) > u32(65535) ? { u64(65535) } | { u64(u32_saturating_f32(a)) }) }
`, "i8": `law_saturating_i8: theorem (x: u32) { a: f32 = f32_bits_u32(x)
  v: i32 = i32_saturating_f32(a)
  c_i8_saturating_f32(a) == (v > i32(127) ? { u64(127) } | { v < i32(-128) ? { u64(128) } | { u64(u8_bits_i8(i8_trunc_i32(v))) } }) }
`, "i16": `law_saturating_i16: theorem (x: u32) { a: f32 = f32_bits_u32(x)
  v: i32 = i32_saturating_f32(a)
  c_i16_saturating_f32(a) == (v > i32(32767) ? { u64(32767) } | { v < i32(-32768) ? { u64(32768) } | { u64(u16_bits_i16(i16_trunc_i32(v))) } }) }
`}
	for _, name := range []string{"u8", "u16", "i8", "i16"} {
		rows = append(rows, row{saturating[name], "law_saturating_" + name, "decided", true})
	}
	// The whole file for the default mode and Go; the self cases for the
	// Oak shell.
	write := func(name string, self bool) string {
		var file strings.Builder
		file.WriteString(src.String())
		for _, r := range rows {
			if r.self || !self {
				file.WriteString(r.text)
			}
		}
		file.WriteString("\nmain: (): i32 = 0\n")
		path := filepath.Join(t.TempDir(), name)
		if err := os.WriteFile(path, []byte(file.String()), 0o644); err != nil {
			t.Fatal(err)
		}
		return path
	}
	whole, part := write("float_integer.oak", false), write("float_integer_self.oak", true)
	for _, mode := range [][]string{nil, {"--solver", "go"}, {"--solver", "self", "--cross", "go"}} {
		self := mode != nil && mode[1] == "self"
		file := whole
		if self {
			file = part
		}
		args := append(append([]string{"prove"}, mode...), file)
		_, text := oak(t, args...)
		got := map[string]string{}
		lines := map[string]string{}
		for _, line := range strings.Split(text, "\n") {
			fields := strings.Fields(line)
			if len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
				name := strings.TrimSuffix(fields[1], ":")
				got[name], lines[name] = fields[0], line
			}
		}
		checked := 0
		for _, r := range rows {
			if self && !r.self {
				continue
			}
			checked++
			if got[r.name] != r.want {
				t.Errorf("%v: want %s %s, got: %s", mode, r.name, r.want, lines[r.name])
			}
			if strings.HasSuffix(r.name, "_traps") && !strings.Contains(lines[r.name], "the body traps") {
				t.Errorf("%v: want %s refuted because the body traps, got: %s", mode, r.name, lines[r.name])
			}
		}
		// The two lowerings and the interpreter agree on every row.
		if strings.Contains(text, "disagree") {
			t.Errorf("%v: a disagreement:\n%s", mode, text)
		}
		if t.Failed() {
			t.Fatalf("%v: %d rows; the output:\n%s", mode, checked, text)
		}
		t.Logf("%v: %d rows", mode, checked)
	}
}
