package compiler

import (
	"fmt"
	"math"
	"math/big"
	"math/rand"
	"runtime"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// The float package (stdlib/float.oak): shortest round-trip and fixed-digit
// decimal text for f64/f32 and correctly rounded parsing, through an exact
// 800-digit decimal. Every expectation here is Go's strconv, the reference
// implementation of the same algorithm, except for the spellings strconv
// itself misreads (longSpelling): there the expectation is the exact
// rational value rounded by math/big (exactParseBits).

// floatTestPrelude declares the helpers the check programs use: each helper
// renders or parses through the package and compares with an expected view
// or bit pattern.
const floatTestPrelude = `import(std)

fmt_is: (v: f64, expected: []u8): Bool {
  out: [400]u8
  n: u32 = 0
  true ? {
    dst: [*]u8 = span(&out)
    n = float_written(float_format(dst, v))
  }
  whole: []u8 = view(&out)
  n > u32(0) && bytes_equal(whole[u32(0):n], expected)
}

fixed_is: (v: f64, digits: u32, expected: []u8): Bool {
  out: [400]u8
  n: u32 = 0
  true ? {
    dst: [*]u8 = span(&out)
    n = float_written(float_format_fixed(dst, v, digits))
  }
  whole: []u8 = view(&out)
  n > u32(0) && bytes_equal(whole[u32(0):n], expected)
}

exp_is: (v: f64, digits: u32, expected: []u8): Bool {
  out: [400]u8
  n: u32 = 0
  true ? {
    dst: [*]u8 = span(&out)
    n = float_written(float_format_exp(dst, v, digits))
  }
  whole: []u8 = view(&out)
  n > u32(0) && bytes_equal(whole[u32(0):n], expected)
}

fmt32_is: (v: f32, expected: []u8): Bool {
  out: [64]u8
  n: u32 = 0
  true ? {
    dst: [*]u8 = span(&out)
    n = float_written(float_format_f32(dst, v))
  }
  whole: []u8 = view(&out)
  n > u32(0) && bytes_equal(whole[u32(0):n], expected)
}

// fmt_short: formatting into a span one byte too short is DestinationTooSmall
// and leaves the span untouched.
fmt_short: (v: f64, room: u32): Bool {
  out: [64]u8
  code: u32 = 0
  true ? {
    whole: [*]u8 = span(&out)
    dst: [*]u8 = whole[u32(0):room]
    code = float_failure(float_format(dst, v))
  }
  code == u32(3) && out[0] == u8(0) && out[room - u32(1)] == u8(0)
}

parse_is: (text: []u8, bits: u64): Bool {
  r: Result[f64, FloatError] = float_parse(text)
  r ? | .Ok(v) => { u64_bits_f64(v) == bits } | .Err(e) => { false }
}

parse_code: (text: []u8): u32 = float_parse_failure(float_parse(text))

parse_sat_is: (text: []u8, bits: u64): Bool {
  r: Result[f64, FloatError] = float_parse_saturating(text)
  r ? | .Ok(v) => { u64_bits_f64(v) == bits } | .Err(e) => { false }
}

parse32_is: (text: []u8, bits: u32): Bool {
  r: Result[f32, FloatError] = float_parse_f32(text)
  r ? | .Ok(v) => { u32_bits_f32(v) == bits } | .Err(e) => { false }
}

parse32_code: (text: []u8): u32 = float_parse_failure_f32(float_parse_f32(text))

parse_nan: (text: []u8): Bool {
  r: Result[f64, FloatError] = float_parse(text)
  r ? | .Ok(v) => { (u64_bits_f64(v) & u64(9218868437227405312)) == u64(9218868437227405312) && (u64_bits_f64(v) & u64(4503599627370495)) != u64(0) } | .Err(e) => { false }
}
`

// floatChecks accumulates numbered Bool checks; program(chunk) renders a
// slice of them into an Oak main that returns 42 when every check holds
// and otherwise the id of the first failure (ids start at 100 and stay
// below 256 so the exit status carries them).
type floatChecks struct {
	entries []floatCheck
	pending strings.Builder
	arrays  int
	prelude string // the helpers the checks call; floatTestPrelude when empty
}

type floatCheck struct {
	decls string
	cond  string
}

const floatChunk = 120

func (b *floatChecks) text(s string) string {
	b.arrays++
	name := fmt.Sprintf("t%d", b.arrays)
	fmt.Fprintf(&b.pending, "  %s: [%d]u8 = %s\n", name, len(s), oakByteArrayLiteral([]byte(s)))
	return "view(&" + name + ")"
}

func (b *floatChecks) check(cond string) {
	b.entries = append(b.entries, floatCheck{decls: b.pending.String(), cond: cond})
	b.pending.Reset()
}

func (b *floatChecks) chunks() int { return (len(b.entries) + floatChunk - 1) / floatChunk }

func (b *floatChecks) chunk(n int) []floatCheck {
	lo := n * floatChunk
	hi := lo + floatChunk
	if hi > len(b.entries) {
		hi = len(b.entries)
	}
	return b.entries[lo:hi]
}

func (b *floatChecks) program(n int) string {
	var body strings.Builder
	for i, e := range b.chunk(n) {
		body.WriteString(e.decls)
		fmt.Fprintf(&body, "  fail = fail == u32(0) && !(%s) ? { u32(%d) } | { fail }\n", e.cond, 100+i)
	}
	prelude := b.prelude
	if prelude == "" {
		prelude = floatTestPrelude
	}
	return prelude + "\nmain: (): i32 {\n  fail: u32 = 0\n" + body.String() +
		"  fail == u32(0) ? { i32(42) } | { i32_bits_u32(fail) }\n}\n"
}

func (b *floatChecks) describe(n int, code int) string {
	entries := b.chunk(n)
	index := code - 100
	if index < 0 || index >= len(entries) {
		return fmt.Sprintf("exit code %d (not a check id)", code)
	}
	decls := entries[index].decls
	if len(decls) > 300 {
		decls = decls[:300] + "..."
	}
	return fmt.Sprintf("check %d of chunk %d: %s\n%s", code, n, entries[index].cond, decls)
}

func oakByteArrayLiteral(data []byte) string {
	var sb strings.Builder
	fmt.Fprintf(&sb, "[%d]u8{", len(data))
	for i, b := range data {
		if i > 0 {
			sb.WriteString(",")
		}
		fmt.Fprintf(&sb, "%d", b)
	}
	sb.WriteString("}")
	return sb.String()
}

func oakF64(bits uint64) string { return fmt.Sprintf("f64_bits_u64(u64(%d))", bits) }
func oakF32(bits uint32) string { return fmt.Sprintf("f32_bits_u32(u32(%d))", bits) }

// runFloatChecks compiles and runs each chunk; with interpret, the same
// program is also evaluated by the interpreter.
func runFloatChecks(t *testing.T, name string, b *floatChecks, interpret bool) {
	t.Helper()
	for n := 0; n < b.chunks(); n++ {
		src := b.program(n)
		root := writeModule(t, map[string]string{
			"oak.mod":  "module example.com/" + name + "\noak 0.1.0\n",
			"main.oak": "package main\n" + src,
		})
		code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
		if abnormal || code != 42 {
			t.Fatalf("compiled float program failed: %s (abnormal=%v)", b.describe(n, code), abnormal)
		}
		if !interpret {
			continue
		}
		model, err := New().WithPackageDir(root).Check().Get()
		if err != nil {
			t.Fatalf("check failed: %v", err)
		}
		env := object.NewEnvironment()
		env.SetCheckedTypes(model.TypeChecker)
		if result := evaluator.Eval(model.Tree.Root, env); result != nil {
			if e, isErr := result.(*object.Error); isErr {
				t.Fatalf("interpreter error evaluating program: %s", e.Message)
			}
		}
		call := parser.New(layout.New(scanner.New("main()"))).ParseProgram()
		result := evaluator.Eval(call, env)
		if e, isErr := result.(*object.Error); isErr {
			t.Fatalf("interpreter error in main(): %s", e.Message)
		}
		integer, ok := result.(*object.Integer)
		if !ok {
			t.Fatalf("interpreter returned %s", result.Inspect())
		}
		if integer.Value != 42 {
			t.Fatalf("interpreted float program failed: %s", b.describe(n, int(integer.Value)))
		}
	}
}

func goShortest(v float64) string      { return strconv.FormatFloat(v, 'g', -1, 64) }
func goShortest32(v float32) string    { return strconv.FormatFloat(float64(v), 'g', -1, 32) }
func goFixed(v float64, d int) string  { return strconv.FormatFloat(v, 'f', d, 64) }
func goExp(v float64, d int) string    { return strconv.FormatFloat(v, 'e', d, 64) }
func goParse64(s string) (uint64, int) { return goParseBits(s, 64) }

// goParseBits returns the reference parse result as bits plus the package's
// error code (0 ok, 1 syntax, 2 range): strconv's, or the exact value for a
// spelling strconv misreads.
func goParseBits(s string, size int) (uint64, int) {
	// Go accepts digit-separating underscores and hexadecimal floats; the
	// package accepts neither.
	if strings.Contains(s, "_") || strings.Contains(strings.ToLower(s), "0x") {
		return 0, 1
	}
	if longSpelling(s) {
		return exactParseBits(s, size)
	}
	return strconvParseBits(s, size)
}

// strconvParseBits is strconv.ParseFloat in goParseBits' terms.
func strconvParseBits(s string, size int) (uint64, int) {
	v, err := strconv.ParseFloat(s, size)
	if err != nil {
		if numErr, ok := err.(*strconv.NumError); ok && numErr.Err == strconv.ErrRange {
			if size == 32 {
				return uint64(math.Float32bits(float32(v))), 2
			}
			return math.Float64bits(v), 2
		}
		return 0, 1
	}
	if size == 32 {
		return uint64(math.Float32bits(float32(v))), 0
	}
	return math.Float64bits(v), 0
}

// splitDecimal splits a decimal spelling into its sign, the digits before
// and after the point, and the exponent's sign and digits. ok is false when
// s is not the package's grammar: an optional sign, digits with an optional
// fraction (at least one digit in all), and an optional exponent of "e" or
// "E", an optional sign and at least one digit.
func splitDecimal(s string) (neg bool, whole, frac string, expNeg bool, exp string, ok bool) {
	i := 0
	digits := func() string {
		start := i
		for i < len(s) && s[i] >= '0' && s[i] <= '9' {
			i++
		}
		return s[start:i]
	}
	if i < len(s) && (s[i] == '+' || s[i] == '-') {
		neg = s[i] == '-'
		i++
	}
	whole = digits()
	if i < len(s) && s[i] == '.' {
		i++
		frac = digits()
	}
	if whole == "" && frac == "" {
		return
	}
	if i < len(s) && (s[i] == 'e' || s[i] == 'E') {
		i++
		if i < len(s) && (s[i] == '+' || s[i] == '-') {
			expNeg = s[i] == '-'
			i++
		}
		if exp = digits(); exp == "" {
			return
		}
	}
	ok = i == len(s)
	return
}

// longSpelling reports whether s is a decimal that strconv.ParseFloat is no
// reference for: one whose integer part has more than 800 significant
// digits, or whose exponent has six or more. strconv's slow path keeps 800
// digits and places the decimal point by the digits it kept, so a longer
// integer part loses the rest of its magnitude whenever the fast path
// cannot decide the rounding; and both paths stop reading an exponent once
// it reaches 10000, so a longer one is taken for its first five digits.
// Go 1.27.1 parses "10000000000000001048576" + 778 zeros + "e-778" as
// 1.0000000000000001e+21 and "1" + 9999 zeros + "e-100000" (1e-90001) as
// 0.1. The float package had the first defect and the second in its
// leading-zero form ("0." + 9999 zeros + "1e100000" parsed as 1); finding 4
// of docs/notes/v1-review-2026-11/stdlib-text.md is the first.
func longSpelling(s string) bool {
	_, whole, _, _, exp, ok := splitDecimal(s)
	return ok && (len(strings.TrimLeft(whole, "0")) > 800 || len(strings.TrimLeft(exp, "0")) > 5)
}

// exactParseBits is the correctly rounded value of a decimal spelling in
// goParseBits' terms, computed from the exact rational value: math/big
// rounds a Rat to the nearest float, ties to even, and returns an infinity
// for a magnitude that rounds past the largest finite value.
func exactParseBits(s string, size int) (uint64, int) {
	neg, whole, frac, expNeg, expText, ok := splitDecimal(s)
	if !ok {
		return 0, 1
	}
	var sign, infinity uint64 = 0, 0x7FF0000000000000
	if size == 32 {
		infinity = 0x7F800000
	}
	if neg {
		sign = 1 << (size - 1)
	}
	digits := strings.TrimLeft(whole+frac, "0")
	if digits == "" {
		return sign, 0
	}
	// The value is 0.digits x 10^point.
	point := new(big.Int)
	if expText != "" {
		point.SetString(expText, 10)
		if expNeg {
			point.Neg(point)
		}
	}
	point.Add(point, big.NewInt(int64(len(digits)-len(frac))))
	// A value of at least 10^400 is past both formats and one below
	// 10^-400 is nearer zero than half the smallest subnormal of either,
	// so only the positions between need the digits.
	if point.Cmp(big.NewInt(400)) > 0 {
		return sign | infinity, 2
	}
	if point.Cmp(big.NewInt(-400)) < 0 {
		return sign, 0
	}
	mantissa, _ := new(big.Int).SetString(digits, 10)
	scale := point.Int64() - int64(len(digits)) // the value is mantissa x 10^scale
	power := new(big.Int).Exp(big.NewInt(10), big.NewInt(max(scale, -scale)), nil)
	value := new(big.Rat)
	if scale >= 0 {
		value.SetInt(mantissa.Mul(mantissa, power))
	} else {
		value.SetFrac(mantissa, power)
	}
	if size == 32 {
		f, _ := value.Float32()
		if math.IsInf(float64(f), 0) {
			return sign | infinity, 2
		}
		return sign | uint64(math.Float32bits(f)), 0
	}
	f, _ := value.Float64()
	if math.IsInf(f, 0) {
		return sign | infinity, 2
	}
	return sign | math.Float64bits(f), 0
}

// floatHardParses are decimal inputs with hard rounding, the forms the
// package rejects, and integer parts longer than the decimal's 800 digits.
var floatHardParses = []string{
	"9007199254740993", "9007199254740993.0", "9007199254740992.5", "9007199254740993.5",
	"2.2250738585072011e-308", "2.2250738585072012e-308", "4.9406564584124654e-324",
	"2.4703282292062327e-324", "2.4703282292062328e-324", "1e-400", "1e-324", "3e-324",
	"1.7976931348623157e308", "1.7976931348623158e308", "0.1", ".5", "5.", "1e", "+.5e-2",
	"000000.0000001", "1_0", "0x1p3", "1e+", "e5", "", ".", "-", "+", " 1", "1 ", "1.2.3", "1e5e5",
	"--1", "1e100000", "1e-100000", "0.000e5", "-0", "-0.0e-5", "1" + strings.Repeat("0", 400),
	"0." + strings.Repeat("0", 400) + "1", "1." + strings.Repeat("0", 900) + "1", "1" + strings.Repeat("0", 900),
	"7.038531e-26", "1.00000005960464477550", "1.0000000596046448", "3.4028235677973366e38", "3.4028235e38", "1e39",
	"1e-46", "1.4e-45", "7e-46", "0.7e-45", "infi", "+nan", "nan1", "9999999999999999999999999999",
	// An exponent has one sign.
	"1e+-5", "1e-+5", "1e++5", "1e--5",
	// Integer parts of more than 800 digits with the exponent that brings
	// the value back (finding 4 of
	// docs/notes/v1-review-2026-11/stdlib-text.md): the digits past the
	// 800th are not kept, and still count toward the magnitude. Exactly 1
	// three ways and the 800-digit control, 1 and a little, 12345, -0.1.
	"1" + strings.Repeat("0", 800) + "e-800", "1" + strings.Repeat("0", 900) + "e-900",
	"1" + strings.Repeat("0", 1200) + "E-1200", "1" + strings.Repeat("0", 799) + "e-799",
	"1" + strings.Repeat("0", 900) + ".5e-900", "12345" + strings.Repeat("0", 900) + "e-900",
	"-1" + strings.Repeat("0", 800) + "e-801",
	// The midpoint between 1e22 and the next double (ties to even), then
	// just above it by a digit past the 800th (rounds up); 2^53 + 1 the
	// same two ways. Go 1.27.1 misreads all but the tie at 2^53 + 1, which
	// its fast path decides.
	"10000000000000001048576" + strings.Repeat("0", 778) + "e-778",
	"10000000000000001048576" + strings.Repeat("0", 800) + "1e-801",
	"9007199254740993" + strings.Repeat("0", 785) + "e-785",
	"9007199254740993" + strings.Repeat("0", 784) + "1e-785",
	// The ends of the range: the largest double and the first spelling
	// past it, the smallest subnormal, and the two sides of half of it;
	// then the largest f32 from just under its midpoint to overflow, and
	// the smallest f32 subnormal.
	"17976931348623157" + strings.Repeat("0", 900) + "e-608",
	"17976931348623159" + strings.Repeat("0", 900) + "e-608",
	"49" + strings.Repeat("0", 900) + "e-1225",
	"24703282292062327" + strings.Repeat("0", 900) + "e-1240",
	"24703282292062328" + strings.Repeat("0", 900) + "e-1240",
	"34028235677973366" + strings.Repeat("0", 900) + "e-878",
	"14" + strings.Repeat("0", 900) + "e-946",
}

// TestE2EStdlibFloatHardCases: the values that break naive conversions,
// formatted and parsed both ways, compiled and interpreted.
func TestE2EStdlibFloatHardCases(t *testing.T) {
	skipInShort(t)
	b := &floatChecks{}
	values := []float64{
		0.1, 1.0 / 3, 5e-324, 2.2250738585072011e-308, 2.2250738585072012e-308, 2.2250738585072014e-308,
		1.7976931348623157e308, 9007199254740992, 0.3, 0.30000000000000004, 1e23, 9.999999999999999e22,
		123456789012345680, 1e21, 1e20, 1e6, 999999, 1234567, 0.0001, 0.00001, 100, 1.5, 2.5, 0.125,
		math.Copysign(0, -1), 0, 1, -1, 3.14159, 1e-7, 4.9406564584124654e-324, 2.2250738585072009e-308,
		math.MaxFloat64, math.SmallestNonzeroFloat64, 1e-320, 123e-320, 6.02214076e23, 1.602176634e-19,
	}
	for _, v := range values {
		bits := math.Float64bits(v)
		b.check(fmt.Sprintf("fmt_is(%s, %s)", oakF64(bits), b.text(goShortest(v))))
		b.check(fmt.Sprintf("parse_is(%s, u64(%d))", b.text(goShortest(v)), bits))
		for _, d := range []int{0, 1, 2, 5, 17} {
			b.check(fmt.Sprintf("fixed_is(%s, u32(%d), %s)", oakF64(bits), d, b.text(goFixed(v, d))))
			b.check(fmt.Sprintf("exp_is(%s, u32(%d), %s)", oakF64(bits), d, b.text(goExp(v, d))))
		}
		f := float32(v)
		fbits := math.Float32bits(f)
		b.check(fmt.Sprintf("fmt32_is(%s, %s)", oakF32(fbits), b.text(goShortest32(f))))
		b.check(fmt.Sprintf("parse32_is(%s, u32(%d))", b.text(goShortest32(f)), fbits))
	}
	// Specials.
	b.check(fmt.Sprintf("fmt_is(%s, %s)", oakF64(math.Float64bits(math.Inf(1))), b.text("+Inf")))
	b.check(fmt.Sprintf("fmt_is(%s, %s)", oakF64(math.Float64bits(math.Inf(-1))), b.text("-Inf")))
	b.check(fmt.Sprintf("fmt_is(%s, %s)", oakF64(math.Float64bits(math.NaN())), b.text("NaN")))
	b.check(fmt.Sprintf("fmt_is(%s, %s)", oakF64(0x7FF0000000000001), b.text("NaN")))
	b.check(fmt.Sprintf("fmt32_is(%s, %s)", oakF32(math.Float32bits(float32(math.Inf(1)))), b.text("+Inf")))
	for _, s := range []string{"inf", "+Inf", "INFINITY", "+infinity", "Infinity"} {
		b.check(fmt.Sprintf("parse_is(%s, u64(%d))", b.text(s), math.Float64bits(math.Inf(1))))
	}
	for _, s := range []string{"-inf", "-Infinity", "-INF"} {
		b.check(fmt.Sprintf("parse_is(%s, u64(%d))", b.text(s), math.Float64bits(math.Inf(-1))))
	}
	for _, s := range []string{"nan", "NaN", "NAN"} {
		b.check(fmt.Sprintf("parse_nan(%s)", b.text(s)))
	}
	// Parsing: exact decimal inputs with hard rounding.
	for _, s := range floatHardParses {
		bits, code := goParse64(s)
		if code == 0 {
			b.check(fmt.Sprintf("parse_is(%s, u64(%d))", b.text(s), bits))
		} else {
			b.check(fmt.Sprintf("parse_code(%s) == u32(%d)", b.text(s), code))
			if code == 2 {
				b.check(fmt.Sprintf("parse_sat_is(%s, u64(%d))", b.text(s), bits))
			}
		}
		bits32, code32 := goParseBits(s, 32)
		if code32 == 0 {
			b.check(fmt.Sprintf("parse32_is(%s, u32(%d))", b.text(s), bits32))
		} else {
			b.check(fmt.Sprintf("parse32_code(%s) == u32(%d)", b.text(s), code32))
		}
	}
	// Destination too small: one byte short of the shortest spelling.
	for _, v := range []float64{0.1, 1e23, math.MaxFloat64, 5e-324, 100} {
		b.check(fmt.Sprintf("fmt_short(%s, u32(%d))", oakF64(math.Float64bits(v)), len(goShortest(v))-1))
	}
	runFloatChecks(t, "float_hard", b, true)
}

// floatLongPrelude checks the parse of a spelling too long for an array
// literal: lead, then count "0" bytes, then tail, assembled in a buffer. It
// imports the package alone, by name.
const floatLongPrelude = `import("float")

long_text: (dst: [*]u8, lead: []u8, count: u32, tail: []u8): u32 {
  n: u32 = u32(0)
  i: u32 = u32(0)
  while i < len(lead) {
    dst[n] = lead[i]
    n = n + u32(1)
    i = i + u32(1)
  }
  i = u32(0)
  while i < count {
    dst[n] = u8(48)
    n = n + u32(1)
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(tail) {
    dst[n] = tail[i]
    n = n + u32(1)
    i = i + u32(1)
  }
  n
}

long_parse_is: (lead: []u8, count: u32, tail: []u8, bits: u64): Bool {
  buffer: [100100]u8
  n: u32 = u32(0)
  true ? {
    dst: [*]u8 = span(&buffer)
    n = long_text(dst, lead, count, tail)
  }
  whole: []u8 = view(&buffer)
  r: Result[f64, float.FloatError] = float.float_parse(whole[u32(0):n])
  r ? | .Ok(v) => { u64_bits_f64(v) == bits } | .Err(e) => { false }
}

long_parse_sat_is: (lead: []u8, count: u32, tail: []u8, bits: u64): Bool {
  buffer: [100100]u8
  n: u32 = u32(0)
  true ? {
    dst: [*]u8 = span(&buffer)
    n = long_text(dst, lead, count, tail)
  }
  whole: []u8 = view(&buffer)
  r: Result[f64, float.FloatError] = float.float_parse_saturating(whole[u32(0):n])
  r ? | .Ok(v) => { u64_bits_f64(v) == bits } | .Err(e) => { false }
}

long_parse_code: (lead: []u8, count: u32, tail: []u8): u32 {
  buffer: [100100]u8
  n: u32 = u32(0)
  true ? {
    dst: [*]u8 = span(&buffer)
    n = long_text(dst, lead, count, tail)
  }
  whole: []u8 = view(&buffer)
  float.float_parse_failure(float.float_parse(whole[u32(0):n]))
}

long_parse32_is: (lead: []u8, count: u32, tail: []u8, bits: u32): Bool {
  buffer: [100100]u8
  n: u32 = u32(0)
  true ? {
    dst: [*]u8 = span(&buffer)
    n = long_text(dst, lead, count, tail)
  }
  whole: []u8 = view(&buffer)
  r: Result[f32, float.FloatError] = float.float_parse_f32(whole[u32(0):n])
  r ? | .Ok(v) => { u32_bits_f32(v) == bits } | .Err(e) => { false }
}

long_parse32_code: (lead: []u8, count: u32, tail: []u8): u32 {
  buffer: [100100]u8
  n: u32 = u32(0)
  true ? {
    dst: [*]u8 = span(&buffer)
    n = long_text(dst, lead, count, tail)
  }
  whole: []u8 = view(&buffer)
  float.float_parse_failure_f32(float.float_parse_f32(whole[u32(0):n]))
}
`

// TestE2EStdlibFloatLongSpellings: the decimal point is placed by every
// digit and by the whole exponent, so a number is read exactly however long
// its spelling is. Each case is lead, a run of zeros and tail, compiled and
// interpreted. The expectation is the exact rational value: strconv is no
// reference for these (longSpelling), the last four cases apart.
func TestE2EStdlibFloatLongSpellings(t *testing.T) {
	skipInShort(t)
	cases := []struct {
		lead  string
		zeros int
		tail  string
	}{
		// Finding 4 of docs/notes/v1-review-2026-11/stdlib-text.md: integer
		// parts of 801 and more digits, which parsed as 0.1, 1e-101 and
		// 1.2345e-101 when the digits past the 800th were not counted.
		{"1", 800, "e-800"}, {"1", 900, "e-900"}, {"12345", 900, "e-900"}, {"1", 900, ".5e-900"},
		{"1", 1200, "E-1200"}, {"-1", 800, "e-801"},
		// The midpoint between 1e22 and the next double (ties to even) and a
		// digit past the 800th above it (rounds up); 2^53 + 1 the same.
		{"10000000000000001048576", 778, "e-778"}, {"10000000000000001048576", 800, "1e-801"},
		{"9007199254740993", 785, "e-785"}, {"9007199254740993", 784, "1e-785"},
		// The ends of the range: the largest double and the first spelling
		// past it, the smallest subnormal and the two sides of half of it,
		// then the largest f32 from just under its midpoint to overflow, and
		// the smallest f32 subnormal.
		{"17976931348623157", 900, "e-608"}, {"17976931348623159", 900, "e-608"},
		{"49", 900, "e-1225"}, {"24703282292062327", 900, "e-1240"}, {"24703282292062328", 900, "e-1240"},
		{"34028235677973366", 900, "e-878"}, {"14", 900, "e-946"},
		// A six-digit exponent against ten thousand zeros, where reading
		// only its first five digits gives 0.1 and 1 for 1e-90001 and
		// 1e90000; then a hundred thousand zeros either side of the point.
		{"1", 9999, "e-100000"}, {"0.", 9999, "1e100000"},
		{"1", 100000, "e-100000"}, {"0.", 100000, "1e100001"},
		{"123", 99999, "e-100000"}, {"-0.", 100000, "25e100000"},
		{"9007199254740993", 99984, "1e-99985"},
		// An exponent no digit count can offset decides alone, at the
		// widths where an accumulator would wrap and past every width.
		{"1", 0, "e4294967296"}, {"1", 0, "e-4294967296"},
		{"1", 0, "e1099511627776"}, {"1", 0, "e-1099511627776"},
		{"1", 0, "e18446744073709551616"}, {"1", 0, "e-18446744073709551616"},
		{"1", 100000, "e-99999999999999999999"}, {"0.", 100000, "1e99999999999999999999"},
		{"0", 100000, "e99999999999999999999"},
		// An exponent has one sign: "1e+-5" is not 1e-5.
		{"1e+", 0, "-5"}, {"1e-", 0, "+5"}, {"1e+", 0, "+5"}, {"1e-", 0, "-5"},
	}
	b := &floatChecks{prelude: floatLongPrelude}
	for _, c := range cases {
		s := c.lead + strings.Repeat("0", c.zeros) + c.tail
		bits, code := goParse64(s)
		if code == 0 {
			b.check(fmt.Sprintf("long_parse_is(%s, u32(%d), %s, u64(%d))", b.text(c.lead), c.zeros, b.text(c.tail), bits))
		} else {
			b.check(fmt.Sprintf("long_parse_code(%s, u32(%d), %s) == u32(%d)", b.text(c.lead), c.zeros, b.text(c.tail), code))
		}
		if code == 2 {
			b.check(fmt.Sprintf("long_parse_sat_is(%s, u32(%d), %s, u64(%d))", b.text(c.lead), c.zeros, b.text(c.tail), bits))
		}
		bits32, code32 := goParseBits(s, 32)
		if code32 == 0 {
			b.check(fmt.Sprintf("long_parse32_is(%s, u32(%d), %s, u32(%d))", b.text(c.lead), c.zeros, b.text(c.tail), bits32))
		} else {
			b.check(fmt.Sprintf("long_parse32_code(%s, u32(%d), %s) == u32(%d)", b.text(c.lead), c.zeros, b.text(c.tail), code32))
		}
	}
	runFloatChecks(t, "float_long", b, true)
}

// TestE2EStdlibFloatQualifiedImport: the package through the module loader.
func TestE2EStdlibFloatQualifiedImport(t *testing.T) {
	src := `package main
import("float")
main: (): i32 {
  out: [32]u8
  n: u32 = 0
  true ? {
    dst: [*]u8 = span(&out)
    n = float.float_written(float.float_format(dst, 0.1))
  }
  whole: []u8 = view(&out)
  back: f64 = float.float_parse_value(float.float_parse(whole[u32(0):n]), 7.0)
  n == u32(3) && back == 0.1 && float.float_error_code(.InvalidSyntax) == u32(1) ? { 42 } | { 0 }
}
`
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/float_qualified\noak 0.1.0\n",
		"main.oak": src,
	})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}

// floatDiffPrelude: one compiled program prints every result, one per line
// (text for formats, 16 hex digits for parsed bits, "!<code>" for errors).
const floatDiffPrelude = `import(std)
putchar: (ch: c.Int): c.Int = c.extern("putchar")

emit_bytes: (src: []u8): () {
  i: u32 = 0
  while i < len(src) {
    _ = putchar(c.Int(i32_bits_u32(u32(src[i]))))
    i = i + 1
  }
  _ = putchar(c.Int(10))
}

emit_code: (code: u32): () {
  _ = putchar(c.Int(33))
  _ = putchar(c.Int(i32_bits_u32(u32(48) + code)))
  _ = putchar(c.Int(10))
}

emit_hex: (v: u64): () {
  shift: u64 = 64
  i: u32 = 0
  while i < 16 {
    shift = shift - 4
    d: u64 = (v >> shift) & 15
    ch: u64 = d < 10 ? d + 48 | d + 87
    _ = putchar(c.Int(i32_bits_u32(u32_trunc_u64(ch))))
    i = i + 1
  }
  _ = putchar(c.Int(10))
}

show: (r: Result[u32, FloatError], out: []u8): () {
  r ? | .Ok(n) => { emit_bytes(out[u32(0):n]) } | .Err(e) => { emit_code(float_error_code(e)) }
}

f64_all: (v: f64): () {
  out: [400]u8
  r0: Result[u32, FloatError] = .Ok(u32(0))
  r1: Result[u32, FloatError] = .Ok(u32(0))
  r2: Result[u32, FloatError] = .Ok(u32(0))
  r3: Result[u32, FloatError] = .Ok(u32(0))
  true ? {
    dst: [*]u8 = span(&out)
    r0 = float_format(dst, v)
  }
  show(r0, view(&out))
  true ? {
    dst2: [*]u8 = span(&out)
    r1 = float_format_fixed(dst2, v, u32(3))
  }
  show(r1, view(&out))
  true ? {
    dst3: [*]u8 = span(&out)
    r2 = float_format_exp(dst3, v, u32(6))
  }
  show(r2, view(&out))
  true ? {
    dst4: [*]u8 = span(&out)
    r3 = float_format_fixed(dst4, v, u32(0))
  }
  show(r3, view(&out))
}

f32_all: (v: f32): () {
  out: [64]u8
  r0: Result[u32, FloatError] = .Ok(u32(0))
  true ? {
    dst: [*]u8 = span(&out)
    r0 = float_format_f32(dst, v)
  }
  show(r0, view(&out))
}

p64: (text: []u8): () {
  r: Result[f64, FloatError] = float_parse(text)
  r ? | .Ok(v) => { emit_hex(u64_bits_f64(v)) } | .Err(e) => { emit_code(float_error_code(e)) }
}

p32: (text: []u8): () {
  r: Result[f32, FloatError] = float_parse_f32(text)
  r ? | .Ok(v) => { emit_hex(u64(u32_bits_f32(v))) } | .Err(e) => { emit_code(float_error_code(e)) }
}
`

// floatDiff collects expected lines alongside the Oak statements producing them.
type floatDiff struct {
	body     strings.Builder
	expected []string
	arrays   int
	cases    int
}

func (d *floatDiff) text(s string) string {
	d.arrays++
	name := fmt.Sprintf("s%d", d.arrays)
	fmt.Fprintf(&d.body, "  %s: [%d]u8 = %s\n", name, len(s), oakByteArrayLiteral([]byte(s)))
	return "view(&" + name + ")"
}

func (d *floatDiff) f64(bits uint64) {
	v := math.Float64frombits(bits)
	fmt.Fprintf(&d.body, "  f64_all(%s)\n", oakF64(bits))
	d.expected = append(d.expected, goShortest(v), goFixed(v, 3), goExp(v, 6), goFixed(v, 0))
	d.cases++
}

func (d *floatDiff) f32(bits uint32) {
	fmt.Fprintf(&d.body, "  f32_all(%s)\n", oakF32(bits))
	d.expected = append(d.expected, goShortest32(math.Float32frombits(bits)))
	d.cases++
}

func expectedParse(s string, size int) string {
	bits, code := goParseBits(s, size)
	if code != 0 {
		return fmt.Sprintf("!%d", code)
	}
	return fmt.Sprintf("%016x", bits)
}

func (d *floatDiff) parse(s string) {
	name := d.text(s)
	fmt.Fprintf(&d.body, "  p64(%s)\n  p32(%s)\n", name, name)
	d.expected = append(d.expected, expectedParse(s, 64), expectedParse(s, 32))
	d.cases++
}

func (d *floatDiff) run(t *testing.T, name string) {
	t.Helper()
	src := floatDiffPrelude + "\nmain: (): i32 {\n" + d.body.String() + "  0\n}\n"
	stdout, code, abnormal := buildAndRunOutput(t, name, src)
	if abnormal || code != 0 {
		t.Fatalf("%s: compiled program exited (%d, abnormal=%v)", name, code, abnormal)
	}
	lines := strings.Split(strings.TrimRight(stdout, "\n"), "\n")
	if len(lines) != len(d.expected) {
		t.Fatalf("%s: %d lines printed, %d expected", name, len(lines), len(d.expected))
	}
	mismatches := 0
	for i, want := range d.expected {
		if lines[i] != want {
			mismatches++
			if mismatches <= 10 {
				t.Errorf("%s: line %d: got %q, want %q", name, i, lines[i], want)
			}
		}
	}
	if mismatches > 0 {
		t.Fatalf("%s: %d of %d lines differ from the reference", name, mismatches, len(d.expected))
	}
}

// randomF64Bits draws bit patterns from several distributions so exponents
// near both ends, subnormals, and integers all appear; NaN is excluded (its
// text is checked in the hard cases and its payload is not comparable).
func randomF64Bits(rng *rand.Rand) uint64 {
	var bits uint64
	for {
		switch rng.Intn(6) {
		case 0:
			bits = rng.Uint64()
		case 1: // subnormal or tiny
			bits = rng.Uint64() & ((1 << 52) - 1)
			if rng.Intn(2) == 0 {
				bits |= 1 << 63
			}
		case 2: // moderate exponent, dense mantissa
			exp := uint64(1023 - 60 + rng.Intn(120))
			bits = exp<<52 | rng.Uint64()&((1<<52)-1)
		case 3: // integers and simple fractions
			v := float64(rng.Int63n(1<<53)) / float64(uint64(1)<<uint(rng.Intn(20)))
			bits = math.Float64bits(v)
		case 4: // powers of ten and neighbours
			p := rng.Intn(600) - 300
			v := math.Pow(10, float64(p))
			for k := rng.Intn(3); k > 0; k-- {
				v = math.Nextafter(v, math.Inf(1))
			}
			bits = math.Float64bits(v)
		default: // random exponent, sparse mantissa
			exp := uint64(rng.Intn(2046) + 1)
			bits = exp<<52 | uint64(rng.Intn(1<<20))<<32 | uint64(rng.Intn(4))
		}
		v := math.Float64frombits(bits)
		if !math.IsNaN(v) {
			return bits
		}
	}
}

func randomF32Bits(rng *rand.Rand) uint32 {
	for {
		var bits uint32
		switch rng.Intn(3) {
		case 0:
			bits = rng.Uint32()
		case 1:
			bits = rng.Uint32() & ((1 << 23) - 1)
		default:
			bits = math.Float32bits(float32(rng.Int63n(1<<24)) / float32(uint32(1)<<uint(rng.Intn(10))))
		}
		if !math.IsNaN(float64(math.Float32frombits(bits))) {
			return bits
		}
	}
}

// randomDecimal spells a random decimal: digits with an optional fraction
// and exponent, sometimes long enough to exercise truncation, sometimes
// exactly at a rounding boundary of a random double, sometimes with an
// integer part longer than the decimal keeps.
func randomDecimal(rng *rand.Rand) string {
	var sb strings.Builder
	switch rng.Intn(5) {
	case 0: // the exact midpoint between two doubles, to force the tie rule
		bits := randomF64Bits(rng)
		v := math.Float64frombits(bits)
		next := math.Nextafter(v, math.Inf(1))
		if math.IsInf(next, 0) || math.IsInf(v, 0) {
			return "1e308"
		}
		return exactMidpoint(v, next)
	case 1: // long digit strings
		if rng.Intn(2) == 0 {
			sb.WriteByte('-')
		}
		n := 1 + rng.Intn(60)
		for i := 0; i < n; i++ {
			sb.WriteByte(byte('0' + rng.Intn(10)))
		}
		if rng.Intn(2) == 0 {
			sb.WriteByte('.')
			m := rng.Intn(60)
			for i := 0; i < m; i++ {
				sb.WriteByte(byte('0' + rng.Intn(10)))
			}
		}
		if rng.Intn(2) == 0 {
			fmt.Fprintf(&sb, "e%d", rng.Intn(700)-350)
		}
		return sb.String()
	case 2: // short numbers around the ends of the range
		fmt.Fprintf(&sb, "%d.%de%d", rng.Intn(100), rng.Intn(1000), []int{-330, -324, -320, -310, -308, -300, 300, 305, 308, 309, 310, 38, 39, -38, -45, -46}[rng.Intn(16)])
		return sb.String()
	case 3: // an integer part of more than 800 digits and a negative exponent
		return randomLongInteger(rng)
	default: // a random double's shortest text with a digit appended
		s := goShortest(math.Float64frombits(randomF64Bits(rng)))
		if i := strings.IndexByte(s, 'e'); i >= 0 {
			return s[:i] + string(rune('0'+rng.Intn(10))) + s[i:]
		}
		return s + string(rune('0'+rng.Intn(10)))
	}
}

// randomLongInteger spells a number whose integer part has more than 800
// significant digits, so the decimal cannot keep them all, with the negative
// exponent that brings the value back to where the formats have values (or
// just past either end). The digits past the 800th must still count toward
// the magnitude (finding 4 of docs/notes/v1-review-2026-11/stdlib-text.md).
// Three shapes: a short head followed by zeros, which strconv's fast path
// decides; random digits throughout, which set the truncation flag; and the
// exact midpoint between two adjacent doubles padded with zeros, alone (the
// tie rule) or with a nonzero digit after the zeros (just above the tie).
func randomLongInteger(rng *rand.Rand) string {
	var sb strings.Builder
	if rng.Intn(4) == 0 {
		sb.WriteByte('-')
	}
	// place is the decimal exponent of the value, 0.d1d2... x 10^place: near
	// the f32 range half the time, across and past the f64 range otherwise.
	place := rng.Intn(96) - 50
	if rng.Intn(2) == 0 {
		place = rng.Intn(666) - 345
	}
	digit := func(low int) byte { return byte('0' + low + rng.Intn(10-low)) }
	switch rng.Intn(3) {
	case 0: // a head of up to 19 digits, then zeros
		head := 1 + rng.Intn(19)
		total := 801 + rng.Intn(400)
		sb.WriteByte(digit(1))
		for i := 1; i < head; i++ {
			sb.WriteByte(digit(0))
		}
		sb.WriteString(strings.Repeat("0", total-head))
		fmt.Fprintf(&sb, "e%d", place-total)
	case 1: // random digits, sometimes with a fraction
		total := 801 + rng.Intn(400)
		sb.WriteByte(digit(1))
		for i := 1; i < total; i++ {
			sb.WriteByte(digit(0))
		}
		if rng.Intn(3) == 0 {
			sb.WriteByte('.')
			for i := rng.Intn(30); i > 0; i-- {
				sb.WriteByte(digit(0))
			}
		}
		fmt.Fprintf(&sb, "e%d", place-total)
	default: // a midpoint, its point moved right past 800 digits
		v := math.Abs(math.Float64frombits(randomF64Bits(rng)))
		next := math.Nextafter(v, math.Inf(1))
		if math.IsInf(next, 0) {
			v, next = 1, math.Nextafter(1, 2)
		}
		whole, frac, _ := strings.Cut(exactMidpoint(v, next), ".")
		digits := strings.TrimLeft(whole+frac, "0")
		pad := max(0, 801-len(digits)) + rng.Intn(100)
		sb.WriteString(digits)
		sb.WriteString(strings.Repeat("0", pad))
		exponent := -len(frac) - pad
		if rng.Intn(2) == 0 {
			sb.WriteByte(digit(1))
			exponent--
		}
		fmt.Fprintf(&sb, "e%d", exponent)
	}
	return sb.String()
}

// exactMidpoint spells (v + next) / 2 exactly: the denominator is a power of
// two, so the decimal expansion is finite and FloatString with as many
// places as that power is exact (over a thousand digits near the subnormal
// range, which also exercises the parser's truncation flag).
func exactMidpoint(v, next float64) string {
	sum := new(big.Rat).Add(new(big.Rat).SetFloat64(v), new(big.Rat).SetFloat64(next))
	mid := sum.Quo(sum, big.NewRat(2, 1))
	places := mid.Denom().BitLen() - 1
	return mid.FloatString(places)
}

func TestE2EStdlibFloatDifferential(t *testing.T) {
	skipInShort(t)
	rng := rand.New(rand.NewSource(20260911))
	const perProgram = 400
	// Formatting of random f64 bit patterns and parsing of their shortest text.
	for chunk := 0; chunk < 6; chunk++ {
		d := &floatDiff{}
		for i := 0; i < perProgram; i++ {
			bits := randomF64Bits(rng)
			d.f64(bits)
			d.parse(goShortest(math.Float64frombits(bits)))
		}
		d.run(t, fmt.Sprintf("float_diff_f64_%d", chunk))
	}
	// f32 shortest text and its parse.
	for chunk := 0; chunk < 3; chunk++ {
		d := &floatDiff{}
		for i := 0; i < perProgram; i++ {
			bits := randomF32Bits(rng)
			d.f32(bits)
			d.parse(goShortest32(math.Float32frombits(bits)))
		}
		d.run(t, fmt.Sprintf("float_diff_f32_%d", chunk))
	}
	// Random decimal spellings, parsed at both sizes.
	for chunk := 0; chunk < 4; chunk++ {
		d := &floatDiff{}
		for i := 0; i < perProgram; i++ {
			d.parse(randomDecimal(rng))
		}
		d.run(t, fmt.Sprintf("float_diff_parse_%d", chunk))
	}
}

// TestFloatParseReferences: the exact reference is strconv wherever strconv
// is one, so an expectation is the same whichever computes it. The hard
// cases and thousands of the differential test's spellings are parsed both
// ways at both sizes. The generator's long integer parts must be what their
// name says; for those and the other spellings strconv is no reference for,
// the log reports how many this Go release reads otherwise than exactly.
func TestFloatParseReferences(t *testing.T) {
	rng := rand.New(rand.NewSource(20261129))
	spellings := append([]string(nil), floatHardParses...)
	for i := 0; i < 4000; i++ {
		spellings = append(spellings, randomDecimal(rng))
	}
	for i := 0; i < 400; i++ {
		s := randomLongInteger(rng)
		_, whole, _, expNeg, _, ok := splitDecimal(s)
		if !ok || len(strings.TrimLeft(whole, "0")) <= 800 || !expNeg {
			t.Fatalf("randomLongInteger spelled %.40q...: not a decimal with more than 800 integer digits and a negative exponent", s)
		}
		spellings = append(spellings, s)
	}
	agreed, long, misread := 0, 0, 0
	for _, s := range spellings {
		if _, _, _, _, _, ok := splitDecimal(s); !ok {
			continue // a rejected form or a special: strconv's alone
		}
		for _, size := range []int{64, 32} {
			exactBits, exactCode := exactParseBits(s, size)
			goBits, goCode := strconvParseBits(s, size)
			same := exactBits == goBits && exactCode == goCode
			switch {
			case longSpelling(s):
				long++
				if !same {
					misread++
				}
			case same:
				agreed++
			default:
				t.Errorf("%.60q (%d bytes) as f%d: exact value %016x code %d, strconv %016x code %d", s, len(s), size, exactBits, exactCode, goBits, goCode)
			}
		}
	}
	if agreed < 4000 || long < 800 {
		t.Fatalf("%d results compared and %d of long spellings: the corpus is too small to mean anything", agreed, long)
	}
	t.Logf("%d results agree with strconv; of %d results for long spellings, strconv (%s) differs from the exact value on %d", agreed, long, runtime.Version(), misread)
}

func splitMix64Next(state *uint64) uint64 {
	*state += 0x9E3779B97F4A7C15
	z := *state
	z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9
	z = (z ^ (z >> 27)) * 0x94D049BB133111EB
	return z ^ (z >> 31)
}

// TestE2EStdlibFloatFastPathStress verifies the Clinger, Eisel-Lemire, and
// Schubfach fast paths against Go strconv across 5,000+ seeded random f64 bit
// patterns, 5,000+ seeded random f32 bit patterns, every power-of-two boundary
// and its +-1 ULP neighbors for both widths, and classic parse/format torture
// cases (exact ties, subnormals, range ends, >800-digit inputs, specials, and
// malformed spellings).
func TestE2EStdlibFloatFastPathStress(t *testing.T) {
	skipInShort(t)

	// Part A: 5,000 seeded random f64 + 5,000 seeded random f32 + every
	// power-of-two boundary (+-1 ULP) formatted byte-for-byte against Go
	// strconv and round-tripped back through float_parse / float_parse_f32.
	const randCount = 5000
	var wantLines []string

	// Mirror the exact Oak PRNG sequence to generate expected outputs.
	state := uint64(0x20261129A5A5F0F0)
	addF64 := func(bits uint64) {
		v := math.Float64frombits(bits)
		wantLines = append(wantLines, goShortest(v))
	}
	addF32 := func(bits uint32) {
		v := math.Float32frombits(bits)
		wantLines = append(wantLines, goShortest32(v))
	}

	// Specials and subnormal edges (f64).
	for _, b := range []uint64{
		0, 1 << 63, 1, 2, 3, 4, 5, (1 << 52) - 2, (1 << 52) - 1,
		0x7FF0000000000000, 0xFFF0000000000000,
	} {
		addF64(b)
	}
	// All f64 normal power-of-two boundaries and +-1 ULP neighbors (exp 1..2046).
	for exp := uint64(1); exp <= 2046; exp++ {
		base := exp << 52
		addF64(base - 1)
		addF64(base)
		addF64(base + 1)
	}
	// 5,000 structured random f64 bit patterns.
	for i := uint64(0); i < randCount; i++ {
		r := splitMix64Next(&state)
		var b uint64
		switch i % 5 {
		case 0: // arbitrary bits (avoiding NaN)
			b = r
			if ((b >> 52) & 0x7FF) == 0x7FF {
				b = (b & ^(uint64(0x7FF) << 52)) | (uint64(1023) << 52)
			}
		case 1: // subnormals
			b = (r & ((1 << 52) - 1)) | (r & (1 << 63))
		case 2: // moderate exponents
			exp := uint64(960) + (r % 128)
			b = (r & (1 << 63)) | (exp << 52) | (r & ((1 << 52) - 1))
		case 3: // upper boundary near 2^53-1
			exp := uint64(1) + (r % 2046)
			b = (r & (1 << 63)) | (exp << 52) | (((1 << 52) - 1) - (r & 7))
		default: // sparse mantissas across full exponent range
			exp := uint64(1) + (r % 2046)
			b = (r & (1 << 63)) | (exp << 52) | ((r & 0xFFFFF) << 32) | (r & 3)
		}
		addF64(b)
	}

	// Specials and subnormal edges (f32).
	for _, b := range []uint32{
		0, 1 << 31, 1, 2, 3, (1 << 23) - 2, (1 << 23) - 1,
		0x7F800000, 0xFF800000,
	} {
		addF32(b)
	}
	// All f32 normal power-of-two boundaries and +-1 ULP neighbors (exp 1..254).
	for exp := uint32(1); exp <= 254; exp++ {
		base := exp << 23
		addF32(base - 1)
		addF32(base)
		addF32(base + 1)
	}
	// 5,000 structured random f32 bit patterns.
	for i := uint64(0); i < randCount; i++ {
		r := splitMix64Next(&state)
		r32 := uint32(r)
		var b uint32
		switch i % 4 {
		case 0: // arbitrary bits (avoiding NaN)
			b = r32
			if ((b >> 23) & 0xFF) == 0xFF {
				b = (b & ^(uint32(0xFF) << 23)) | (uint32(127) << 23)
			}
		case 1: // subnormals
			b = (r32 & ((1 << 23) - 1)) | (r32 & (1 << 31))
		case 2: // moderate exponents
			exp := uint32(96) + (r32 % 64)
			b = (r32 & (1 << 31)) | (exp << 23) | (r32 & ((1 << 23) - 1))
		default: // upper boundary near 2^24-1
			exp := uint32(1) + (r32 % 254)
			b = (r32 & (1 << 31)) | (exp << 23) | (((1 << 23) - 1) - (r32 & 7))
		}
		addF32(b)
	}

	stressSrc := `import(std)
putchar: (ch: c.Int): c.Int = c.extern("putchar")

emit_line: (src: []u8): () {
  i: u32 = u32(0)
  while i < len(src) {
    _ = putchar(c.Int(i32_bits_u32(u32(src[i]))))
    i = i + u32(1)
  }
  _ = putchar(c.Int(10))
}

emit_rt_fail: (): () {
  _ = putchar(c.Int(33))
  _ = putchar(c.Int(82))
  _ = putchar(c.Int(84))
  _ = putchar(c.Int(10))
}

sm_step: (st: u64): u64 = st + u64(0x9E3779B97F4A7C15)

sm_mix: (st: u64): u64 {
  z: u64 = (st ^ (st >> u64(30))) * u64(0xBF58476D1CE4E5B9)
  z = (z ^ (z >> u64(27))) * u64(0x94D049BB133111EB)
  z ^ (z >> u64(31))
}

check_f64: (bits: u64): () {
  out: [32]u8
  n: u32 = u32(0)
  ok: Bool = false
  true ? {
    dst: [*]u8 = span(&out)
    r: Result[u32, FloatError] = float_format(dst, f64_bits_u64(bits))
    ok = float_ok(r)
    n = float_written(r)
  }
  whole: []u8 = view(&out)
  txt: []u8 = whole[u32(0):n]
  rt_ok: Bool = false
  ok ? {
    p: Result[f64, FloatError] = float_parse(txt)
    rt_ok = p ? | .Ok(v) => u64_bits_f64(v) == bits | .Err(e) => false
  }
  rt_ok ? { emit_line(txt) } | { emit_rt_fail() }
}

check_f32: (bits: u32): () {
  out: [32]u8
  n: u32 = u32(0)
  ok: Bool = false
  true ? {
    dst: [*]u8 = span(&out)
    r: Result[u32, FloatError] = float_format_f32(dst, f32_bits_u32(bits))
    ok = float_ok(r)
    n = float_written(r)
  }
  whole: []u8 = view(&out)
  txt: []u8 = whole[u32(0):n]
  rt_ok: Bool = false
  ok ? {
    p: Result[f32, FloatError] = float_parse_f32(txt)
    rt_ok = p ? | .Ok(v) => u32_bits_f32(v) == bits | .Err(e) => false
  }
  rt_ok ? { emit_line(txt) } | { emit_rt_fail() }
}

main: (): i32 {
  st: u64 = u64(0x20261129A5A5F0F0)
  check_f64(u64(0))
  check_f64(u64(0x8000000000000000))
  check_f64(u64(1))
  check_f64(u64(2))
  check_f64(u64(3))
  check_f64(u64(4))
  check_f64(u64(5))
  check_f64(u64(4503599627370494))
  check_f64(u64(4503599627370495))
  check_f64(u64(0x7FF0000000000000))
  check_f64(u64(0xFFF0000000000000))
  exp: u64 = u64(1)
  while exp <= u64(2046) {
    base: u64 = exp << u64(52)
    check_f64(base - u64(1))
    check_f64(base)
    check_f64(base + u64(1))
    exp = exp + u64(1)
  }
  i: u64 = u64(0)
  while i < u64(5000) {
    st = sm_step(st)
    r: u64 = sm_mix(st)
    m: u64 = i % u64(5)
    b: u64 = u64(0)
    m == u64(0) ? {
      b = r
      ((b >> u64(52)) & u64(0x7FF)) == u64(0x7FF) ? {
        b = (b & u64(0x800FFFFFFFFFFFFF)) | (u64(1023) << u64(52))
      }
    } | m == u64(1) ? {
      b = (r & u64(0x000FFFFFFFFFFFFF)) | (r & u64(0x8000000000000000))
    } | m == u64(2) ? {
      e2: u64 = u64(960) + (r % u64(128))
      b = (r & u64(0x8000000000000000)) | (e2 << u64(52)) | (r & u64(0x000FFFFFFFFFFFFF))
    } | m == u64(3) ? {
      e3: u64 = u64(1) + (r % u64(2046))
      b = (r & u64(0x8000000000000000)) | (e3 << u64(52)) | (u64(0x000FFFFFFFFFFFFF) - (r & u64(7)))
    } | {
      e4: u64 = u64(1) + (r % u64(2046))
      b = (r & u64(0x8000000000000000)) | (e4 << u64(52)) | ((r & u64(0xFFFFF)) << u64(32)) | (r & u64(3))
    }
    check_f64(b)
    i = i + u64(1)
  }
  check_f32(u32(0))
  check_f32(u32(0x80000000))
  check_f32(u32(1))
  check_f32(u32(2))
  check_f32(u32(3))
  check_f32(u32(8388606))
  check_f32(u32(8388607))
  check_f32(u32(0x7F800000))
  check_f32(u32(0xFF800000))
  exp32: u32 = u32(1)
  while exp32 <= u32(254) {
    base32: u32 = exp32 << u32(23)
    check_f32(base32 - u32(1))
    check_f32(base32)
    check_f32(base32 + u32(1))
    exp32 = exp32 + u32(1)
  }
  j: u64 = u64(0)
  while j < u64(5000) {
    st = sm_step(st)
    r32: u32 = u32_trunc_u64(sm_mix(st))
    m32: u64 = j % u64(4)
    b32: u32 = u32(0)
    m32 == u64(0) ? {
      b32 = r32
      ((b32 >> u32(23)) & u32(0xFF)) == u32(0xFF) ? {
        b32 = (b32 & u32(0x807FFFFF)) | (u32(127) << u32(23))
      }
    } | m32 == u64(1) ? {
      b32 = (r32 & u32(0x007FFFFF)) | (r32 & u32(0x80000000))
    } | m32 == u64(2) ? {
      e32: u32 = u32(96) + (r32 % u32(64))
      b32 = (r32 & u32(0x80000000)) | (e32 << u32(23)) | (r32 & u32(0x007FFFFF))
    } | {
      e33: u32 = u32(1) + (r32 % u32(254))
      b32 = (r32 & u32(0x80000000)) | (e33 << u32(23)) | (u32(0x007FFFFF) - (r32 & u32(7)))
    }
    check_f32(b32)
    j = j + u64(1)
  }
  i32(0)
}
`
	stdout, code, abnormal := buildAndRunOutput(t, "float_fast_stress_bits", stressSrc)
	if abnormal || code != 0 {
		t.Fatalf("float_fast_stress_bits exited (%d, abnormal=%v)", code, abnormal)
	}
	lines := strings.Split(strings.TrimRight(stdout, "\n"), "\n")
	if len(lines) != len(wantLines) {
		t.Fatalf("float_fast_stress_bits: %d lines printed, %d expected", len(lines), len(wantLines))
	}
	mismatches := 0
	for i, want := range wantLines {
		if lines[i] != want {
			mismatches++
			if mismatches <= 10 {
				t.Errorf("float_fast_stress_bits line %d: got %q, want %q", i, lines[i], want)
			}
		}
	}
	if mismatches > 0 {
		t.Fatalf("float_fast_stress_bits: %d of %d lines differed", mismatches, len(wantLines))
	}

	// Part B: Classic Eisel-Lemire / Clinger / Schubfach parse torture cases
	// (ties to even/odd, exact 768-digit and 1075-digit subnormal/normal
	// midpoints, truncated mantissas, Clinger edges, overflow midpoints,
	// >800-digit integer parts, specials, and malformed spellings).
	minNormMid := exactMidpoint(math.Float64frombits((1<<52)-1), math.Float64frombits(1<<52))
	minSubMid := exactMidpoint(0, math.SmallestNonzeroFloat64)
	maxF64Mid := "1.7976931348623158079372897140530230716608986575267996662364053632e308"
	maxF64Above := "1.79769313486231580793728971405302307166089865752679966623640536321e308"
	maxF32Mid := "3.40282356779733661637539395458142568448e38"
	maxF32Above := "3.402823567797336616375393954581425684481e38"
	tortureParses := []string{
		// Exact ties to even & odd (f64 and f32) and truncated just above tie.
		"9007199254740992.5", "9007199254740993.5",
		"9007199254740992.50000000000000000001", "9007199254740992.49999999999999999999",
		"16777216.5", "16777217.5", "16777216.50000000000000000001", "16777216.49999999999999999999",
		// Clinger boundaries (2^53-1, 10^+-22; 2^24-1, 10^+-10).
		"9007199254740991e22", "9007199254740991e-22", "9007199254740992e22",
		"9007199254740991e23", "9007199254740991e-23", "9007199254740991e0",
		"16777215e10", "16777215e-10", "16777216e10", "16777215e11", "16777215e-11",
		// Famous Eisel-Lemire 128-bit halfway & second-word cases.
		"73177701707893310e15", "144115188075855873e-1", "18014398509481985e-54",
		"36028797018963969e-55", "72057594037927937e-56", "18014398509481984e-2",
		"9223372036854775807", "9223372036854775808", "18446744073709551615",
		"9999999999999999999", "9999999999999999999e-340", "9999999999999999999e289",
		"9999999999999999999e290", "1000000000000000000e-342", "2470328229206232721e-342",
		// Exact subnormal/normal/overflow midpoints and +1 ULP past them.
		minNormMid, minNormMid + "1", minSubMid, minSubMid + "1",
		maxF64Mid, maxF64Above, maxF32Mid, maxF32Above,
		"2.2250738585072011e-308", "2.2250738585072012e-308", "2.2250738585072014e-308",
		"1.7976931348623157e308", "1.7976931348623158e308", "1.7976931348623159e308",
		"1e-320", "5e-324", "4.9406564584124654e-324", "2.4703282292062327e-324", "2.4703282292062328e-324",
		"1.1754942106924411e-38", "1.1754942807573643e-38", "1.1754943508222875e-38",
		"1.401298464324817e-45", "7.006492321624085e-46", "7.006492321624086e-46",
		// 30+ digit mantissas and >800-digit integer parts.
		"3.141592653589793238462643383279", "-3.1415926535897932384626433832795028841971",
		"1" + strings.Repeat("0", 850) + "e-850",
		"10000000000000001048576" + strings.Repeat("0", 785) + "e-785",
		// Negative zero, specials, and invalid spellings.
		"-0", "-0.0", "-0e999999", "+0.000", "0e-999999",
		"inf", "+Inf", "-inf", "Infinity", "-INFINITY",
		"", ".", "+", "-", "+.", "-.", "1e", "1e+", "1e-", "1e+-5", "1e-+5", "1e++5", "1e--5",
		"1.2.3", "1e5e5", "1e999999", "-1e999999", "1e-999999", " 1", "1 ", "1_0", "0x1p0",
		"infx", "+nan", "-nan", "nan0", "infinity1",
	}
	// Add powers of 10 across the full exponent range.
	for _, e := range []int{-325, -324, -323, -320, -309, -308, -307, -46, -45, -44, -38, -23, -22, -10, -5, -4, 0, 5, 6, 10, 22, 23, 38, 39, 307, 308, 309} {
		tortureParses = append(tortureParses, fmt.Sprintf("1e%d", e), fmt.Sprintf("-1e%d", e))
	}

	d := &floatDiff{}
	for _, s := range tortureParses {
		d.parse(s)
	}
	d.run(t, "float_fast_stress_parse")
}

