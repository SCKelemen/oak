package compiler

// An integer rounds once to a float (docs/spec/20-types.md section 11,
// `fN_round_iM`: round to nearest even, an integer not exactly
// representable rounding like any other value). The inputs are 64-bit
// integers where rounding to f64 and then to f32 differs from rounding
// once, the ties beside them, and the extremes. Each is converted at run
// time and in a global's constant initializer, which the C backend folds
// through the interpreter (codegen/global_folds.go, GlobalFolds.scalar). The
// compiled program and the interpreter must give math/big's exact rounding
// on both roads; the interpreter rounded through float64 and gave
// 0x5f000000 for f32_round_u64(0x8000008000000001), and so did the
// compiled global, where the program computes 0x5f000001 at run time.

import (
	"fmt"
	"math"
	"math/big"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// roundedIntegerBits is the integer v (its bits, signed or not) rounded once
// to nearest even at the float width, as that width's bit pattern.
func roundedIntegerBits(v uint64, signed bool, width int) uint64 {
	f := new(big.Float).SetMode(big.ToNearestEven)
	if width == 32 {
		f.SetPrec(24)
	} else {
		f.SetPrec(53)
	}
	if signed {
		f.SetInt64(int64(v))
	} else {
		f.SetUint64(v)
	}
	if width == 32 {
		x, _ := f.Float32()
		return uint64(math.Float32bits(x))
	}
	x, _ := f.Float64()
	return math.Float64bits(x)
}

func TestDifferentialIntegerToFloatRoundsOnce(t *testing.T) {
	type conversion struct {
		value  uint64
		signed bool
		width  int
	}
	var cases []conversion
	for k := 54; k <= 63; k++ {
		above := uint64(1)<<k | uint64(1)<<(k-24) | 1
		tie := uint64(1)<<k | uint64(1)<<(k-24)
		for _, width := range []int{32, 64} {
			cases = append(cases, conversion{above, false, width}, conversion{tie, false, width})
			if k <= 62 {
				cases = append(cases, conversion{-above, true, width}, conversion{-tie, true, width})
			}
		}
	}
	for _, width := range []int{32, 64} {
		cases = append(cases,
			conversion{math.MaxUint64, false, width},
			conversion{1<<24 + 1, false, width},
			conversion{1<<53 + 1, false, width},
			conversion{1 << 63, true, width},
			conversion{math.MaxInt64, true, width})
	}
	// The double rounding is real on the inputs chosen for it.
	if got := roundedIntegerBits(0x8000008000000001, false, 32); got != 0x5f000001 {
		t.Fatalf("reference: f32 of 0x8000008000000001 is %#x, want 0x5f000001", got)
	}

	var src strings.Builder
	src.WriteString(`putchar: (ch: c.Int): c.Int = c.extern("putchar")

hex: (v: u64): () {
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

`)
	convert := func(c conversion, x string) string {
		switch {
		case c.width == 32 && c.signed:
			return "u64(u32_bits_f32(f32_round_i64(i64_bits_u64(" + x + "))))"
		case c.width == 32:
			return "u64(u32_bits_f32(f32_round_u64(" + x + ")))"
		case c.signed:
			return "u64_bits_f64(f64_round_i64(i64_bits_u64(" + x + ")))"
		}
		return "u64_bits_f64(f64_round_u64(" + x + "))"
	}
	for k, c := range cases {
		fmt.Fprintf(&src, "case_%d: (x: u64): u64 = %s\n", k, convert(c, "x"))
		fmt.Fprintf(&src, "global_%d: u64 = %s\n", k, convert(c, fmt.Sprintf("u64(0x%x)", c.value)))
	}
	src.WriteString("\nmain: (): i32 {\n")
	for k, c := range cases {
		fmt.Fprintf(&src, "  hex(case_%d(u64(0x%x)))\n", k, c.value)
	}
	for k := range cases {
		fmt.Fprintf(&src, "  hex(global_%d)\n", k)
	}
	src.WriteString("  0\n}\n")

	stdout, code, abnormal := buildAndRunOutput(t, "inttofloat", src.String())
	if abnormal || code != 0 {
		t.Fatalf("compiled program exited (%d, abnormal=%v)", code, abnormal)
	}
	lines := strings.Fields(stdout)
	if len(lines) != 2*len(cases) {
		t.Fatalf("compiled program printed %d results, want %d:\n%s", len(lines), 2*len(cases), stdout)
	}
	model, err := New().WithSource("inttofloat.oak", src.String()).Check().Get()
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
	for k, c := range cases {
		want := roundedIntegerBits(c.value, c.signed, c.width)
		compiled, err := strconv.ParseUint(lines[k], 16, 64)
		if err != nil {
			t.Fatalf("case %d: bad hex %q", k, lines[k])
		}
		call := parser.New(layout.New(scanner.New(fmt.Sprintf("case_%d(u64(0x%x))", k, c.value)))).ParseProgram()
		result := evaluator.Eval(call, env)
		integer, ok := result.(*object.Integer)
		if !ok {
			t.Fatalf("case %d returned %s", k, result.Inspect())
		}
		interpreted := uint64(integer.Value)
		folded, err := strconv.ParseUint(lines[len(cases)+k], 16, 64)
		if err != nil {
			t.Fatalf("global %d: bad hex %q", k, lines[len(cases)+k])
		}
		global := evaluator.Eval(parser.New(layout.New(scanner.New(fmt.Sprintf("global_%d", k)))).ParseProgram(), env)
		globalValue, ok := global.(*object.Integer)
		if !ok {
			t.Fatalf("global %d is %s", k, global.Inspect())
		}
		if compiled != want || interpreted != want || folded != want || uint64(globalValue.Value) != want {
			t.Errorf("f%d of %#x (signed %v): reference %#x; at run time compiled %#x, interpreter %#x; as a global compiled %#x, interpreter %#x", c.width, c.value, c.signed, want, compiled, interpreted, folded, uint64(globalValue.Value))
		}
	}
}

// A u128 rounds once to a float too (`f32_round_u128`, `f64_round_u128`):
// at run time and in a global's constant initializer, compiled and
// interpreted, to math/big's exact rounding of the 128-bit value, an
// overflow past the largest finite f32 to infinity. The interpreter had no
// case for a u128 operand, so a conversion failed there ("requires a u128
// operand, got U128"), a global's initializer did not fold, and the build
// refused a program vet accepted.
func TestDifferentialU128ToFloatRoundsOnce(t *testing.T) {
	type input struct{ hi, lo uint64 }
	inputs := []input{
		{0, 5},
		{1, 1},                           // 2^64 + 1
		{1 << 63, 1<<39 | 1},             // 2^127 + 2^103 + 1: above an f32 tie
		{1 << 63, 1 << 39},               // 2^127 + 2^103: an f32 tie, to even
		{1 << 36, 1<<12 | 1},             // 2^100 + 2^76 + 1
		{1 << 36, 1<<47 | 1},             // 2^100 + 2^47 + 1: above an f64 tie
		{math.MaxUint64, math.MaxUint64}, // 2^128 - 1: infinity as an f32
		{math.MaxUint64, 1 << 63},        // 2^128 - 2^63: past the f32 overflow threshold too
	}
	exact := func(in input, width int) uint64 {
		v := new(big.Int).SetUint64(in.hi)
		v.Lsh(v, 64)
		v.Or(v, new(big.Int).SetUint64(in.lo))
		f := new(big.Float).SetMode(big.ToNearestEven)
		if width == 32 {
			x, _ := f.SetPrec(24).SetInt(v).Float32()
			return uint64(math.Float32bits(x))
		}
		x, _ := f.SetPrec(53).SetInt(v).Float64()
		return math.Float64bits(x)
	}
	// Integer literals stop at 64 bits: the halves, joined.
	literal := func(in input) string {
		return fmt.Sprintf("((u128(u64(0x%x)) << u128(64)) | u128(u64(0x%x)))", in.hi, in.lo)
	}
	var src strings.Builder
	src.WriteString(`putchar: (ch: c.Int): c.Int = c.extern("putchar")

hex: (v: u64): () {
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

to32: (x: u128): u64 = u64(u32_bits_f32(f32_round_u128(x)))
to64: (x: u128): u64 = u64_bits_f64(f64_round_u128(x))
`)
	for k, in := range inputs {
		fmt.Fprintf(&src, "global32_%d: u64 = u64(u32_bits_f32(f32_round_u128(%s)))\n", k, literal(in))
		fmt.Fprintf(&src, "global64_%d: u64 = u64_bits_f64(f64_round_u128(%s))\n", k, literal(in))
	}
	src.WriteString("\nmain: (): i32 {\n")
	for k, in := range inputs {
		fmt.Fprintf(&src, "  hex(to32(%s))\n  hex(to64(%s))\n  hex(global32_%d)\n  hex(global64_%d)\n", literal(in), literal(in), k, k)
	}
	src.WriteString("  0\n}\n")
	stdout, code, abnormal := buildAndRunOutput(t, "u128tofloat", src.String())
	if abnormal || code != 0 {
		t.Fatalf("compiled program exited (%d, abnormal=%v)", code, abnormal)
	}
	lines := strings.Fields(stdout)
	if len(lines) != 4*len(inputs) {
		t.Fatalf("compiled program printed %d results, want %d:\n%s", len(lines), 4*len(inputs), stdout)
	}
	model, err := New().WithSource("u128tofloat.oak", src.String()).Check().Get()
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
	interpret := func(expr string) uint64 {
		result := evaluator.Eval(parser.New(layout.New(scanner.New(expr))).ParseProgram(), env)
		integer, ok := result.(*object.Integer)
		if !ok {
			t.Fatalf("%s returned %s", expr, result.Inspect())
		}
		return uint64(integer.Value)
	}
	for k, in := range inputs {
		for j, c := range []struct {
			what, expr string
			width      int
		}{
			{"f32 at run time", "to32(" + literal(in) + ")", 32},
			{"f64 at run time", "to64(" + literal(in) + ")", 64},
			{"f32 as a global", fmt.Sprintf("global32_%d", k), 32},
			{"f64 as a global", fmt.Sprintf("global64_%d", k), 64},
		} {
			want := exact(in, c.width)
			compiled, err := strconv.ParseUint(lines[4*k+j], 16, 64)
			if err != nil {
				t.Fatalf("bad hex %q", lines[4*k+j])
			}
			if interpreted := interpret(c.expr); compiled != want || interpreted != want {
				t.Errorf("%s of %s: reference %#x, compiled %#x, interpreter %#x", c.what, literal(in), want, compiled, interpreted)
			}
		}
	}
}
