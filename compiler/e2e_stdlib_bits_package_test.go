package compiler

import (
	"fmt"
	"math/bits"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/target"
)

// The bits package (docs/spec/74-bits.md) is checked against Go's math/bits:
// located assertions at the boundary values of every width, every u8 (and,
// compiled, every u16) operand, and a stream of structured random operands
// folded into one checksum that the Go reference computes independently.

var bitsWidths = []int{8, 16, 32, 64}

// bitsRotationCounts are the counts every rotation is checked at: zero, one,
// the count just below, at, and above each width, and the extremes of u32.
var bitsRotationCounts = []uint32{0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 128, 1 << 31, 1<<32 - 1}

func bitsMask(w int) uint64 {
	if w == 64 {
		return ^uint64(0)
	}
	return uint64(1)<<uint(w) - 1
}

func bitsRefCountOnes(w int, x uint64) uint64 {
	switch w {
	case 8:
		return uint64(bits.OnesCount8(uint8(x)))
	case 16:
		return uint64(bits.OnesCount16(uint16(x)))
	case 32:
		return uint64(bits.OnesCount32(uint32(x)))
	}
	return uint64(bits.OnesCount64(x))
}

func bitsRefLeadingZeros(w int, x uint64) uint64 {
	switch w {
	case 8:
		return uint64(bits.LeadingZeros8(uint8(x)))
	case 16:
		return uint64(bits.LeadingZeros16(uint16(x)))
	case 32:
		return uint64(bits.LeadingZeros32(uint32(x)))
	}
	return uint64(bits.LeadingZeros64(x))
}

func bitsRefTrailingZeros(w int, x uint64) uint64 {
	switch w {
	case 8:
		return uint64(bits.TrailingZeros8(uint8(x)))
	case 16:
		return uint64(bits.TrailingZeros16(uint16(x)))
	case 32:
		return uint64(bits.TrailingZeros32(uint32(x)))
	}
	return uint64(bits.TrailingZeros64(x))
}

func bitsRefBitLen(w int, x uint64) uint64 {
	switch w {
	case 8:
		return uint64(bits.Len8(uint8(x)))
	case 16:
		return uint64(bits.Len16(uint16(x)))
	case 32:
		return uint64(bits.Len32(uint32(x)))
	}
	return uint64(bits.Len64(x))
}

func bitsRefReverseBits(w int, x uint64) uint64 {
	switch w {
	case 8:
		return uint64(bits.Reverse8(uint8(x)))
	case 16:
		return uint64(bits.Reverse16(uint16(x)))
	case 32:
		return uint64(bits.Reverse32(uint32(x)))
	}
	return bits.Reverse64(x)
}

func bitsRefReverseBytes(w int, x uint64) uint64 {
	switch w {
	case 16:
		return uint64(bits.ReverseBytes16(uint16(x)))
	case 32:
		return uint64(bits.ReverseBytes32(uint32(x)))
	}
	return bits.ReverseBytes64(x)
}

// bitsRefRotate rotates left by count mod w; a right rotation is Go's
// negative count.
func bitsRefRotate(w int, x uint64, count uint32, right bool) uint64 {
	k := int(count % uint32(w))
	if right {
		k = -k
	}
	switch w {
	case 8:
		return uint64(bits.RotateLeft8(uint8(x), k))
	case 16:
		return uint64(bits.RotateLeft16(uint16(x), k))
	case 32:
		return uint64(bits.RotateLeft32(uint32(x), k))
	}
	return bits.RotateLeft64(x, k)
}

func bitsRefIsPowerOfTwo(x uint64) bool { return x != 0 && x&(x-1) == 0 }

// bitsRefNextPowerOfTwo is the least power of two at or above x, or false
// when it does not fit w bits.
func bitsRefNextPowerOfTwo(w int, x uint64) (uint64, bool) {
	if x <= 1 {
		return 1, true
	}
	n := bits.Len64(x - 1)
	if n >= w {
		return 0, false
	}
	return uint64(1) << uint(n), true
}

func bitsFlag(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

const (
	bitsChecksumOffset = uint64(14695981039346656037)
	bitsChecksumPrime  = uint64(1099511628211)
	bitsRandomSeed     = uint64(0x9E3779B97F4A7C15)
)

func bitsMix(acc, value uint64) uint64 { return (acc ^ value) * bitsChecksumPrime }

func bitsStep(s uint64) uint64 {
	s ^= s << 13
	s ^= s >> 7
	s ^= s << 17
	return s
}

func bitsRefUnary(acc uint64, w int, x uint64) uint64 {
	x &= bitsMask(w)
	acc = bitsMix(acc, bitsRefCountOnes(w, x))
	acc = bitsMix(acc, bitsRefLeadingZeros(w, x))
	acc = bitsMix(acc, bitsRefTrailingZeros(w, x))
	acc = bitsMix(acc, bitsRefBitLen(w, x))
	acc = bitsMix(acc, bitsRefReverseBits(w, x))
	if w > 8 {
		acc = bitsMix(acc, bitsRefReverseBytes(w, x))
	}
	acc = bitsMix(acc, bitsFlag(bitsRefIsPowerOfTwo(x)))
	if power, ok := bitsRefNextPowerOfTwo(w, x); ok {
		acc = bitsMix(bitsMix(acc, 1), power)
	} else {
		acc = bitsMix(acc, 2)
	}
	return acc
}

func bitsRefRotatePair(acc uint64, w int, x uint64, count uint32) uint64 {
	x &= bitsMask(w)
	acc = bitsMix(acc, bitsRefRotate(w, x, count, false))
	return bitsMix(acc, bitsRefRotate(w, x, count, true))
}

func bitsRefMulti(acc uint64, w int, a, b uint64, carry bool) uint64 {
	a &= bitsMask(w)
	b &= bitsMask(w)
	c := bitsFlag(carry)
	var sum, carryOut, difference, borrowOut, high, low uint64
	if w == 32 {
		s, co := bits.Add32(uint32(a), uint32(b), uint32(c))
		d, bo := bits.Sub32(uint32(a), uint32(b), uint32(c))
		h, l := bits.Mul32(uint32(a), uint32(b))
		sum, carryOut, difference, borrowOut, high, low = uint64(s), uint64(co), uint64(d), uint64(bo), uint64(h), uint64(l)
	} else {
		sum, carryOut = bits.Add64(a, b, c)
		difference, borrowOut = bits.Sub64(a, b, c)
		high, low = bits.Mul64(a, b)
	}
	for _, v := range []uint64{sum, carryOut, difference, borrowOut, high, low} {
		acc = bitsMix(acc, v)
	}
	return acc
}

// bitsRefSample folds every operation of every width over one operand pair.
func bitsRefSample(acc, v, other uint64, count uint32, carry bool) uint64 {
	for _, w := range bitsWidths {
		acc = bitsRefUnary(acc, w, v)
		acc = bitsRefRotatePair(acc, w, v, count)
	}
	acc = bitsRefMulti(acc, 32, v, other, carry)
	return bitsRefMulti(acc, 64, v, other, carry)
}

// bitsRefRandom mirrors the generated program's random loop: uniform words,
// words of a random bit length, and the neighborhood of a random power of
// two, which uniform words never reach.
func bitsRefRandom(iterations int) uint64 {
	state, acc := bitsRandomSeed, bitsChecksumOffset
	for n := 0; n < iterations; n++ {
		state = bitsStep(state)
		a := state
		state = bitsStep(state)
		b := state
		state = bitsStep(state)
		count := uint32(state >> 32)
		carry := state&1 == 1
		k := uint(count & 63)
		power := uint64(1) << k
		acc = bitsRefSample(acc, a, b, count, carry)
		acc = bitsRefSample(acc, a>>k, b, count, carry)
		acc = bitsRefSample(acc, power, b>>k, count, carry)
		acc = bitsRefSample(acc, power-1, power, count, carry)
		acc = bitsRefSample(acc, power+1, power-1, count, carry)
	}
	return acc
}

func bitsRefExhaustive(w int) uint64 {
	acc := bitsChecksumOffset
	for x := uint64(0); x <= bitsMask(w); x++ {
		acc = bitsRefUnary(acc, w, x)
		for _, count := range bitsRotationCounts {
			acc = bitsRefRotatePair(acc, w, x, count)
		}
	}
	return acc
}

func bitsBoundaryValues(w int) []uint64 {
	mask := bitsMask(w)
	top := uint64(1) << uint(w-1)
	alternating := uint64(0x5555555555555555) & mask
	return []uint64{0, 1, 2, 3, top - 1, top, top + 1, mask - 1, mask, alternating, ^alternating & mask, 0x80 & mask, 0x0102030405060708 & mask}
}

func bitsLit(w int, v uint64) string { return fmt.Sprintf("u%d(%d)", w, v) }

// bitsWide spells a value of width w as a u64.
func bitsWide(w int, expr string) string {
	if w == 64 {
		return expr
	}
	return "u64(" + expr + ")"
}

func bitsBool(b bool) string {
	if b {
		return "true"
	}
	return "false"
}

// qualifiedBitsProgram generates the test program: the located boundary
// assertions (when asked for), the exhaustive loops for the given widths,
// and `iterations` rounds of the random loop, each compared with the Go
// reference.
func qualifiedBitsProgram(boundaries bool, exhaustive []int, iterations int) string {
	var src strings.Builder
	src.WriteString(`package main

import("bits")

mix: (acc: u64, value: u64): u64 = (acc ^ value) * 1099511628211

flag: (b: Bool): u64 = b ? u64(1) | u64(0)

step: (s: u64): u64 {
  a: u64 = s ^ (s << 13)
  b: u64 = a ^ (a >> 7)
  b ^ (b << 17)
}

is_overflow: (reason: Overflow): Bool = reason ? | .Overflow => true

`)
	for _, w := range bitsWidths {
		fmt.Fprintf(&src, "next_power_u%d: (acc: u64, x: u%d): u64 = bits.next_power_of_two_u%d(x) ? | .Ok(power) => mix(mix(acc, u64(1)), %s) | .Err(reason) => mix(acc, u64(2))\n\n", w, w, w, bitsWide(w, "power"))
		fmt.Fprintf(&src, "next_power_is_u%d: (x: u%d, expected: u%d): Bool = bits.next_power_of_two_u%d(x) ? | .Ok(power) => power == expected | .Err(reason) => false\n\n", w, w, w, w)
		fmt.Fprintf(&src, "next_power_overflows_u%d: (x: u%d): Bool = bits.next_power_of_two_u%d(x) ? | .Ok(power) => false | .Err(reason) => is_overflow(reason)\n\n", w, w, w)
		fmt.Fprintf(&src, "unary_u%d: (acc: u64, x: u%d): u64 {\n  h: u64 = acc\n", w, w)
		for _, name := range []string{"count_ones", "leading_zeros", "trailing_zeros", "bit_len"} {
			fmt.Fprintf(&src, "  h = mix(h, u64(bits.%s_u%d(x)))\n", name, w)
		}
		fmt.Fprintf(&src, "  h = mix(h, %s)\n", bitsWide(w, fmt.Sprintf("bits.reverse_bits_u%d(x)", w)))
		if w > 8 {
			fmt.Fprintf(&src, "  h = mix(h, %s)\n", bitsWide(w, fmt.Sprintf("bits.reverse_bytes_u%d(x)", w)))
		}
		fmt.Fprintf(&src, "  h = mix(h, flag(bits.is_power_of_two_u%d(x)))\n  next_power_u%d(h, x)\n}\n\n", w, w)
		fmt.Fprintf(&src, "rotate_u%d: (acc: u64, x: u%d, count: u32): u64 =\n  mix(mix(acc, %s), %s)\n\n", w, w,
			bitsWide(w, fmt.Sprintf("bits.rotate_left_u%d(x, count)", w)), bitsWide(w, fmt.Sprintf("bits.rotate_right_u%d(x, count)", w)))
	}
	for _, w := range []int{32, 64} {
		fmt.Fprintf(&src, `multi_u%[1]d: (acc: u64, a: u%[1]d, b: u%[1]d, carry: Bool): u64 {
  sum: bits.SumU%[1]d = bits.add_carry_u%[1]d(a, b, carry)
  difference: bits.DifferenceU%[1]d = bits.sub_borrow_u%[1]d(a, b, carry)
  product: bits.ProductU%[1]d = bits.mul_wide_u%[1]d(a, b)
  h: u64 = mix(acc, %[2]s)
  h = mix(h, flag(sum.carry))
  h = mix(h, %[3]s)
  h = mix(h, flag(difference.borrow))
  h = mix(h, %[4]s)
  mix(h, %[5]s)
}

`, w, bitsWide(w, "sum.sum"), bitsWide(w, "difference.difference"), bitsWide(w, "product.high"), bitsWide(w, "product.low"))
	}
	src.WriteString(`sample: (acc: u64, v: u64, other: u64, count: u32, carry: Bool): u64 {
  h: u64 = acc
  h = unary_u8(h, u8_trunc_u64(v))
  h = rotate_u8(h, u8_trunc_u64(v), count)
  h = unary_u16(h, u16_trunc_u64(v))
  h = rotate_u16(h, u16_trunc_u64(v), count)
  h = unary_u32(h, u32_trunc_u64(v))
  h = rotate_u32(h, u32_trunc_u64(v), count)
  h = unary_u64(h, v)
  h = rotate_u64(h, v, count)
  h = multi_u32(h, u32_trunc_u64(v), u32_trunc_u64(other), carry)
  multi_u64(h, v, other, carry)
}

`)
	for _, w := range exhaustive {
		fmt.Fprintf(&src, "exhaustive_u%d: (): u64 {\n  h: u64 = %d\n  i: u32 = 0\n  while i < u32(%d) {\n    x: u%d = u%d_trunc_u32(i)\n    h = unary_u%d(h, x)\n", w, bitsChecksumOffset, uint64(1)<<uint(w), w, w, w)
		for _, count := range bitsRotationCounts {
			fmt.Fprintf(&src, "    h = rotate_u%d(h, x, u32(%d))\n", w, count)
		}
		src.WriteString("    i = i + u32(1)\n  }\n  h\n}\n\n")
	}
	fmt.Fprintf(&src, `random: (): u64 {
  state: u64 = %d
  h: u64 = %d
  n: u32 = 0
  while n < u32(%d) {
    state = step(state)
    a: u64 = state
    state = step(state)
    b: u64 = state
    state = step(state)
    count: u32 = u32_trunc_u64(state >> 32)
    carry: Bool = (state & 1) == 1
    k: u64 = u64(count & 63)
    power: u64 = u64(1) << k
    h = sample(h, a, b, count, carry)
    h = sample(h, a >> k, b, count, carry)
    h = sample(h, power, b >> k, count, carry)
    h = sample(h, power - 1, power, count, carry)
    h = sample(h, power + 1, power - 1, count, carry)
    n = n + u32(1)
  }
  h
}

`, bitsRandomSeed, bitsChecksumOffset, iterations)

	for _, w := range bitsWidths {
		if !boundaries {
			break
		}
		fmt.Fprintf(&src, "boundary_u%d: (): () {\n", w)
		values := bitsBoundaryValues(w)
		for _, x := range values {
			lit := bitsLit(w, x)
			fmt.Fprintf(&src, "  assert(bits.count_ones_u%d(%s) == u32(%d))\n", w, lit, bitsRefCountOnes(w, x))
			fmt.Fprintf(&src, "  assert(bits.leading_zeros_u%d(%s) == u32(%d))\n", w, lit, bitsRefLeadingZeros(w, x))
			fmt.Fprintf(&src, "  assert(bits.trailing_zeros_u%d(%s) == u32(%d))\n", w, lit, bitsRefTrailingZeros(w, x))
			fmt.Fprintf(&src, "  assert(bits.bit_len_u%d(%s) == u32(%d))\n", w, lit, bitsRefBitLen(w, x))
			fmt.Fprintf(&src, "  assert(bits.reverse_bits_u%d(%s) == %s)\n", w, lit, bitsLit(w, bitsRefReverseBits(w, x)))
			if w > 8 {
				fmt.Fprintf(&src, "  assert(bits.reverse_bytes_u%d(%s) == %s)\n", w, lit, bitsLit(w, bitsRefReverseBytes(w, x)))
			}
			fmt.Fprintf(&src, "  assert(bits.is_power_of_two_u%d(%s) == %s)\n", w, lit, bitsBool(bitsRefIsPowerOfTwo(x)))
			if power, ok := bitsRefNextPowerOfTwo(w, x); ok {
				fmt.Fprintf(&src, "  assert(next_power_is_u%d(%s, %s))\n", w, lit, bitsLit(w, power))
			} else {
				fmt.Fprintf(&src, "  assert(next_power_overflows_u%d(%s))\n", w, lit)
			}
		}
		for _, x := range []uint64{values[1], values[5], values[8], values[12]} {
			for _, count := range bitsRotationCounts {
				fmt.Fprintf(&src, "  assert(bits.rotate_left_u%d(%s, u32(%d)) == %s)\n", w, bitsLit(w, x), count, bitsLit(w, bitsRefRotate(w, x, count, false)))
				fmt.Fprintf(&src, "  assert(bits.rotate_right_u%d(%s, u32(%d)) == %s)\n", w, bitsLit(w, x), count, bitsLit(w, bitsRefRotate(w, x, count, true)))
			}
		}
		src.WriteString("}\n\n")
	}
	for _, w := range []int{32, 64} {
		if !boundaries {
			break
		}
		fmt.Fprintf(&src, "boundary_multi_u%d: (): () {\n", w)
		mask := bitsMask(w)
		operands := []uint64{0, 1, uint64(1) << uint(w-1), mask - 1, mask, 0x0123456789ABCDEF & mask}
		k := 0
		for _, a := range operands {
			for _, b := range operands {
				for _, carry := range []bool{false, true} {
					c := bitsFlag(carry)
					var sum, carryOut, difference, borrowOut uint64
					if w == 32 {
						s, co := bits.Add32(uint32(a), uint32(b), uint32(c))
						d, bo := bits.Sub32(uint32(a), uint32(b), uint32(c))
						sum, carryOut, difference, borrowOut = uint64(s), uint64(co), uint64(d), uint64(bo)
					} else {
						sum, carryOut = bits.Add64(a, b, c)
						difference, borrowOut = bits.Sub64(a, b, c)
					}
					fmt.Fprintf(&src, "  sum%d: bits.SumU%d = bits.add_carry_u%d(%s, %s, %s)\n", k, w, w, bitsLit(w, a), bitsLit(w, b), bitsBool(carry))
					fmt.Fprintf(&src, "  assert(sum%d.sum == %s && sum%d.carry == %s)\n", k, bitsLit(w, sum), k, bitsBool(carryOut == 1))
					fmt.Fprintf(&src, "  difference%d: bits.DifferenceU%d = bits.sub_borrow_u%d(%s, %s, %s)\n", k, w, w, bitsLit(w, a), bitsLit(w, b), bitsBool(carry))
					fmt.Fprintf(&src, "  assert(difference%d.difference == %s && difference%d.borrow == %s)\n", k, bitsLit(w, difference), k, bitsBool(borrowOut == 1))
					k++
				}
				var high, low uint64
				if w == 32 {
					h, l := bits.Mul32(uint32(a), uint32(b))
					high, low = uint64(h), uint64(l)
				} else {
					high, low = bits.Mul64(a, b)
				}
				fmt.Fprintf(&src, "  product%d: bits.ProductU%d = bits.mul_wide_u%d(%s, %s)\n", k, w, w, bitsLit(w, a), bitsLit(w, b))
				fmt.Fprintf(&src, "  assert(product%d.high == %s && product%d.low == %s)\n", k, bitsLit(w, high), k, bitsLit(w, low))
				k++
			}
		}
		src.WriteString("}\n\n")
	}

	src.WriteString("main: (): i32 {\n")
	if boundaries {
		for _, w := range bitsWidths {
			fmt.Fprintf(&src, "  boundary_u%d()\n", w)
		}
		src.WriteString("  boundary_multi_u32()\n  boundary_multi_u64()\n")
	}
	for _, w := range exhaustive {
		fmt.Fprintf(&src, "  assert(exhaustive_u%d() == u64(%d))\n", w, bitsRefExhaustive(w))
	}
	fmt.Fprintf(&src, "  assert(random() == u64(%d))\n  42\n}\n", bitsRefRandom(iterations))
	return src.String()
}

func bitsModule(t *testing.T, boundaries bool, exhaustive []int, iterations int) Compilation {
	t.Helper()
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/bits-test\noak 0.1.0\n",
		"main.oak": qualifiedBitsProgram(boundaries, exhaustive, iterations),
	})
	return New().WithPackageDir(root)
}

// Boundaries, every u8 operand, and a short random stream, through the
// interpreter and through the C backend at -O1 (the build default, where
// the bodies stay shift-and-mask sequences) and -O2 (where the C compiler
// selects the count, reverse, and rotate instructions).
func TestE2EStdlibBitsPackage(t *testing.T) {
	comp := bitsModule(t, true, []int{8}, 24)
	output, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, forbidden := range []string{
		"malloc(", "calloc(", "realloc(", "OAK_UNSUPPORTED",
		"oak_bytes__", "oak_strings__", "oak_json__", "oak_encoding__",
	} {
		if strings.Contains(output, forbidden) {
			t.Fatalf("qualified bits package emitted forbidden %q", forbidden)
		}
	}

	model, err := comp.Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	env := object.NewEnvironment()
	env.SetArithmeticWidths(model.TypeChecker.ArithmeticType)
	if result := evaluator.Eval(model.Tree.Root, env); result != nil {
		if evalErr, isErr := result.(*object.Error); isErr {
			t.Fatalf("interpreter error evaluating bits package: %s", evalErr.Message)
		}
	}
	call := parser.New(layout.New(scanner.New("main()"))).ParseProgram()
	result := evaluator.Eval(call, env)
	if evalErr, isErr := result.(*object.Error); isErr {
		t.Fatalf("interpreter error in main: %s", evalErr.Message)
	}
	integer, ok := result.(*object.Integer)
	if !ok || integer.Value != 42 {
		t.Fatalf("interpreter returned %s", result.Inspect())
	}

	for _, level := range []string{"-O0", "-O1", "-O2"} {
		if _, code, abnormal := buildAndRunFrom(t, "bits_package", comp, level); abnormal || code != 42 {
			t.Fatalf("compiled bits package at %s exited (%d, abnormal=%v)", level, code, abnormal)
		}
	}
}

// Every u8 and u16 operand at every rotation count, and a long random
// stream, compiled. The checksums are the Go reference's.
func TestE2EStdlibBitsPackageExhaustive(t *testing.T) {
	comp := bitsModule(t, false, []int{8, 16}, 20000)
	for _, level := range []string{"-O1", "-O2"} {
		if _, code, abnormal := buildAndRunFrom(t, "bits_exhaustive", comp, level); abnormal || code != 42 {
			t.Fatalf("exhaustive bits program at %s exited (%d, abnormal=%v)", level, code, abnormal)
		}
	}
}

// bitsNativeProgram calls every operation of every width once, straight
// from main, on an operand with a one bit in each byte.
func bitsNativeProgram() string {
	var src strings.Builder
	src.WriteString("package main\n\nimport(\"bits\")\n\n")
	for _, w := range bitsWidths {
		fmt.Fprintf(&src, "next_power_is_u%d: (x: u%d, expected: u%d): Bool = bits.next_power_of_two_u%d(x) ? | .Ok(power) => power == expected | .Err(reason) => false\n\n", w, w, w, w)
	}
	src.WriteString("main: (): i32 {\n")
	for _, w := range bitsWidths {
		x := uint64(0x0102030405060748) & bitsMask(w)
		lit := bitsLit(w, x)
		fmt.Fprintf(&src, "  assert(bits.count_ones_u%d(%s) == u32(%d))\n", w, lit, bitsRefCountOnes(w, x))
		fmt.Fprintf(&src, "  assert(bits.leading_zeros_u%d(%s) == u32(%d))\n", w, lit, bitsRefLeadingZeros(w, x))
		fmt.Fprintf(&src, "  assert(bits.trailing_zeros_u%d(%s) == u32(%d))\n", w, lit, bitsRefTrailingZeros(w, x))
		fmt.Fprintf(&src, "  assert(bits.bit_len_u%d(%s) == u32(%d))\n", w, lit, bitsRefBitLen(w, x))
		fmt.Fprintf(&src, "  assert(bits.reverse_bits_u%d(%s) == %s)\n", w, lit, bitsLit(w, bitsRefReverseBits(w, x)))
		if w > 8 {
			fmt.Fprintf(&src, "  assert(bits.reverse_bytes_u%d(%s) == %s)\n", w, lit, bitsLit(w, bitsRefReverseBytes(w, x)))
		}
		fmt.Fprintf(&src, "  assert(bits.rotate_left_u%d(%s, u32(%d)) == %s)\n", w, lit, w+3, bitsLit(w, bitsRefRotate(w, x, uint32(w+3), false)))
		fmt.Fprintf(&src, "  assert(bits.rotate_right_u%d(%s, u32(%d)) == %s)\n", w, lit, w+3, bitsLit(w, bitsRefRotate(w, x, uint32(w+3), true)))
		fmt.Fprintf(&src, "  assert(bits.is_power_of_two_u%d(%s) == %s)\n", w, lit, bitsBool(bitsRefIsPowerOfTwo(x)))
		power, _ := bitsRefNextPowerOfTwo(w, x)
		fmt.Fprintf(&src, "  assert(next_power_is_u%d(%s, %s))\n", w, lit, bitsLit(w, power))
	}
	sum32, carry32 := bits.Add32(0xFFFFFFF0, 0x1F, 1)
	difference32, borrow32 := bits.Sub32(3, 0xFFFFFFF0, 1)
	high32, low32 := bits.Mul32(0xFFFFFFF0, 0x12345678)
	sum64, carry64 := bits.Add64(0xFFFFFFFFFFFFFFF0, 0x1F, 1)
	difference64, borrow64 := bits.Sub64(3, 0xFFFFFFFFFFFFFFF0, 1)
	high64, low64 := bits.Mul64(0xFFFFFFFFFFFFFFF0, 0x123456789ABCDEF1)
	fmt.Fprintf(&src, `  sum32: bits.SumU32 = bits.add_carry_u32(u32(4294967280), u32(31), true)
  assert(sum32.sum == u32(%d) && sum32.carry == %s)
  difference32: bits.DifferenceU32 = bits.sub_borrow_u32(u32(3), u32(4294967280), true)
  assert(difference32.difference == u32(%d) && difference32.borrow == %s)
  product32: bits.ProductU32 = bits.mul_wide_u32(u32(4294967280), u32(305419896))
  assert(product32.high == u32(%d) && product32.low == u32(%d))
  sum64: bits.SumU64 = bits.add_carry_u64(u64(18446744073709551600), u64(31), true)
  assert(sum64.sum == u64(%d) && sum64.carry == %s)
  difference64: bits.DifferenceU64 = bits.sub_borrow_u64(u64(3), u64(18446744073709551600), true)
  assert(difference64.difference == u64(%d) && difference64.borrow == %s)
  product64: bits.ProductU64 = bits.mul_wide_u64(u64(18446744073709551600), u64(1311768467463790321))
  assert(product64.high == u64(%d) && product64.low == u64(%d))
  42
}
`, sum32, bitsBool(carry32 == 1), difference32, bitsBool(borrow32 == 1), high32, low32,
		sum64, bitsBool(carry64 == 1), difference64, bitsBool(borrow64 == 1), high64, low64)
	return src.String()
}

// The native AArch64 lane lowers every bits body and proves each emitted
// unit equal to its Oak body; the natively lowered program runs to the same
// result as the C one.
func TestE2EStdlibBitsPackageNative(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/bits-native\noak 0.1.0\n",
		"main.oak": bitsNativeProgram(),
	})
	comp := New().WithPackageDir(root)
	var infos []string
	native := comp.WithTarget(target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}).WithNativeBodies().WithNativeAsm().
		WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
			if d.Source == "native" {
				infos = append(infos, d.Message)
			}
		})
	if _, err := native.Check().Get(); err != nil {
		t.Fatalf("check: %v\n%s", err, strings.Join(infos, "\n"))
	}
	verdict := regexp.MustCompile(`asm unit bits__(\w+): (.*)`)
	proven := map[string]bool{}
	for _, info := range infos {
		match := verdict.FindStringSubmatch(info)
		if match == nil {
			continue
		}
		if !strings.HasPrefix(match[2], "proven equal to its Oak body") {
			t.Errorf("bits.%s is not proven: %s", match[1], match[2])
		}
		// The internal name doubles the letter after an underscore.
		proven[strings.ReplaceAll(match[1], "_u", "_")] = true
	}
	var missing []string
	for _, w := range bitsWidths {
		names := []string{"count_ones", "leading_zeros", "trailing_zeros", "bit_len", "reverse_bits", "rotate_left", "rotate_right", "is_power_of_two", "next_power_of_two"}
		if w > 8 {
			names = append(names, "reverse_bytes")
		}
		if w >= 32 {
			names = append(names, "add_carry", "sub_borrow", "mul_wide")
		}
		for _, name := range names {
			if function := fmt.Sprintf("%s_u%d", name, w); !proven[function] {
				missing = append(missing, function)
			}
		}
	}
	if len(missing) != 0 {
		t.Errorf("not lowered natively with a proven verdict: %v\n%s", missing, strings.Join(infos, "\n"))
	}
	if runtime.GOARCH != "arm64" {
		return
	}
	if _, code, abnormal := buildAndRunFrom(t, "bits_native", comp.WithNativeBodies().WithNativeAsm()); abnormal || code != 42 {
		t.Fatalf("natively lowered bits program exited (%d, abnormal=%v)", code, abnormal)
	}
	if _, code, abnormal := buildAndRunFrom(t, "bits_native_c", comp); abnormal || code != 42 {
		t.Fatalf("C-lowered bits program exited (%d, abnormal=%v)", code, abnormal)
	}
}

// The package builds freestanding for 32-bit Arm: Cortex-M4 (Armv7E-M) and
// Cortex-M0+ (Armv6-M, no CLZ, no long multiply), neither of which has a
// 128-bit integer. No libc header or allocator is involved; the 64-bit
// arithmetic is the C compiler's.
func TestE2EStdlibBitsPackageFreestanding32(t *testing.T) {
	code, err := bitsModule(t, true, []int{8}, 24).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	for _, cpu := range []struct{ triple, cpu string }{
		{"thumbv7em-none-eabi", "cortex-m4"},
		{"thumbv6m-none-eabi", "cortex-m0plus"},
	} {
		if ok, out := crossCompile(t, cpu.triple, cpu.cpu, code); !ok {
			t.Fatalf("%s build failed:\n%s", cpu.cpu, out)
		}
	}
}

// bits has no flat spelling: a program may import the legacy prelude and
// the package together and declare the package's short names itself.
func TestE2EStdlibBitsPackageNamespace(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": "module example.com/bits-namespace\noak 0.1.0\n",
		"main.oak": `package main

import(std)
import("bits")

SumU32: type = struct { local: u32 }
count_ones_u32: (): u32 = u32(1)
leading_zeros_u32: (): u32 = u32(2)
rotate_left_u32: (): u32 = u32(3)
reverse_bits_u32: (): u32 = u32(4)
add_carry_u32: (): SumU32 = SumU32 { local: u32(5) }
mul_wide_u64: (): u32 = u32(6)

main: (): i32 {
  locals: u32 = count_ones_u32() + leading_zeros_u32() + rotate_left_u32() + reverse_bits_u32() + add_carry_u32().local + mul_wide_u64()
  sum: bits.SumU32 = bits.add_carry_u32(u32(4294967295), u32(1), false)
  locals == u32(21) && bits.count_ones_u32(u32(255)) == u32(8) && sum.carry && sum.sum == u32(0) ? 42 | 1
}
`,
	})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("flat prelude and qualified bits exited (%d, abnormal=%v)", code, abnormal)
	}
}

// bitsArm64Functions splits clang's AArch64 assembly into the instruction
// mnemonics of each bits function.
func bitsArm64Functions(assembly string) map[string][]string {
	functions := map[string][]string{}
	label := regexp.MustCompile(`^_?oak_bits__(\w+):`)
	current := ""
	for _, line := range strings.Split(assembly, "\n") {
		if match := label.FindStringSubmatch(line); match != nil {
			current = match[1]
			continue
		}
		trimmed := strings.TrimSpace(line)
		if current == "" || trimmed == "" || strings.HasPrefix(trimmed, ".") || strings.HasPrefix(trimmed, ";") || strings.HasPrefix(trimmed, "//") || strings.HasSuffix(trimmed, ":") {
			if strings.HasPrefix(trimmed, ".cfi_endproc") {
				current = ""
			}
			continue
		}
		functions[current] = append(functions[current], strings.Fields(trimmed)[0])
	}
	return functions
}

// At -O2 clang selects the AArch64 instruction for each portable body: the
// performance claim of docs/spec/74-bits.md section 3, pinned where a clang
// that targets AArch64 is present. The equalities themselves are decided in
// spec/oak/stdlib_bits. Instruction selection belongs to the C compiler, so
// the pin holds only for the releases it was observed on (Apple clang 21,
// LLVM 23); an older clang skips rather than fails.
func TestStdlibBitsArm64InstructionSelection(t *testing.T) {
	clang, err := exec.LookPath("clang")
	if err != nil {
		t.Skip("no clang on PATH")
	}
	banner, err := exec.Command(clang, "--version").Output()
	if err != nil {
		t.Skipf("clang --version: %v", err)
	}
	version := regexp.MustCompile(`clang version (\d+)`).FindSubmatch(banner)
	if version == nil {
		t.Skipf("unrecognized clang banner: %s", banner)
	}
	if major, err := strconv.Atoi(string(version[1])); err != nil || major < 21 {
		t.Skipf("clang %s predates the releases this selection was observed on", version[1])
	}
	code, err := bitsModule(t, false, nil, 1).WithTarget(target.Target{OS: target.OSLinux, Arch: target.ArchArm64}).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	dir := t.TempDir()
	source := filepath.Join(dir, "bits.c")
	if err := os.WriteFile(source, []byte(code), 0o600); err != nil {
		t.Fatal(err)
	}
	args := []string{"--target=aarch64-none-elf", "-ffreestanding", "-DOAK_FREESTANDING", "-std=c99", "-O2", "-S", "-o", filepath.Join(dir, "bits.s"), source}
	if out, err := exec.Command(clang, args...).CombinedOutput(); err != nil {
		t.Skipf("clang cannot target aarch64: %v\n%s", err, out)
	}
	assembly, err := os.ReadFile(filepath.Join(dir, "bits.s"))
	if err != nil {
		t.Fatal(err)
	}
	functions := bitsArm64Functions(string(assembly))
	// Each function is the named instructions and at most `limit` in all,
	// the return included. The narrow widths allow one instruction for the
	// zero extension an ABI may leave to the callee.
	for _, want := range []struct {
		function string
		mnemonic []string
		limit    int
	}{
		{"count_uones_uu32", []string{"cnt", "addv"}, 5},
		{"count_uones_uu64", []string{"cnt", "addv"}, 5},
		{"leading_uzeros_uu8", []string{"clz"}, 4},
		{"leading_uzeros_uu16", []string{"clz"}, 4},
		{"leading_uzeros_uu32", []string{"clz"}, 2},
		{"leading_uzeros_uu64", []string{"clz"}, 2},
		{"trailing_uzeros_uu8", []string{"rbit", "clz"}, 5},
		{"trailing_uzeros_uu16", []string{"rbit", "clz"}, 5},
		{"trailing_uzeros_uu32", []string{"rbit", "clz"}, 3},
		{"trailing_uzeros_uu64", []string{"rbit", "clz"}, 3},
		{"bit_ulen_uu32", []string{"clz"}, 4},
		{"bit_ulen_uu64", []string{"clz"}, 4},
		{"reverse_ubits_uu8", []string{"rbit"}, 4},
		{"reverse_ubits_uu16", []string{"rbit"}, 4},
		{"reverse_ubits_uu32", []string{"rbit"}, 2},
		{"reverse_ubits_uu64", []string{"rbit"}, 2},
		{"reverse_ubytes_uu16", []string{"rev16"}, 2},
		{"reverse_ubytes_uu32", []string{"rev"}, 2},
		{"reverse_ubytes_uu64", []string{"rev"}, 2},
		{"rotate_uleft_uu32", []string{"ror"}, 3},
		{"rotate_uright_uu32", []string{"ror"}, 2},
		{"rotate_uleft_uu64", []string{"ror"}, 3},
		{"rotate_uright_uu64", []string{"ror"}, 2},
		{"add_ucarry_uu64", []string{"adcs"}, 6},
		{"mul_uwide_uu32", []string{"umull"}, 3},
	} {
		body, ok := functions[want.function]
		if !ok {
			t.Errorf("no assembly for oak_bits__%s", want.function)
			continue
		}
		for _, mnemonic := range want.mnemonic {
			found := false
			for _, instruction := range body {
				if instruction == mnemonic || strings.HasPrefix(instruction, mnemonic+".") {
					found = true
				}
			}
			if !found {
				t.Errorf("oak_bits__%s has no %s: %v", want.function, mnemonic, body)
			}
		}
		if len(body) > want.limit {
			t.Errorf("oak_bits__%s is %d instructions, want at most %d: %v", want.function, len(body), want.limit, body)
		}
	}
}

// The committed extraction, run by Lean, computes the values Go's math/bits
// does: the model BitsLaws.lean reasons about is executable and agrees with
// the reference the compiled package is held to. Needs the Lean toolchain
// (`lake` on PATH or under ~/.elan/bin); the module is built on demand.
func TestLeanStdlibBitsFaithful(t *testing.T) {
	skipInShort(t)
	lake := findLake()
	if lake == "" {
		t.Skip("lake not found (PATH or ~/.elan/bin); the faithfulness check needs the Lean toolchain")
	}
	root, err := filepath.Abs(filepath.Join("..", "spec", "lean"))
	if err != nil {
		t.Fatal(err)
	}
	var driver strings.Builder
	driver.WriteString(`import Oak.Stdlib.BitsExtracted
open Oak.Stdlib.Bits

def line (values : List (Option Nat)) : String :=
  " ".intercalate (values.map fun | some v => toString v | none => "none")

def flag (b : Bool) : Nat := if b then 1 else 0

`)
	var want []string
	emit := func(expected []uint64, terms []string) {
		fields := make([]string, len(expected))
		for i, v := range expected {
			fields[i] = fmt.Sprint(v)
		}
		want = append(want, strings.Join(fields, " "))
		// One definition per case keeps each within Lean's compiler budget.
		fmt.Fprintf(&driver, "def case%d : String := line [%s]\n\n", len(want)-1, strings.Join(terms, ", "))
	}
	state := bitsRandomSeed
	for _, w := range bitsWidths {
		values := bitsBoundaryValues(w)
		for i := 0; i < 24; i++ {
			state = bitsStep(state)
			values = append(values, (state>>(state&31))&bitsMask(w))
		}
		for i, x := range values {
			lit := fmt.Sprintf("(%d : UInt%d)", x, w)
			count := bitsRotationCounts[i%len(bitsRotationCounts)]
			expected := []uint64{
				bitsRefCountOnes(w, x), bitsRefLeadingZeros(w, x), bitsRefTrailingZeros(w, x), bitsRefBitLen(w, x),
				bitsRefReverseBits(w, x), bitsRefRotate(w, x, count, false), bitsRefRotate(w, x, count, true),
				bitsFlag(bitsRefIsPowerOfTwo(x)),
			}
			terms := []string{
				fmt.Sprintf("(count_ones_u%d %s 8).map (·.toNat)", w, lit),
				fmt.Sprintf("(leading_zeros_u%d %s 8).map (·.toNat)", w, lit),
				fmt.Sprintf("(trailing_zeros_u%d %s 8).map (·.toNat)", w, lit),
				fmt.Sprintf("(bit_len_u%d %s 8).map (·.toNat)", w, lit),
				fmt.Sprintf("(reverse_bits_u%d %s 8).map (·.toNat)", w, lit),
				fmt.Sprintf("(rotate_left_u%d %s %d 8).map (·.toNat)", w, lit, count),
				fmt.Sprintf("(rotate_right_u%d %s %d 8).map (·.toNat)", w, lit, count),
				fmt.Sprintf("(is_power_of_two_u%d %s 8).map flag", w, lit),
			}
			// A next power of two prints one above itself, and the overflow as 0.
			power, ok := bitsRefNextPowerOfTwo(w, x)
			if ok {
				expected = append(expected, power+1)
			} else {
				expected = append(expected, 0)
			}
			terms = append(terms, fmt.Sprintf("(next_power_of_two_u%d %s 8).map (fun r => match r with | .Ok p => p.toNat + 1 | .Err _ => 0)", w, lit))
			if w > 8 {
				expected = append(expected, bitsRefReverseBytes(w, x))
				terms = append(terms, fmt.Sprintf("(reverse_bytes_u%d %s 8).map (·.toNat)", w, lit))
			}
			if w >= 32 {
				other := values[(i*7+3)%len(values)]
				carry := i%2 == 1
				c := bitsFlag(carry)
				var sum, carryOut, difference, borrowOut, high, low uint64
				if w == 32 {
					s, co := bits.Add32(uint32(x), uint32(other), uint32(c))
					d, bo := bits.Sub32(uint32(x), uint32(other), uint32(c))
					h, l := bits.Mul32(uint32(x), uint32(other))
					sum, carryOut, difference, borrowOut, high, low = uint64(s), uint64(co), uint64(d), uint64(bo), uint64(h), uint64(l)
				} else {
					sum, carryOut = bits.Add64(x, other, c)
					difference, borrowOut = bits.Sub64(x, other, c)
					high, low = bits.Mul64(x, other)
				}
				expected = append(expected, sum, carryOut, difference, borrowOut, high, low)
				args := fmt.Sprintf("%s (%d : UInt%d)", lit, other, w)
				terms = append(terms,
					fmt.Sprintf("(add_carry_u%d %s %s 8).map (·.sum.toNat)", w, args, bitsBool(carry)),
					fmt.Sprintf("(add_carry_u%d %s %s 8).map (fun r => flag r.carry)", w, args, bitsBool(carry)),
					fmt.Sprintf("(sub_borrow_u%d %s %s 8).map (·.difference.toNat)", w, args, bitsBool(carry)),
					fmt.Sprintf("(sub_borrow_u%d %s %s 8).map (fun r => flag r.borrow)", w, args, bitsBool(carry)),
					fmt.Sprintf("(mul_wide_u%d %s 8).map (·.high.toNat)", w, args),
					fmt.Sprintf("(mul_wide_u%d %s 8).map (·.low.toNat)", w, args))
			}
			emit(expected, terms)
		}
	}
	driver.WriteString("def main : IO Unit := do\n")
	for i := range want {
		fmt.Fprintf(&driver, "  IO.println case%d\n", i)
	}
	build := exec.Command(lake, "build", "Oak.Stdlib.BitsExtracted")
	build.Dir = root
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("lake build Oak.Stdlib.BitsExtracted: %v\n%s", err, out)
	}
	path := filepath.Join(t.TempDir(), "bits_faithful.lean")
	if err := os.WriteFile(path, []byte(driver.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	run := exec.Command(lake, "env", "lean", "--run", path)
	run.Dir = root
	out, err := run.CombinedOutput()
	if err != nil {
		t.Fatalf("lake env lean --run: %v\n%s", err, out)
	}
	got := strings.Split(strings.TrimRight(string(out), "\n"), "\n")
	if len(got) != len(want) {
		t.Fatalf("the extraction printed %d lines, want %d:\n%s", len(got), len(want), out)
	}
	for i := range want {
		if got[i] != want[i] {
			t.Errorf("case %d: the extraction computed\n  %s\nmath/bits computed\n  %s", i, got[i], want[i])
		}
	}
}
