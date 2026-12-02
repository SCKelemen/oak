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

// bitsBuiltinForms are the two C forms of the package
// (docs/spec/74-bits.md section 3): the compiler builtins where the target
// has the instruction, and the Oak bodies everywhere
// (-DOAK_PORTABLE_INTRINSICS). Every compiled check runs both.
var bitsBuiltinForms = []struct {
	name  string
	flags []string
}{
	{"builtin", nil},
	{"portable", []string{"-DOAK_PORTABLE_INTRINSICS"}},
}

// bitsCompilers are the C compilers the package is exercised with: the
// system `cc` and, where installed, an upstream LLVM clang (Homebrew's
// keg-only one, or the path in OAK_TEST_LLVM_CLANG). No gcc that targets
// the host is assumed; TestStdlibBitsGccRiscv64 compiles with a
// cross gcc where one is on PATH.
func bitsCompilers(t *testing.T) []string {
	t.Helper()
	var compilers []string
	if cc, err := exec.LookPath("cc"); err == nil {
		compilers = append(compilers, cc)
	}
	for _, candidate := range []string{os.Getenv("OAK_TEST_LLVM_CLANG"), "/opt/homebrew/opt/llvm/bin/clang", "/usr/local/opt/llvm/bin/clang"} {
		if candidate == "" {
			continue
		}
		if info, err := os.Stat(candidate); err == nil && !info.IsDir() {
			compilers = append(compilers, candidate)
			break
		}
	}
	if len(compilers) == 0 {
		t.Skip("no C compiler")
	}
	return compilers
}

// bitsBuildAndRun compiles emitted C with the named compiler and flags and
// returns the program's exit code.
func bitsBuildAndRun(t *testing.T, compiler, code string, flags ...string) int {
	t.Helper()
	dir := t.TempDir()
	source, binary := filepath.Join(dir, "bits.c"), filepath.Join(dir, "bits")
	if err := os.WriteFile(source, []byte(code), 0o600); err != nil {
		t.Fatal(err)
	}
	args := append([]string{"-std=c99", "-ffp-contract=off"}, flags...)
	args = append(args, "-o", binary, source, "-lm")
	if out, err := exec.Command(compiler, args...).CombinedOutput(); err != nil {
		t.Fatalf("%s %v failed: %v\n%s", compiler, flags, err, out)
	}
	out, err := exec.Command(binary).CombinedOutput()
	if err == nil {
		return 0
	}
	exit, exited := err.(*exec.ExitError)
	if !exited || exit.ExitCode() < 0 {
		t.Fatalf("%s %v: the program did not exit normally: %v\n%s", compiler, flags, err, out)
	}
	if exit.ExitCode() != 42 {
		t.Logf("%s %v output:\n%s", compiler, flags, out)
	}
	return exit.ExitCode()
}

// Boundaries, every u8 operand, and a short random stream, through the
// interpreter and through the C backend at -O0, -O1 (the build default),
// and -O2, in both C forms: the builtins and the Oak bodies compute what
// math/bits does.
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
	env.SetCheckedTypes(model.TypeChecker)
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

	// The 21 operations with a proved builtin form carry it beside the Oak
	// body, behind gates emitted once (codegen/bits_realization.go).
	if got := strings.Count(output, "\n#if defined(OAK_BITS_"); got != 21 {
		t.Fatalf("emitted C has %d builtin forms, want 21", got)
	}
	if got := strings.Count(output, "/* bits realizations:"); got != 1 {
		t.Fatalf("emitted C has %d gate blocks, want 1", got)
	}

	for _, compiler := range bitsCompilers(t) {
		for _, form := range bitsBuiltinForms {
			for _, level := range []string{"-O0", "-O1", "-O2"} {
				if code := bitsBuildAndRun(t, compiler, output, append([]string{level}, form.flags...)...); code != 42 {
					t.Fatalf("%s: %s bits package at %s exited %d", compiler, form.name, level, code)
				}
			}
		}
	}
}

// Every u8 and u16 operand at every rotation count, and a long random
// stream, compiled with each compiler at each level in both C forms. The
// checksums are the Go reference's.
func TestE2EStdlibBitsPackageExhaustive(t *testing.T) {
	code, err := bitsModule(t, false, []int{8, 16}, 20000).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	for _, compiler := range bitsCompilers(t) {
		for _, form := range bitsBuiltinForms {
			for _, level := range []string{"-O0", "-O1", "-O2"} {
				if exit := bitsBuildAndRun(t, compiler, code, append([]string{level}, form.flags...)...); exit != 42 {
					t.Fatalf("%s: %s exhaustive bits program at %s exited %d", compiler, form.name, level, exit)
				}
			}
		}
	}
}

// The same program under AddressSanitizer and UndefinedBehaviorSanitizer,
// whose `builtin` check reports a count-zeros builtin evaluated at zero:
// the builtin forms never reach their undefined case on any u8 or u16
// operand or on the random stream, which includes zero at every width.
func TestE2EStdlibBitsPackageSanitized(t *testing.T) {
	code, err := bitsModule(t, true, []int{8, 16}, 20000).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	compiler := bitsCompilers(t)[0]
	flags := []string{"-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"}
	dir := t.TempDir()
	probe := filepath.Join(dir, "probe.c")
	if err := os.WriteFile(probe, []byte("int main(void) { return 0; }\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(compiler, append(append([]string{}, flags...), "-o", filepath.Join(dir, "probe"), probe)...).CombinedOutput(); err != nil {
		t.Skipf("%s cannot build with the sanitizers: %v\n%s", compiler, err, out)
	}
	for _, form := range bitsBuiltinForms {
		if exit := bitsBuildAndRun(t, compiler, code, append(append([]string{}, flags...), form.flags...)...); exit != 42 {
			t.Fatalf("%s: sanitized %s bits program exited %d", compiler, form.name, exit)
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
	// A unit that shares its spelling with another of the build has its
	// internal name in parentheses after the spelling.
	verdict := regexp.MustCompile(`asm unit bits__(\w+)(?: \(\w+\))?: (.*)`)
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

// bitsRuntimeCalls matches a reference to the C compiler's runtime library
// for a count, a byte swap, or a 128-bit product: what a builtin becomes on
// a target without the instruction, and what a freestanding link lacks.
var bitsRuntimeCalls = regexp.MustCompile(`__(clz|ctz|popcount|bswap)[sdt]i2|__multi3|__umodti3|__udivti3`)

// bitsAssembly compiles emitted C to assembly with the given driver and
// flags. ok is false when the driver cannot build for that target at all.
func bitsAssembly(t *testing.T, compiler, code string, flags ...string) (assembly string, ok bool) {
	t.Helper()
	dir := t.TempDir()
	source, out := filepath.Join(dir, "bits.c"), filepath.Join(dir, "bits.s")
	if err := os.WriteFile(source, []byte(code), 0o600); err != nil {
		t.Fatal(err)
	}
	args := append(append([]string{}, flags...), "-ffreestanding", "-DOAK_FREESTANDING", keepPrivateSymbols, "-std=c99", "-S", "-o", out, source)
	if combined, err := exec.Command(compiler, args...).CombinedOutput(); err != nil {
		t.Logf("%s %v: %v\n%s", compiler, flags, err, combined)
		return "", false
	}
	text, err := os.ReadFile(out)
	if err != nil {
		t.Fatal(err)
	}
	return string(text), true
}

// The package builds freestanding for 32-bit Arm: Cortex-M4 (Armv7E-M) and
// Cortex-M0+ (Armv6-M, no CLZ, no long multiply), neither of which has a
// 128-bit integer. No libc header or allocator is involved; the 64-bit
// arithmetic is the C compiler's. A builtin form is selected only where it
// is an instruction. On the M4, clang selects CLZ for the zero counts at
// every level and references no runtime count routine. On the M0+ a
// count-zeros builtin would be a call into the compiler's runtime library
// (`__clzsi2`), so the gate is off and the Oak bodies are compiled: at -O0
// and -O1 the build has no such call. (At -Os and -O2 clang itself
// recognizes the Oak body as a leading-zero count and calls `__clzsi2`
// from the Arm runtime the 64-bit multiply already needs; that is the C
// optimizer's choice about the portable body, with or without the builtin
// forms, and is not pinned.)
func TestE2EStdlibBitsPackageFreestanding32(t *testing.T) {
	code, err := bitsModule(t, true, []int{8}, 24).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	for _, cpu := range []struct {
		triple, cpu string
		clz         bool
	}{
		{"thumbv7em-none-eabi", "cortex-m4", true},
		{"thumbv6m-none-eabi", "cortex-m0plus", false},
	} {
		if ok, out := crossCompile(t, cpu.triple, cpu.cpu, code); !ok {
			t.Fatalf("%s build failed:\n%s", cpu.cpu, out)
		}
		levels := []string{"-O0", "-O1"}
		if cpu.clz {
			levels = append(levels, "-Os", "-O2")
		}
		for _, level := range levels {
			assembly, ok := bitsAssembly(t, "clang", code, "--target="+cpu.triple, "-mcpu="+cpu.cpu, "-mthumb", level)
			if !ok {
				t.Fatalf("%s %s: no assembly", cpu.cpu, level)
			}
			if call := bitsRuntimeCalls.FindString(assembly); call != "" {
				t.Errorf("%s %s: the bits program references the runtime routine %s", cpu.cpu, level, call)
			}
			zeros := bitsFunctions(assembly)["leading_uzeros_uu32"]
			if got := bitsHasMnemonic(zeros, "clz"); got != cpu.clz {
				t.Errorf("%s %s: leading_zeros_u32 selects clz = %v, want %v: %v", cpu.cpu, level, got, cpu.clz, zeros)
			}
		}
	}
}

// GCC accepts the builtin forms and never leaves a runtime call: with a
// RISC-V cross gcc on PATH, the package compiles for RV64GC — no Zbb, so
// the count gates are off and the Oak bodies are compiled, while the
// 64-bit product is `mulhu`, `mul` — and for RV64GC with Zbb, where the
// counts are `cpop`, `clz`, and `ctz`. This is the only gcc the test can
// assume; it compiles and inspects, it does not run.
func TestStdlibBitsGccRiscv64(t *testing.T) {
	gcc := ""
	for _, name := range []string{"riscv64-elf-gcc", "riscv64-unknown-elf-gcc", "riscv64-linux-gnu-gcc"} {
		if path, err := exec.LookPath(name); err == nil {
			gcc = path
			break
		}
	}
	if gcc == "" {
		t.Skip("no RISC-V gcc on PATH")
	}
	code, err := bitsModule(t, false, nil, 1).WithTarget(target.Target{OS: target.OSFreestanding, Arch: target.ArchRiscv64}).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	for _, march := range []string{"rv64gc", "rv64gc_zbb"} {
		for _, level := range []string{"-O0", "-O1", "-O2"} {
			assembly, ok := bitsAssembly(t, gcc, code, "-march="+march, "-mabi=lp64d", level)
			if !ok {
				t.Fatalf("%s -march=%s %s failed", gcc, march, level)
			}
			if call := bitsRuntimeCalls.FindString(assembly); call != "" {
				t.Errorf("-march=%s %s: the bits program references the runtime routine %s", march, level, call)
			}
			functions := bitsFunctions(assembly)
			if product := functions["mul_uwide_uu64"]; !bitsHasMnemonic(product, "mulhu") {
				t.Errorf("-march=%s %s: mul_wide_u64 has no mulhu: %v", march, level, product)
			}
			for function, mnemonic := range map[string]string{
				"count_uones_uu64": "cpop", "count_uones_uu32": "cpopw",
				"leading_uzeros_uu64": "clz", "leading_uzeros_uu32": "clzw",
				"trailing_uzeros_uu64": "ctz", "trailing_uzeros_uu32": "ctzw",
				"bit_ulen_uu64": "clz",
			} {
				if got, want := bitsHasMnemonic(functions[function], mnemonic), march == "rv64gc_zbb"; got != want {
					t.Errorf("-march=%s %s: oak_bits__%s selects %s = %v, want %v: %v", march, level, function, mnemonic, got, want, functions[function])
				}
			}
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

// bitsFunctions splits a compiler's assembly into the instruction mnemonics
// of each bits function, keyed by the name after `oak_bits__`. An x86
// prefix (`rep bsf` is how `tzcnt` is written for a baseline that may lack
// it) is skipped, so the mnemonic is the instruction's.
func bitsFunctions(assembly string) map[string][]string {
	functions := map[string][]string{}
	label := regexp.MustCompile(`^_?oak_bits__(\w+):`)
	current := ""
	for _, line := range strings.Split(assembly, "\n") {
		if match := label.FindStringSubmatch(line); match != nil {
			current = match[1]
			continue
		}
		trimmed := strings.TrimSpace(line)
		if strings.HasPrefix(trimmed, ".cfi_endproc") || strings.HasPrefix(trimmed, ".size") {
			current = ""
		}
		if current == "" || trimmed == "" || strings.HasPrefix(trimmed, ".") || strings.HasPrefix(trimmed, ";") || strings.HasPrefix(trimmed, "#") || strings.HasPrefix(trimmed, "//") || strings.HasSuffix(trimmed, ":") {
			continue
		}
		fields := strings.Fields(trimmed)
		if fields[0] == "rep" && len(fields) > 1 {
			fields = fields[1:]
		}
		functions[current] = append(functions[current], fields[0])
	}
	return functions
}

// bitsHasMnemonic reports whether a function body contains the instruction,
// with or without a condition or width suffix after a dot.
func bitsHasMnemonic(body []string, mnemonic string) bool {
	for _, instruction := range body {
		if instruction == mnemonic || strings.HasPrefix(instruction, mnemonic+".") {
			return true
		}
	}
	return false
}

// bitsSelection is one pinned function: the instructions it must contain
// and the most instructions it may be, the return included.
type bitsSelection struct {
	function string
	mnemonic []string
	limit    int
}

// bitsClangs are the clang drivers of bitsCompilers that are release 21 or
// later: the releases the pins below were observed on (Apple clang 21,
// LLVM 23). An older clang is left out rather than failed.
func bitsClangs(t *testing.T) []string {
	t.Helper()
	var clangs []string
	for _, compiler := range bitsCompilers(t) {
		banner, err := exec.Command(compiler, "--version").Output()
		if err != nil {
			continue
		}
		version := regexp.MustCompile(`clang version (\d+)`).FindSubmatch(banner)
		if version == nil {
			continue
		}
		if major, err := strconv.Atoi(string(version[1])); err == nil && major >= 21 {
			clangs = append(clangs, compiler)
		}
	}
	if len(clangs) == 0 {
		t.Skip("no clang of release 21 or later")
	}
	return clangs
}

// bitsCheckSelection holds each pinned function of the assembly to its
// instructions and, when limited, its length.
func bitsCheckSelection(t *testing.T, context, assembly string, pins []bitsSelection, limited bool) {
	t.Helper()
	functions := bitsFunctions(assembly)
	for _, want := range pins {
		body, ok := functions[want.function]
		if !ok {
			t.Errorf("%s: no assembly for oak_bits__%s", context, want.function)
			continue
		}
		for _, mnemonic := range want.mnemonic {
			if !bitsHasMnemonic(body, mnemonic) {
				t.Errorf("%s: oak_bits__%s has no %s: %v", context, want.function, mnemonic, body)
			}
		}
		if limited && len(body) > want.limit {
			t.Errorf("%s: oak_bits__%s is %d instructions, want at most %d: %v", context, want.function, len(body), want.limit, body)
		}
	}
}

// The AArch64 instruction of each operation, pinned for every available
// clang at -O1 — the `oak build` default — and at -O2
// (docs/spec/74-bits.md section 3).
//
// The counts, the carry and borrow, and the 64-bit product are builtin
// forms (codegen/bits_realization.go): the instruction is the builtin's
// own lowering, so it is present at -O0 as well, where only its presence is
// pinned (an unoptimized function also spills its operands). Reversal,
// rotation, and the 32-bit product have no builtin form — GCC has no
// bit-reverse or rotate builtin — and are the C compiler's recognition of
// the Oak body, which both releases perform from -O1.
//
// Instruction selection belongs to the C compiler, so the pin holds for
// the releases it was observed on (Apple clang 21, LLVM 23).
func TestStdlibBitsArm64InstructionSelection(t *testing.T) {
	code, err := bitsModule(t, false, nil, 1).WithTarget(target.Target{OS: target.OSLinux, Arch: target.ArchArm64}).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	// The narrow widths allow one instruction for the zero extension an
	// ABI may leave to the callee.
	builtin := []bitsSelection{
		{"count_uones_uu8", []string{"cnt"}, 6},
		{"count_uones_uu16", []string{"cnt"}, 6},
		{"count_uones_uu32", []string{"cnt"}, 5},
		{"count_uones_uu64", []string{"cnt"}, 5},
		{"leading_uzeros_uu8", []string{"clz"}, 4},
		{"leading_uzeros_uu16", []string{"clz"}, 4},
		{"leading_uzeros_uu32", []string{"clz"}, 2},
		{"leading_uzeros_uu64", []string{"clz"}, 2},
		{"trailing_uzeros_uu8", []string{"rbit", "clz"}, 5},
		{"trailing_uzeros_uu16", []string{"rbit", "clz"}, 5},
		{"trailing_uzeros_uu32", []string{"rbit", "clz"}, 3},
		{"trailing_uzeros_uu64", []string{"rbit", "clz"}, 3},
		{"bit_ulen_uu8", []string{"clz"}, 5},
		{"bit_ulen_uu16", []string{"clz"}, 5},
		{"bit_ulen_uu32", []string{"clz"}, 4},
		{"bit_ulen_uu64", []string{"clz"}, 4},
		{"mul_uwide_uu64", []string{"umulh", "mul"}, 4},
	}
	// The carry chain is the overflow builtins; its flag-setting form
	// (`adcs`, `sbcs`) needs the optimizer to fuse the two steps.
	optimized := []bitsSelection{
		{"add_ucarry_uu32", []string{"adcs"}, 8},
		{"add_ucarry_uu64", []string{"adcs"}, 6},
		{"sub_uborrow_uu32", []string{"sbcs"}, 8},
		{"sub_uborrow_uu64", []string{"sbcs"}, 6},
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
		{"mul_uwide_uu32", []string{"umull"}, 3},
	}
	checked := 0
	for _, clang := range bitsClangs(t) {
		for _, level := range []string{"-O0", "-O1", "-O2"} {
			assembly, ok := bitsAssembly(t, clang, code, "--target=aarch64-none-elf", level)
			if !ok {
				t.Logf("%s cannot target aarch64", clang)
				break
			}
			checked++
			context := clang + " " + level
			bitsCheckSelection(t, context, assembly, builtin, level != "-O0")
			if level != "-O0" {
				bitsCheckSelection(t, context, assembly, optimized, true)
			}
			if call := bitsRuntimeCalls.FindString(assembly); call != "" {
				t.Errorf("%s: the bits program references the runtime routine %s", context, call)
			}
		}
		// With the Oak bodies alone, -O1 does not find the population count
		// and no release finds a high multiply at -O0: the builtin forms are
		// what the pins above rest on.
		if assembly, ok := bitsAssembly(t, clang, code, "--target=aarch64-none-elf", "-O0", "-DOAK_PORTABLE_INTRINSICS"); ok {
			functions := bitsFunctions(assembly)
			for function, mnemonic := range map[string]string{"count_uones_uu64": "cnt", "leading_uzeros_uu64": "clz", "mul_uwide_uu64": "umulh"} {
				if bitsHasMnemonic(functions[function], mnemonic) {
					t.Errorf("%s -O0 -DOAK_PORTABLE_INTRINSICS: oak_bits__%s has %s; the portable form is not the Oak body", clang, function, mnemonic)
				}
			}
		}
	}
	if checked == 0 {
		t.Skip("no clang targets aarch64")
	}
}

// The x86-64 selection, cross-compiled where a clang can target it. Oak
// passes no processor to the C compiler unless `--cpu` names one
// (toolchain.cpuFlag), so the default is the x86-64 baseline, which has
// `bsr`/`bsf`, `adc`/`sbb`, the widening `mul`, `bswap`, and the rotates
// but no POPCNT: there `count_ones` is the Oak body (the gate tests
// `__POPCNT__`), which clang compiles to its shift-and-mask sequence at
// -O1. With POPCNT enabled (`-mpopcnt`, or `--cpu x86-64-v2` and later)
// the builtin form is selected and is `popcnt`. x86 has no bit-reverse
// instruction.
func TestStdlibBitsX8664InstructionSelection(t *testing.T) {
	code, err := bitsModule(t, false, nil, 1).WithTarget(target.Target{OS: target.OSLinux, Arch: target.ArchAmd64}).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	baseline := []bitsSelection{
		{"leading_uzeros_uu8", []string{"bsrl"}, 7},
		{"leading_uzeros_uu16", []string{"bsrl"}, 7},
		{"leading_uzeros_uu32", []string{"bsrl"}, 4},
		{"leading_uzeros_uu64", []string{"bsrq"}, 4},
		{"trailing_uzeros_uu8", []string{"bsfl"}, 3},
		{"trailing_uzeros_uu16", []string{"bsfl"}, 3},
		{"trailing_uzeros_uu32", []string{"bsfl"}, 3},
		{"trailing_uzeros_uu64", []string{"bsfq"}, 3},
		{"bit_ulen_uu32", []string{"bsrl"}, 5},
		{"bit_ulen_uu64", []string{"bsrq"}, 6},
		{"add_ucarry_uu32", []string{"adcl"}, 9},
		{"add_ucarry_uu64", []string{"adcq"}, 8},
		{"sub_uborrow_uu32", []string{"sbbl"}, 9},
		{"sub_uborrow_uu64", []string{"sbbq"}, 8},
		{"mul_uwide_uu64", []string{"mulq"}, 6},
		{"reverse_ubytes_uu32", []string{"bswapl"}, 3},
		{"reverse_ubytes_uu64", []string{"bswapq"}, 3},
		{"rotate_uleft_uu32", []string{"roll"}, 4},
		{"rotate_uright_uu32", []string{"rorl"}, 4},
		{"rotate_uleft_uu64", []string{"rolq"}, 4},
		{"rotate_uright_uu64", []string{"rorq"}, 4},
	}
	popcnt := []bitsSelection{
		{"count_uones_uu8", []string{"popcntl"}, 2},
		{"count_uones_uu16", []string{"popcntl"}, 2},
		{"count_uones_uu32", []string{"popcntl"}, 2},
		{"count_uones_uu64", []string{"popcntq"}, 2},
	}
	checked := 0
	for _, clang := range bitsClangs(t) {
		for _, level := range []string{"-O1", "-O2"} {
			assembly, ok := bitsAssembly(t, clang, code, "--target=x86_64-unknown-linux-gnu", level)
			if !ok {
				t.Logf("%s cannot target x86-64", clang)
				break
			}
			checked++
			bitsCheckSelection(t, clang+" "+level, assembly, baseline, true)
			if call := bitsRuntimeCalls.FindString(assembly); call != "" {
				t.Errorf("%s %s: the bits program references the runtime routine %s", clang, level, call)
			}
			if level == "-O1" {
				if body := bitsFunctions(assembly)["count_uones_uu64"]; bitsHasMnemonic(body, "popcntq") || len(body) < 10 {
					t.Errorf("%s -O1: count_ones_u64 at the x86-64 baseline is %v, want the shift-and-mask body", clang, body)
				}
			}
			featured, ok := bitsAssembly(t, clang, code, "--target=x86_64-unknown-linux-gnu", "-mpopcnt", level)
			if !ok {
				t.Fatalf("%s -mpopcnt %s failed", clang, level)
			}
			bitsCheckSelection(t, clang+" -mpopcnt "+level, featured, popcnt, true)
		}
	}
	if checked == 0 {
		t.Skip("no clang targets x86-64")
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
