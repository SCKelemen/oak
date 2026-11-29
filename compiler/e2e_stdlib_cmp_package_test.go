package compiler

import (
	"bytes"
	"cmp"
	"fmt"
	"math"
	"slices"
	"strings"
	"testing"
)

// The cmp package (docs/spec/84-cmp.md) is tested differentially: every
// expectation below is computed by Go — cmp.Compare, the min and max
// builtins, bytes.Compare, IEEE comparison of float64/float32 values, and an
// independent sign-magnitude statement of IEEE 754 totalOrder — and the same
// generated Oak program must exit 42 through the interpreter and through the
// C backend.

type cmpMachineInt interface {
	~uint8 | ~uint16 | ~uint32 | ~uint64 | ~int8 | ~int16 | ~int32 | ~int64
}

// cmpOrderingCode is the test program's numbering: Less 0, Equal 1, Greater 2.
func cmpOrderingCode(order int) int { return order + 1 }

// cmpLiteral spells a machine integer in Oak. The most negative value of a
// signed type is one below a literal the type admits.
func cmpLiteral[T cmpMachineInt](name string, value, lowest T) string {
	if lowest != 0 && value == lowest {
		return fmt.Sprintf("(%s(%d) - %s(1))", name, value+1, name)
	}
	return fmt.Sprintf("%s(%d)", name, value)
}

// cmpBoundaryChecks emits one function asserting compare, minimum, maximum,
// and clamp over every pair (and every triple of the clamp subset) of a
// type's boundary values against Go's results.
func cmpBoundaryChecks[T cmpMachineInt](src *strings.Builder, name string, lowest T, values, clampValues []T) {
	lit := func(v T) string { return cmpLiteral(name, v, lowest) }
	fmt.Fprintf(src, "check_%s: (): () {\n", name)
	for _, a := range values {
		for _, b := range values {
			fmt.Fprintf(src, "  assert(code(cmp.compare(%s, %s)) == u32(%d))\n", lit(a), lit(b), cmpOrderingCode(cmp.Compare(a, b)))
			fmt.Fprintf(src, "  assert(cmp.minimum(%s, %s) == %s && cmp.maximum(%s, %s) == %s)\n", lit(a), lit(b), lit(min(a, b)), lit(a), lit(b), lit(max(a, b)))
		}
	}
	for _, x := range clampValues {
		for _, low := range clampValues {
			for _, high := range clampValues {
				fmt.Fprintf(src, "  assert(cmp.clamp(%s, %s, %s) == %s)\n", lit(x), lit(low), lit(high), lit(min(max(x, low), high)))
			}
		}
	}
	src.WriteString("}\n\n")
}

// cmpExhaustive8 folds compare, minimum, maximum, and clamp over every pair
// of an 8-bit type (clamp against five upper bounds) into one checksum.
func cmpExhaustive8[T ~uint8 | ~int8](highs [5]T) uint32 {
	var sum uint32
	for a := 0; a < 256; a++ {
		for b := 0; b < 256; b++ {
			x, y := T(a), T(b)
			sum = sum*31 + uint32(cmpOrderingCode(cmp.Compare(x, y)))
			sum = sum*31 + uint32(uint8(min(x, y)))
			sum = sum*31 + uint32(uint8(max(x, y)))
			for _, high := range highs {
				sum = sum*31 + uint32(uint8(min(max(x, y), high)))
			}
		}
	}
	return sum
}

// cmpTotalLess is IEEE 754-2019 totalOrder stated over sign and magnitude,
// independently of the package's key: negative before positive, magnitudes
// ascending among positives and descending among negatives.
func cmpTotalLess(a, b uint64, signBit uint) bool {
	signA, signB := a>>signBit, b>>signBit
	magnitudeA, magnitudeB := a&^(1<<signBit), b&^(1<<signBit)
	if signA != signB {
		return signA == 1
	}
	if signA == 0 {
		return magnitudeA < magnitudeB
	}
	return magnitudeA > magnitudeB
}

// cmpFloatPatterns64 and cmpFloatPatterns32 are the IEEE special values:
// both zeros, subnormal and normal extremes, infinities, and quiet and
// signaling NaNs of both signs with distinct payloads.
var cmpFloatPatterns64 = []uint64{
	0xFFFFFFFFFFFFFFFF, 0xFFF8000000000001, 0xFFF8000000000000, 0xFFF4000000000000, 0xFFF0000000000001,
	0xFFF0000000000000, 0xFFEFFFFFFFFFFFFF, 0xC000000000000000, 0xBFF8000000000000, 0xBFF0000000000000,
	0x8010000000000000, 0x800FFFFFFFFFFFFF, 0x8000000000000001, 0x8000000000000000,
	0x0000000000000000, 0x0000000000000001, 0x000FFFFFFFFFFFFF, 0x0010000000000000,
	0x3FF0000000000000, 0x3FF8000000000000, 0x4000000000000000, 0x7FEFFFFFFFFFFFFF, 0x7FF0000000000000,
	0x7FF0000000000001, 0x7FF4000000000000, 0x7FF8000000000000, 0x7FF8000000000001, 0x7FFFFFFFFFFFFFFF,
}

var cmpFloatPatterns32 = []uint64{
	0xFFFFFFFF, 0xFFC00001, 0xFFC00000, 0xFFA00000, 0xFF800001,
	0xFF800000, 0xFF7FFFFF, 0xC0000000, 0xBFC00000, 0xBF800000,
	0x80800000, 0x807FFFFF, 0x80000001, 0x80000000,
	0x00000000, 0x00000001, 0x007FFFFF, 0x00800000,
	0x3F800000, 0x3FC00000, 0x40000000, 0x7F7FFFFF, 0x7F800000,
	0x7F800001, 0x7FA00000, 0x7FC00000, 0x7FC00001, 0x7FFFFFFF,
}

// cmpPartialCode numbers the partial order: Less 0, Equal 1, Greater 2,
// unordered 3. For ordered operands it is Go's cmp.Compare.
func cmpPartialCode[T float32 | float64](t *testing.T, a, b T) uint32 {
	t.Helper()
	switch {
	case a < b:
		return 0
	case a > b:
		return 2
	case a == b:
		return 1
	}
	return 3
}

func cmpPartialChecksum(t *testing.T, patterns []uint64, wide bool) uint32 {
	t.Helper()
	var sum uint32
	for _, a := range patterns {
		for _, b := range patterns {
			var code uint32
			if wide {
				x, y := math.Float64frombits(a), math.Float64frombits(b)
				code = cmpPartialCode(t, x, y)
				if code != 3 && int(code) != cmpOrderingCode(cmp.Compare(x, y)) {
					t.Fatalf("reference disagrees with cmp.Compare at %x, %x", a, b)
				}
			} else {
				x, y := math.Float32frombits(uint32(a)), math.Float32frombits(uint32(b))
				code = cmpPartialCode(t, x, y)
				if code != 3 && int(code) != cmpOrderingCode(cmp.Compare(x, y)) {
					t.Fatalf("reference disagrees with cmp.Compare at %x, %x", a, b)
				}
			}
			sum = sum*5 + code
		}
	}
	return sum
}

// cmpSortedPatterns orders distinct patterns by the reference total order.
func cmpSortedPatterns(t *testing.T, patterns []uint64, wide bool) []uint64 {
	t.Helper()
	signBit := uint(31)
	if wide {
		signBit = 63
	}
	sorted := slices.Clone(patterns)
	slices.SortFunc(sorted, func(a, b uint64) int {
		switch {
		case cmpTotalLess(a, b, signBit):
			return -1
		case cmpTotalLess(b, a, signBit):
			return 1
		}
		return 0
	})
	for i := 1; i < len(sorted); i++ {
		if !cmpTotalLess(sorted[i-1], sorted[i], signBit) {
			t.Fatalf("float patterns are not distinct at %x", sorted[i])
		}
	}
	return sorted
}

// cmpPatternChecks emits the pattern-level section for one width: the total
// order over stored bit patterns, with no float value carried.
func cmpPatternChecks(t *testing.T, src *strings.Builder, patterns []uint64, wide bool) {
	t.Helper()
	bitsType, keyType := "u32", "i32"
	if wide {
		bitsType, keyType = "u64", "i64"
	}
	sorted := cmpSortedPatterns(t, patterns, wide)
	fmt.Fprintf(src, "check_bits_%s: (): () {\n  patterns: [%d]%s\n", bitsType, len(sorted), bitsType)
	for i, pattern := range sorted {
		fmt.Fprintf(src, "  patterns[u32(%d)] = %s(%d)\n", i, bitsType, pattern)
	}
	fmt.Fprintf(src, `  i: u32 = 0
  while i < u32(%[1]d) {
    j: u32 = 0
    while j < u32(%[1]d) {
      expected: u32 = code(cmp.compare(i, j))
      assert(code(cmp.total_bits_%[2]s(patterns[i], patterns[j])) == expected)
      left: %[3]s = cmp.total_key_bits_%[2]s(patterns[i])
      right: %[3]s = cmp.total_key_bits_%[2]s(patterns[j])
      assert(code(cmp.compare(left, right)) == expected)
      assert((left == right) == (patterns[i] == patterns[j]))
      j = j + u32(1)
    }
    i = i + u32(1)
  }
}

`, len(sorted), bitsType, keyType)
}

// cmpSignaling32 reports a binary32 signaling NaN: exponent all ones, a
// nonzero fraction, and the quiet bit clear.
func cmpSignaling32(pattern uint64) bool {
	return pattern&0x7F800000 == 0x7F800000 && pattern&0x007FFFFF != 0 && pattern&0x00400000 == 0
}

// cmpFloatChecks emits the float section for one width. The patterns are
// written in ascending reference total order, so the expected outcome of
// comparing elements i and j is the outcome of comparing i and j.
func cmpFloatChecks(t *testing.T, src *strings.Builder, patterns []uint64, wide bool) {
	t.Helper()
	width, bitsType := "f32", "u32"
	if wide {
		width, bitsType = "f64", "u64"
	}
	sorted := cmpSortedPatterns(t, patterns, wide)
	n := len(sorted)
	fmt.Fprintf(src, "check_%s: (): () {\n  patterns: [%d]%s\n", width, n, bitsType)
	for i, pattern := range sorted {
		fmt.Fprintf(src, "  patterns[u32(%d)] = %s(%d)\n", i, bitsType, pattern)
	}
	fmt.Fprintf(src, `  partial_sum: u32 = 0
  i: u32 = 0
  while i < u32(%[1]d) {
    j: u32 = 0
    while j < u32(%[1]d) {
      a: %[2]s = %[2]s_bits_%[3]s(patterns[i])
      b: %[2]s = %[2]s_bits_%[3]s(patterns[j])
      // The conversion is a bit cast: no NaN is quieted or canonicalized.
      assert(%[3]s_bits_%[2]s(a) == patterns[i])
      expected: u32 = code(cmp.compare(i, j))
      assert(code(cmp.total_%[2]s(a, b)) == expected)
      assert(code(cmp.total_bits_%[3]s(patterns[i], patterns[j])) == expected)
      assert(code(cmp.compare(cmp.total_key_%[2]s(a), cmp.total_key_%[2]s(b))) == expected)
      assert(cmp.total_key_%[2]s(a) == cmp.total_key_bits_%[3]s(patterns[i]))
      assert(cmp.is_less_or_equal(cmp.total_%[2]s(a, b)) == total_order(a, b))
      assert(code(cmp.total_%[2]s(a, b)) == code(cmp.reverse(cmp.total_%[2]s(b, a))))
      partial: Option[Ordering] = cmp.partial_%[2]s(a, b)
      partial_code: u32 = partial ? | .Some(o) => code(o) | .None => u32(3)
      partial_sum = partial_sum * u32(5) + partial_code
      unordered: Bool = is_nan(a) || is_nan(b)
      assert((partial_code == u32(3)) == unordered)
      assert(unordered || ((partial_code == u32(0)) == (a < b) && (partial_code == u32(1)) == (a == b) && (partial_code == u32(2)) == (a > b)))
      // The total order refines the partial one.
      assert(partial_code != u32(0) || expected == u32(0))
      assert(partial_code != u32(2) || expected == u32(2))
      k: u32 = 0
      while k < u32(%[1]d) {
        c: %[2]s = %[2]s_bits_%[3]s(patterns[k])
        assert(!(cmp.is_less_or_equal(cmp.total_%[2]s(a, b)) && cmp.is_less_or_equal(cmp.total_%[2]s(b, c))) || cmp.is_less_or_equal(cmp.total_%[2]s(a, c)))
        k = k + u32(1)
      }
      j = j + u32(1)
    }
    i = i + u32(1)
  }
  assert(partial_sum == u32(%[4]d))
}

`, n, width, bitsType, cmpPartialChecksum(t, sorted, wide))
}

// cmpBytesChecks emits the bytes.order section: the corpus is laid out in
// ascending bytes.Compare order, so again index order is the expectation.
func cmpBytesChecks(t *testing.T, src *strings.Builder) {
	t.Helper()
	corpus := [][]byte{
		{}, {0}, {0, 0}, {0, 1}, {0, 255}, {1}, {1, 0}, {1, 2, 3}, {1, 2, 3, 0}, {1, 2, 4},
		{127}, {128}, {128, 0}, {254, 255}, {255}, {255, 0}, {255, 255}, {255, 255, 255},
	}
	slices.SortFunc(corpus, bytes.Compare)
	for i := 1; i < len(corpus); i++ {
		if bytes.Compare(corpus[i-1], corpus[i]) >= 0 {
			t.Fatalf("byte corpus is not strictly ascending at %d", i)
		}
	}
	var data []byte
	starts := make([]int, len(corpus)+1)
	for i, item := range corpus {
		starts[i] = len(data)
		data = append(data, item...)
	}
	starts[len(corpus)] = len(data)
	fmt.Fprintf(src, "check_bytes: (): () {\n  data: [%d]u8\n  starts: [%d]u32\n", len(data), len(starts))
	for i, value := range data {
		fmt.Fprintf(src, "  data[u32(%d)] = u8(%d)\n", i, value)
	}
	for i, start := range starts {
		fmt.Fprintf(src, "  starts[u32(%d)] = u32(%d)\n", i, start)
	}
	fmt.Fprintf(src, `  all: []u8 = view(&data)
  i: u32 = 0
  while i < u32(%[1]d) {
    j: u32 = 0
    while j < u32(%[1]d) {
      left: []u8 = all[starts[i]:starts[i + u32(1)]]
      right: []u8 = all[starts[j]:starts[j + u32(1)]]
      order: Ordering = bytes.order(left, right)
      assert(code(order) == code(cmp.compare(i, j)))
      assert(bytes.compare(left, right) == cmp.sign(order))
      assert(cmp.is_equal(order) == bytes.equal(left, right))
      j = j + u32(1)
    }
    i = i + u32(1)
  }
}

`, len(corpus))
}

// qualifiedCmpProgram generates the test program. carrySignaling32 selects
// whether binary32 signaling NaNs are carried through f32 values; their
// patterns are ordered through total_bits_u32 either way.
func qualifiedCmpProgram(t *testing.T, carrySignaling32 bool) string {
	t.Helper()
	var src strings.Builder
	src.WriteString(`package main

import("bytes")
import("cmp")

code: (o: Ordering): u32 = o ?
  | .Less => u32(0)
  | .Equal => u32(1)
  | .Greater => u32(2)

ordering_of: (index: u32): Ordering = index == u32(0) ? .Less | (index == u32(1) ? .Equal | .Greater)

// Every law of the three-element algebra, over all 3, 9, and 27 cases.
check_ordering: (): () {
  a: u32 = 0
  while a < u32(3) {
    x: Ordering = ordering_of(a)
    assert(code(x) == a)
    assert(code(cmp.reverse(x)) == u32(2) - a)
    assert(code(cmp.reverse(cmp.reverse(x))) == a)
    assert(cmp.sign(x) == i32_bits_u32(a) - 1)
    assert(cmp.is_less(x) == (a == u32(0)) && cmp.is_equal(x) == (a == u32(1)) && cmp.is_greater(x) == (a == u32(2)))
    assert(cmp.is_less_or_equal(x) == (a != u32(2)) && cmp.is_greater_or_equal(x) == (a != u32(0)) && cmp.is_not_equal(x) == (a != u32(1)))
    assert(code(cmp.then(.Equal, x)) == a && code(cmp.then(x, .Equal)) == a)
    assert(code(cmp.then(.Less, x)) == u32(0) && code(cmp.then(.Greater, x)) == u32(2))
    b: u32 = 0
    while b < u32(3) {
      y: Ordering = ordering_of(b)
      assert(code(cmp.then(x, y)) == (a == u32(1) ? b | a))
      assert(code(cmp.reverse(cmp.then(x, y))) == code(cmp.then(cmp.reverse(x), cmp.reverse(y))))
      c: u32 = 0
      while c < u32(3) {
        z: Ordering = ordering_of(c)
        assert(code(cmp.then(cmp.then(x, y), z)) == code(cmp.then(x, cmp.then(y, z))))
        c = c + u32(1)
      }
      b = b + u32(1)
    }
    a = a + u32(1)
  }
}

`)
	// Exhaustive 8-bit: every pair of u8 and of i8, with the order laws
	// asserted in place and the results folded into Go-computed checksums.
	unsignedHighs := [5]uint8{0, 1, 127, 128, 255}
	signedHighs := [5]int8{-128, -1, 0, 1, 127}
	fmt.Fprintf(&src, `check_exhaustive_8: (): () {
  unsigned_sum: u32 = 0
  signed_sum: u32 = 0
  a: u32 = 0
  while a < u32(256) {
    b: u32 = 0
    while b < u32(256) {
      x: u8 = u8_trunc_u32(a)
      y: u8 = u8_trunc_u32(b)
      order: Ordering = cmp.compare(x, y)
      assert(code(order) == code(cmp.compare(a, b)))
      assert(code(order) == code(cmp.reverse(cmp.compare(y, x))))
      assert(cmp.is_equal(order) == (x == y) && cmp.is_less(order) == (x < y) && cmp.is_greater(order) == (x > y))
      assert(cmp.minimum(x, y) == cmp.minimum(y, x) && cmp.maximum(x, y) == cmp.maximum(y, x))
      assert(cmp.minimum(x, y) <= cmp.maximum(x, y))
      assert(cmp.maximum(x, cmp.minimum(x, y)) == x && cmp.minimum(x, cmp.maximum(x, y)) == x)
      unsigned_sum = unsigned_sum * u32(31) + code(order)
      unsigned_sum = unsigned_sum * u32(31) + u32(cmp.minimum(x, y))
      unsigned_sum = unsigned_sum * u32(31) + u32(cmp.maximum(x, y))
      unsigned_sum = unsigned_sum * u32(31) + u32(cmp.clamp(x, y, u8(%d)))
      unsigned_sum = unsigned_sum * u32(31) + u32(cmp.clamp(x, y, u8(%d)))
      unsigned_sum = unsigned_sum * u32(31) + u32(cmp.clamp(x, y, u8(%d)))
      unsigned_sum = unsigned_sum * u32(31) + u32(cmp.clamp(x, y, u8(%d)))
      unsigned_sum = unsigned_sum * u32(31) + u32(cmp.clamp(x, y, u8(%d)))

      s: i8 = i8_bits_u8(x)
      t: i8 = i8_bits_u8(y)
      signed: Ordering = cmp.compare(s, t)
      assert(code(signed) == code(cmp.reverse(cmp.compare(t, s))))
      assert(cmp.is_equal(signed) == (s == t) && cmp.is_less(signed) == (s < t) && cmp.is_greater(signed) == (s > t))
      assert(cmp.minimum(s, t) == cmp.minimum(t, s) && cmp.maximum(s, t) == cmp.maximum(t, s))
      assert(cmp.minimum(s, t) <= cmp.maximum(s, t))
      assert(cmp.maximum(s, cmp.minimum(s, t)) == s && cmp.minimum(s, cmp.maximum(s, t)) == s)
      signed_sum = signed_sum * u32(31) + code(signed)
      signed_sum = signed_sum * u32(31) + u32(u8_bits_i8(cmp.minimum(s, t)))
      signed_sum = signed_sum * u32(31) + u32(u8_bits_i8(cmp.maximum(s, t)))
      signed_sum = signed_sum * u32(31) + u32(u8_bits_i8(cmp.clamp(s, t, %s)))
      signed_sum = signed_sum * u32(31) + u32(u8_bits_i8(cmp.clamp(s, t, %s)))
      signed_sum = signed_sum * u32(31) + u32(u8_bits_i8(cmp.clamp(s, t, %s)))
      signed_sum = signed_sum * u32(31) + u32(u8_bits_i8(cmp.clamp(s, t, %s)))
      signed_sum = signed_sum * u32(31) + u32(u8_bits_i8(cmp.clamp(s, t, %s)))
      b = b + u32(1)
    }
    a = a + u32(1)
  }
  assert(unsigned_sum == u32(%d))
  assert(signed_sum == u32(%d))
}

`,
		unsignedHighs[0], unsignedHighs[1], unsignedHighs[2], unsignedHighs[3], unsignedHighs[4],
		cmpLiteral("i8", signedHighs[0], math.MinInt8), cmpLiteral("i8", signedHighs[1], math.MinInt8),
		cmpLiteral("i8", signedHighs[2], math.MinInt8), cmpLiteral("i8", signedHighs[3], math.MinInt8),
		cmpLiteral("i8", signedHighs[4], math.MinInt8),
		cmpExhaustive8(unsignedHighs), cmpExhaustive8(signedHighs))

	// Boundary values of every width and both signednesses.
	cmpBoundaryChecks(&src, "u8", uint8(0), []uint8{0, 1, 2, 127, 128, 254, 255}, []uint8{0, 1, 128, 255})
	cmpBoundaryChecks(&src, "u16", uint16(0), []uint16{0, 1, 255, 256, 32767, 32768, 65534, 65535}, []uint16{0, 1, 32768, 65535})
	cmpBoundaryChecks(&src, "u32", uint32(0), []uint32{0, 1, 65535, 65536, math.MaxInt32, math.MaxInt32 + 1, math.MaxUint32 - 1, math.MaxUint32}, []uint32{0, 1, math.MaxInt32 + 1, math.MaxUint32})
	cmpBoundaryChecks(&src, "u64", uint64(0), []uint64{0, 1, math.MaxUint32, math.MaxUint32 + 1, math.MaxInt64, math.MaxInt64 + 1, math.MaxUint64 - 1, math.MaxUint64}, []uint64{0, 1, math.MaxInt64 + 1, math.MaxUint64})
	cmpBoundaryChecks(&src, "i8", int8(math.MinInt8), []int8{math.MinInt8, math.MinInt8 + 1, -2, -1, 0, 1, math.MaxInt8 - 1, math.MaxInt8}, []int8{math.MinInt8, -1, 0, math.MaxInt8})
	cmpBoundaryChecks(&src, "i16", int16(math.MinInt16), []int16{math.MinInt16, math.MinInt16 + 1, -129, -1, 0, 1, 128, math.MaxInt16 - 1, math.MaxInt16}, []int16{math.MinInt16, -1, 0, math.MaxInt16})
	cmpBoundaryChecks(&src, "i32", int32(math.MinInt32), []int32{math.MinInt32, math.MinInt32 + 1, -32769, -1, 0, 1, 32768, math.MaxInt32 - 1, math.MaxInt32}, []int32{math.MinInt32, -1, 0, math.MaxInt32})
	cmpBoundaryChecks(&src, "i64", int64(math.MinInt64), []int64{math.MinInt64, math.MinInt64 + 1, math.MinInt32 - 1, -1, 0, 1, math.MaxInt32 + 1, math.MaxInt64 - 1, math.MaxInt64}, []int64{math.MinInt64, -1, 0, math.MaxInt64})

	carried32 := cmpFloatPatterns32
	if !carrySignaling32 {
		carried32 = slices.DeleteFunc(slices.Clone(cmpFloatPatterns32), cmpSignaling32)
	}
	cmpFloatChecks(t, &src, cmpFloatPatterns64, true)
	cmpFloatChecks(t, &src, carried32, false)
	cmpPatternChecks(t, &src, cmpFloatPatterns64, true)
	cmpPatternChecks(t, &src, cmpFloatPatterns32, false)
	cmpBytesChecks(t, &src)

	src.WriteString(`// u128 orders unsigned above the machine word, and the float intrinsics min,
// max, and abs keep their meaning beside the package.
check_wide_and_intrinsics: (): () {
  top: u128 = u128(18446744073709551615) * u128(18446744073709551615)
  word: u128 = u128(18446744073709551615)
  assert(cmp.is_greater(cmp.compare(top, word)) && cmp.is_less(cmp.compare(word, top)) && cmp.is_equal(cmp.compare(top, top)))
  assert(cmp.minimum(top, word) == word && cmp.maximum(top, word) == top && cmp.clamp(top, u128(0), word) == word)
  negative_zero: f64 = -0.0
  zero: f64 = 0.0
  assert(u64_bits_f64(min(zero, negative_zero)) == u64_bits_f64(negative_zero))
  assert(u64_bits_f64(max(negative_zero, zero)) == u64_bits_f64(zero))
  assert(abs(-1.5) == 1.5 && max(1.5, 2.5) == 2.5)
}

main: (): i32 {
  check_ordering()
  check_exhaustive_8()
  check_u8()
  check_u16()
  check_u32()
  check_u64()
  check_i8()
  check_i16()
  check_i32()
  check_i64()
  check_f64()
  check_f32()
  check_bits_u64()
  check_bits_u32()
  check_bytes()
  check_wide_and_intrinsics()
  42
}
`)
	return src.String()
}

func cmpModule(t *testing.T, program string) string {
	t.Helper()
	return writeModule(t, map[string]string{
		"oak.mod":  "module example.com/cmp-test\noak 0.1.0\n",
		"main.oak": program,
	})
}

func TestE2EStdlibCmpPackage(t *testing.T) {
	root := cmpModule(t, qualifiedCmpProgram(t, true))
	comp := New().WithPackageDir(root)
	output, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, forbidden := range []string{
		"malloc(", "calloc(", "realloc(", "OAK_UNSUPPORTED",
		"oak_strings__", "oak_json__", "oak_encoding__", "oak_endian__",
	} {
		if strings.Contains(output, forbidden) {
			t.Fatalf("qualified cmp package emitted forbidden %q", forbidden)
		}
	}
	// The interpreter carries an f32 as a Go float64, and that widening
	// quiets a signaling NaN, so f32_bits_u32 is not a bit cast there for
	// those patterns (TestE2EStdlibCmpInterpreterQuietsSignalingF32 pins the
	// divergence). The interpreted program therefore carries every f32
	// pattern except the signaling NaNs; the compiled program carries all.
	interpreted := cmpModule(t, qualifiedCmpProgram(t, false))
	if got := interpretModule(t, interpreted); got != 42 {
		t.Fatalf("interpreter returned %d, want 42", got)
	}
	code, abnormal := buildPackageAndRun(t, comp)
	if abnormal || code != 42 {
		t.Fatalf("compiled cmp package exited (%d, abnormal=%v)", code, abnormal)
	}
}

// A known interpreter divergence this package's tests must route around:
// f32_bits_u32 of a signaling NaN pattern round-trips exactly in compiled
// code and comes back quieted from the interpreter. When the interpreter is
// fixed this test fails, and the carrySignaling32 split above should go.
func TestE2EStdlibCmpInterpreterQuietsSignalingF32(t *testing.T) {
	program := `package main

main: (): i32 {
  x: f32 = f32_bits_u32(u32(2139095041))
  u32_bits_f32(x) == u32(2139095041) ? 42 | (u32_bits_f32(x) == u32(2143289345) ? 7 | 1)
}
`
	code, abnormal := buildAndRun(t, "cmp_signaling_f32", program)
	if abnormal || code != 42 {
		t.Fatalf("compiled bit cast exited (%d, abnormal=%v), want the exact pattern", code, abnormal)
	}
	if got := interpretModule(t, cmpModule(t, program)); got != 7 {
		t.Fatalf("interpreter returned %d; 42 means the bit cast is now exact and the f32 split in TestE2EStdlibCmpPackage can be removed", got)
	}
}

// Ordering has one nominal identity: the core type the cmp package consumes
// is the type derive.compare produces, the type the flat prelude's
// bytes_order returns, and the type bytes.order returns.
func TestE2EStdlibCmpOrderingIdentity(t *testing.T) {
	root := cmpModule(t, `package main

import(std)
import("bytes")
import("cmp")

Version: type = struct { major: u32, minor: u32 }
Kind: type = Plain | Tagged: u16

version_order: (a: Version, b: Version): Ordering = derive.compare
kind_order: (a: Kind, b: Kind): Ordering = derive.compare

// Root declarations named like package members stay the root's own.
compare: (a: Version, b: Version): Ordering = cmp.then(cmp.compare(a.major, b.major), cmp.compare(a.minor, b.minor))
reverse: (): u32 = u32(7)

main: (): i32 {
  old := Version { major: 1, minor: 9 }
  new := Version { major: 2, minor: 0 }
  assert(cmp.is_less(version_order(old, new)) && cmp.is_greater(version_order(new, old)) && cmp.is_equal(version_order(old, old)))
  assert(cmp.sign(compare(old, new)) == cmp.sign(version_order(old, new)))
  assert(cmp.sign(compare(new, old)) == cmp.sign(version_order(new, old)))
  assert(cmp.is_less(kind_order(Kind.Plain, Kind.Tagged(1))) && cmp.is_greater(cmp.reverse(kind_order(Kind.Tagged(1), Kind.Tagged(2)))))
  left: [2]u8
  right: [2]u8
  left[0] = u8(1)
  right[0] = u8(2)
  flat: Ordering = bytes_order(view(&left), view(&right))
  qualified: Ordering = bytes.order(view(&left), view(&right))
  assert(cmp.is_less(flat) && cmp.is_less(qualified))
  assert(bytes_compare(view(&left), view(&right)) == cmp.sign(flat) && bytes.compare(view(&right), view(&left)) == 1)
  lexicographic: Ordering = cmp.then(flat, version_order(new, old))
  assert(cmp.is_less(lexicographic) && reverse() == u32(7))
  42
}
`)
	if got := interpretModule(t, root); got != 42 {
		t.Fatalf("interpreter returned %d, want 42", got)
	}
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("compiled program exited (%d, abnormal=%v)", code, abnormal)
	}
}

// The integer operations reject floating-point operands at compile time: a
// NaN would otherwise receive an Ordering it does not have.
func TestE2EStdlibCmpRejectsFloatOperands(t *testing.T) {
	for _, call := range []string{
		"cmp.is_less(cmp.compare(x, y))",
		"cmp.minimum(x, y) == x",
		"cmp.maximum(x, y) == x",
		"cmp.clamp(x, y, y) == x",
	} {
		for _, width := range []string{"f32", "f64"} {
			root := cmpModule(t, fmt.Sprintf(`package main

import("cmp")

main: (): i32 {
  x: %[1]s = 1.0
  y: %[1]s = 2.0
  %[2]s ? 42 | 1
}
`, width, call))
			_, err := New().WithPackageDir(root).EmitC().Get()
			if err == nil {
				t.Fatalf("%s over %s compiled; a float operand must be rejected", call, width)
			}
			if !strings.Contains(err.Error(), "floating-point") || !strings.Contains(err.Error(), "cmp.oak") {
				t.Fatalf("%s over %s: rejection does not name the float operand in cmp.oak: %v", call, width, err)
			}
		}
	}
}
