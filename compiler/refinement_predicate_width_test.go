package compiler

import (
	"fmt"
	"math/big"
	"strconv"
	"testing"
)

// Reduce the unbounded result modulo the operand type, then interpret the
// residue as signed only for a signed source type.
func predicateInteger(value *big.Int, typ string) *big.Int {
	width, _ := strconv.Atoi(typ[1:])
	modulus := new(big.Int).Lsh(big.NewInt(1), uint(width))
	result := new(big.Int).Mod(value, modulus)
	if typ[0] == 'i' && result.Bit(width-1) != 0 {
		result.Sub(result, modulus)
	}
	return result
}

func TestScalarPredicateWidthsMatchIntegers(t *testing.T) {
	for _, tc := range []struct {
		name, base, inner, outer string
		value, delta, scale      int64
	}{
		{"widen before addition", "u8", "u16", "u16", 1, 255, 3},
		{"wrap before widening", "u8", "u8", "u16", 255, 1, 3},
		{"wide signed addition", "i8", "i16", "i16", 127, 1, 3},
		{"sign extend negative intermediate", "i8", "i8", "i16", 127, 1, 3},
		{"widen unsigned to signed", "u8", "u8", "i16", 1, 254, 2},
		{"wrap wide product", "u8", "u32", "u32", 3, 4294967292, 3},
		{"use full u64 result", "u16", "u32", "u64", 1, 4294967294, 4294967295},
		{"signed 64-bit product", "i32", "i32", "i64", 2147483647, 1, 2147483649},
	} {
		t.Run(tc.name, func(t *testing.T) {
			sum := predicateInteger(new(big.Int).Add(big.NewInt(tc.value), big.NewInt(tc.delta)), tc.inner)
			expected := predicateInteger(new(big.Int).Mul(sum, big.NewInt(tc.scale)), tc.outer)
			product := fmt.Sprintf("%s(%s(value) + %s(%d)) * %s(%d)", tc.outer, tc.inner, tc.inner, tc.delta, tc.outer, tc.scale)
			// Distinct results can coincide modulo the base width. Comparing
			// them distinguishes per-operator rounding from uniform rounding.
			baseBits, _ := strconv.Atoi(tc.base[1:])
			oneBasePeriod := new(big.Int).Lsh(big.NewInt(1), uint(baseBits))
			congruent := predicateInteger(new(big.Int).Add(expected, oneBasePeriod), tc.outer)
			for _, comparison := range []struct {
				op   string
				rhs  *big.Int
				want bool
			}{
				{"==", expected, true},
				{"!=", expected, false},
				{"==", congruent, expected.Cmp(congruent) == 0},
			} {
				src := fmt.Sprintf("R: type = %s where (%s) %s %s(%s)\nf: (): R = R(%s(%d))", tc.base, product, comparison.op, tc.outer, comparison.rhs, tc.base, tc.value)
				model, err := New().WithSource("predicate_width.oak", src).Check().Get()
				if err != nil {
					t.Fatal(err)
				}
				guarded, discharged := model.TypeChecker.RefinementConstructions()
				if (discharged == 1) != comparison.want || guarded+discharged != 1 {
					t.Fatalf("%s: guarded %d, discharged %d, exact product %s", src, guarded, discharged, expected)
				}
			}
		})
	}
}

func TestScalarPredicateComparisonAndConversions(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		discharged   int
	}{
		{"larger intermediate", "R: type = u8 where u16(value) + u16(255) < u16(10)\nf: (): R = R(u8(1))", 0},
		{"signed comparison", "R: type = u8 where i16(value) - i16(200) < i16(0)\nf: (): R = R(u8(1))", 1},
		{"promoted comparison", "R: type = i8 where value + i8(1) < i16(0)\nf: (): R = R(i8(127))", 1},
		{"promoted arithmetic", "R: type = u8 where value + u16(255) > u16(255)\nf: (): R = R(u8(1))", 1},
		{"signed division wraps", "R: type = i8 where (value + i8(1)) / i8(-1) == value + i8(1)\nf: (): R = R(i8(127))", 1},
		{"remainder after widening", "R: type = u8 where u16(value) % u16(257) == u16(0)\nf: (): R = R(u8(2))", 0},
		{"shift at a narrower width", "R: type = u16 where u16(u8(4) << u8(7)) == value\nf: (): R = R(u16(0))", 1},
		{"128-bit arithmetic keeps guard", "R: type = u128 where value * u128(4294967296) * u128(4294967296) == u128(0)\nf: (): R = R(u128(1))", 0},
		{"same predicate at a different width", "A: type = u8 where value + 1 == 0\nB: type = u16 where value + 1 == 0\nf: (a: A): B = B(a)", 0},
		{"same predicate at the same width", "A: type = u8 where value + 1 == 0\nB: type = u8 where value + 1 == 0\nf: (a: A): B = B(a)", 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			model, err := New().WithSource("predicate_width.oak", tc.source).Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			guarded, discharged := model.TypeChecker.RefinementConstructions()
			if discharged != tc.discharged || guarded+discharged != 1 {
				t.Fatalf("guarded %d, discharged %d, want %d discharged", guarded, discharged, tc.discharged)
			}
		})
	}
}

// A constant construction and a construction from a parameter exercise
// static evaluation and the emitted predicate on the same scalar value.
func TestScalarFoldedAndCheckedPredicateAgree(t *testing.T) {
	const src = `
R: type = u8 where u16(value) + u16(255) > u16(255)
S: type = i8 where i16(value + i8(1)) < i16(0)
makeR: (x: u8): R = R(x)
makeS: (x: i8): S = S(x)
main: (): i32 {
  r: R = R(u8(1))
  s: S = S(i8(127))
  assert(r == makeR(u8(1)))
  assert(s == makeS(i8(127)))
  i32(42)
}
`
	if interpreted := interpretChecked(t, src); interpreted != 42 {
		t.Fatalf("interpreted %d, want 42", interpreted)
	}
	if compiled := buildAndReturn(t, "scalar_predicate_width", src); compiled != 42 {
		t.Fatalf("compiled %d, want 42", compiled)
	}
}
