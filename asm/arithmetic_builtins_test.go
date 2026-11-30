package asm

import (
	"fmt"
	"math/big"
	"math/rand"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// The saturating and trapping forms of the checked arithmetic family and
// the integer saturating conversions, lowered (lowerArithmetic,
// saturatingConversion), against the specification's semantics computed
// with exact integers (docs/spec/20-types.md sections 11.1 and 11.1a): the
// exact result clamped to the type's range on the side it left, or the
// exact result with a trap where it does not fit. Every operand pair at 8
// bits, the boundary values and a random sample at the wider widths.

// exactValue is the integer a width-bit pattern denotes.
func exactValue(bits uint64, width int, signed bool) *big.Int {
	v := new(big.Int).SetUint64(bits & mask(width))
	if signed && bits&(uint64(1)<<uint(width-1)) != 0 {
		v.Sub(v, new(big.Int).Lsh(big.NewInt(1), uint(width)))
	}
	return v
}

// typeRange is the least and greatest value of a fixed-width type.
func typeRange(width int, signed bool) (*big.Int, *big.Int) {
	if !signed {
		return big.NewInt(0), new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(width)), big.NewInt(1))
	}
	half := new(big.Int).Lsh(big.NewInt(1), uint(width-1))
	return new(big.Int).Neg(half), new(big.Int).Sub(half, big.NewInt(1))
}

// patternOf is the width-bit pattern of v, which is in range or wraps.
func patternOf(v *big.Int, width int) uint64 {
	modulus := new(big.Int).Lsh(big.NewInt(1), uint(width))
	r := new(big.Int).Mod(v, modulus)
	return r.Uint64()
}

// samples are the operand patterns tried at a width: all of them at 8
// bits; otherwise the boundaries of both signednesses and a random sample.
func samples(width int, rng *rand.Rand) []uint64 {
	if width == 8 {
		all := make([]uint64, 256)
		for i := range all {
			all[i] = uint64(i)
		}
		return all
	}
	m := mask(width)
	half := uint64(1) << uint(width-1)
	out := []uint64{0, 1, 2, 3, m, m - 1, m - 2, half, half - 1, half + 1, half - 2, half + 2, m / 3, m / 2}
	for i := 0; i < 40; i++ {
		out = append(out, rng.Uint64()&m, (rng.Uint64()&m)>>uint(rng.Intn(width)))
	}
	return out
}

func TestArithmeticBuiltinsMatchTheirContract(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	for _, typ := range []string{"u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64"} {
		width, signed, _ := contractBits(&ast.Identifier{Value: typ})
		least, most := typeRange(width, signed)
		for _, kind := range []string{"add", "sub", "mul"} {
			if kind == "mul" && width > 32 {
				continue // refused: TestWideProductIsRefused
			}
			for _, op := range []string{"saturating", "trapping"} {
				name := fmt.Sprintf("%s_%s_%s", typ, op, kind)
				lowered := lowerTheoremRootFixture(t, fmt.Sprintf("law: (a, b, r: %s) -> Bool = %s(a, b) == r\n", typ, name))
				if op == "saturating" && len(lowered.traps) != 0 || op == "trapping" && len(lowered.traps) != 1 {
					t.Fatalf("%s: %d trap roots", name, len(lowered.traps))
				}
				operands := samples(width, rng)
				for _, a := range operands {
					for _, b := range operands {
						x, y := exactValue(a, width, signed), exactValue(b, width, signed)
						exact := new(big.Int)
						switch kind {
						case "add":
							exact.Add(x, y)
						case "sub":
							exact.Sub(x, y)
						case "mul":
							exact.Mul(x, y)
						}
						fits := exact.Cmp(least) >= 0 && exact.Cmp(most) <= 0
						want := patternOf(exact, width)
						if op == "saturating" && !fits {
							if exact.Sign() < 0 {
								want = patternOf(least, width)
							} else {
								want = patternOf(most, width)
							}
						}
						inputs := map[string]uint64{"a": a, "b": b, "r": want}
						if got := lowered.claim.eval(inputs) & 1; got != 1 {
							t.Fatalf("%s(%v, %v): the lowered value is not %v", name, x, y, exactValue(want, width, signed))
						}
						inputs["r"] = (want + 1) & mask(width)
						if got := lowered.claim.eval(inputs) & 1; got != 0 {
							t.Fatalf("%s(%v, %v): the lowered value is also %v", name, x, y, exactValue(inputs["r"], width, signed))
						}
						if op == "trapping" {
							if trapped := lowered.traps[0].eval(inputs)&1 == 1; trapped == fits {
								t.Fatalf("%s(%v, %v): trap %v, exact result %v in range %v", name, x, y, trapped, exact, fits)
							}
						}
					}
				}
			}
		}
	}
}

func TestSaturatingIntegerConversionsMatchTheirContract(t *testing.T) {
	rng := rand.New(rand.NewSource(2))
	for _, pair := range [][2]string{
		{"u8", "u16"}, {"u8", "u32"}, {"u8", "u64"}, {"u16", "u32"}, {"u16", "u64"}, {"u32", "u64"},
		{"i8", "i16"}, {"i8", "i32"}, {"i8", "i64"}, {"i16", "i32"}, {"i16", "i64"}, {"i32", "i64"},
	} {
		target, source := pair[0], pair[1]
		n, signed, _ := contractBits(&ast.Identifier{Value: target})
		m, _, _ := contractBits(&ast.Identifier{Value: source})
		least, most := typeRange(n, signed)
		name := fmt.Sprintf("%s_saturating_%s", target, source)
		lowered := lowerTheoremRootFixture(t, fmt.Sprintf("law: (a: %s, r: %s) -> Bool = %s(a) == r\n", source, target, name))
		if len(lowered.traps) != 0 {
			t.Fatalf("%s: %d trap roots", name, len(lowered.traps))
		}
		operands := samples(m, rng)
		if m == 16 {
			operands = samples(8, rng)
			for i := range operands {
				operands[i] = operands[i]<<8 | operands[i]
			}
			operands = append(operands, samples(16, rng)...)
		}
		for _, a := range operands {
			x := exactValue(a, m, signed)
			want := x
			if x.Cmp(least) < 0 {
				want = least
			} else if x.Cmp(most) > 0 {
				want = most
			}
			inputs := map[string]uint64{"a": a, "r": patternOf(want, n)}
			if got := lowered.claim.eval(inputs) & 1; got != 1 {
				t.Fatalf("%s(%v): the lowered value is not %v", name, x, want)
			}
			inputs["r"] = (inputs["r"] + 1) & mask(n)
			if got := lowered.claim.eval(inputs) & 1; got != 0 {
				t.Fatalf("%s(%v): the lowered value is also %v", name, x, exactValue(inputs["r"], n, signed))
			}
		}
	}
}

// A 64-bit product's overflow needs its high half, which no term models:
// the forms are refused with that reason, never lowered as the wrapped
// product.
func TestWideProductIsRefused(t *testing.T) {
	for _, name := range []string{"u64_saturating_mul", "i64_saturating_mul", "u64_trapping_mul", "i64_trapping_mul"} {
		typ := name[:3]
		sig, functions := parseTheoremRootProgram(t, fmt.Sprintf("law: (a, b, r: %s) -> Bool = %s(a, b) == r\n", typ, name), "law")
		if _, undecided := lowerTheorem(sig, functions, nil, Declarations{}); undecided == nil {
			t.Errorf("%s was lowered", name)
		} else if want := "high half is not modeled"; !strings.Contains(undecided.Message, want) {
			t.Errorf("%s: refused with %q, want a reason naming the product's %s", name, undecided.Message, want)
		}
	}
}
