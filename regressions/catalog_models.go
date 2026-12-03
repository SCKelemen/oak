package regressions

import (
	"math"
	"math/big"
	"math/bits"
)

// What each member of the catalogs computes, written from the
// specification and from nothing of the compiler: the value a generated
// program states is computed here (catalog_programs.go), so a lane that
// computes a member otherwise does not give it, and a defect that every
// lane shares is seen where the specification says what is right. A lane
// is a list of 64-bit words, one for each lane of a vector, each within
// the lane's width.

// catalogShape is one vector type of docs/spec/93-simd.md section 1.1, or
// one lane type of the scalable vectors of its section 4.
type catalogShape struct {
	// Type is the library's member ("U32x4", "ScalableU32") and Suffix what
	// an operation's name ends in ("u32x4", "active_u32").
	Type, Suffix string
	// Elem is the lane's type, Bits its width and Lanes the number of
	// lanes: for a scalable vector, the lanes every realization has.
	Elem        string
	Bits, Lanes int
	// Float marks the floating-point vectors (docs/spec/20-types.md
	// section 11.3.7), and Scalable the vectors of an active extent.
	Float, Scalable bool
}

// catalogShapes are the vector types the catalogs name.
var catalogShapes = []catalogShape{
	{Type: "U8x16", Suffix: "u8x16", Elem: "u8", Bits: 8, Lanes: 16},
	{Type: "U16x8", Suffix: "u16x8", Elem: "u16", Bits: 16, Lanes: 8},
	{Type: "U32x4", Suffix: "u32x4", Elem: "u32", Bits: 32, Lanes: 4},
	{Type: "U64x2", Suffix: "u64x2", Elem: "u64", Bits: 64, Lanes: 2},
	{Type: "F32x4", Suffix: "f32x4", Elem: "f32", Bits: 32, Lanes: 4, Float: true},
	{Type: "F64x2", Suffix: "f64x2", Elem: "f64", Bits: 64, Lanes: 2, Float: true},
	// The capacity of the portable realization, which is the least of any
	// (docs/spec/93-simd.md section 4, "Realizations"): an extent asked
	// for within it is the extent every realization gives.
	{Type: "ScalableU8", Suffix: "active_u8", Elem: "u8", Bits: 8, Lanes: 16, Scalable: true},
	{Type: "ScalableU32", Suffix: "active_u32", Elem: "u32", Bits: 32, Lanes: 4, Scalable: true},
}

// mask is the largest value of a lane.
func (s catalogShape) mask() uint64 {
	if s.Bits == 64 {
		return ^uint64(0)
	}
	return 1<<s.Bits - 1
}

// carrier is the unsigned integer type of a lane's width, which a table of
// the lanes' bit patterns has.
func (s catalogShape) carrier() string {
	switch s.Bits {
	case 8:
		return "u8"
	case 16:
		return "u16"
	case 32:
		return "u32"
	}
	return "u64"
}

// integerLane is a lane-wise operation of the integer vectors
// (docs/spec/93-simd.md section 1.2, and section 4.1 for the comparisons
// that only the scalable vectors have): wrapping arithmetic, the bitwise
// operations, the unsigned orders, a saturating subtraction, and the
// comparisons, whose lane is all ones where the comparison holds.
func integerLane(operation string, x, y, mask uint64) (lane uint64, known bool) {
	switch operation {
	case "add":
		return (x + y) & mask, true
	case "sub":
		return (x - y) & mask, true
	case "subs":
		if y <= x {
			return x - y, true
		}
		return 0, true
	case "and":
		return x & y, true
	case "or":
		return x | y, true
	case "xor":
		return x ^ y, true
	case "min":
		return min(x, y), true
	case "max":
		return max(x, y), true
	case "eq":
		return holds(x == y, mask), true
	case "ne":
		return holds(x != y, mask), true
	case "lt":
		return holds(x < y, mask), true
	case "gt":
		return holds(x > y, mask), true
	}
	return 0, false
}

// holds is the lane of a mask: all ones where the condition holds.
func holds(condition bool, mask uint64) uint64 {
	if condition {
		return mask
	}
	return 0
}

// anyLane and allLane are the two reductions: some lane is not zero, and
// every lane is not zero.
func anyLane(lanes []uint64) bool {
	for _, lane := range lanes {
		if lane != 0 {
			return true
		}
	}
	return false
}

func allLane(lanes []uint64) bool {
	for _, lane := range lanes {
		if lane == 0 {
			return false
		}
	}
	return true
}

// movemask has bit i set where the top bit of lane i is.
func movemask(lanes []uint64, width int) uint64 {
	mask := uint64(0)
	for i, lane := range lanes {
		mask |= lane >> (width - 1) & 1 << i
	}
	return mask
}

// tableLookup is `simd.tbl_u8x16`: lane i is table[index[i]] where the
// index is below sixteen, and zero where it is not.
func tableLookup(table, index []uint64) []uint64 {
	out := make([]uint64, len(index))
	for i, at := range index {
		if at < uint64(len(table)) {
			out[i] = table[at]
		}
	}
	return out
}

// previous is `simd.prev_u8x16`: the sixteen bytes that end n before the
// end of previous and current put together.
func previous(before, current []uint64, n int) []uint64 {
	out := make([]uint64, len(current))
	for i := range out {
		if i < n {
			out[i] = before[len(before)-n+i]
		} else {
			out[i] = current[i-n]
		}
	}
	return out
}

// trailingZeros and populationCount are the two consumers of a mask
// (docs/spec/93-simd.md section 1.2): `ctz` of zero is the width.
func trailingZeros(x uint64, width int) uint64 {
	if x == 0 {
		return uint64(width)
	}
	return uint64(bits.TrailingZeros64(x))
}

func populationCount(x uint64) uint64 { return uint64(bits.OnesCount64(x)) }

// scalarInstruction is a scalar instruction function of `arm64`
// (docs/spec/92-ffi.md section 3.2). The rotation takes its count modulo
// the width, and `umulh` is the high word of the 128-bit product.
func scalarInstruction(member string, x, y uint64) (result uint64, known bool) {
	switch member {
	case "rev32":
		return uint64(bits.ReverseBytes32(uint32(x))), true
	case "rev64":
		return bits.ReverseBytes64(x), true
	case "rbit32":
		return uint64(bits.Reverse32(uint32(x))), true
	case "rbit64":
		return bits.Reverse64(x), true
	case "clz32":
		return uint64(bits.LeadingZeros32(uint32(x))), true
	case "clz64":
		return uint64(bits.LeadingZeros64(x)), true
	case "cnt32":
		return uint64(bits.OnesCount32(uint32(x))), true
	case "cnt64":
		return uint64(bits.OnesCount64(x)), true
	case "rorv32":
		return uint64(bits.RotateLeft32(uint32(x), -int(y%32))), true
	case "rorv64":
		return bits.RotateLeft64(x, -int(y%64)), true
	case "umulh":
		high, _ := bits.Mul64(x, y)
		return high, true
	}
	return 0, false
}

// A floating-point lane is its bit pattern. floatKind is what the pattern
// is in its format.
type floatFormat struct {
	bits               int
	exponent, fraction int
}

var (
	binary32 = floatFormat{bits: 32, exponent: 8, fraction: 23}
	binary64 = floatFormat{bits: 64, exponent: 11, fraction: 52}
)

func (s catalogShape) format() floatFormat {
	if s.Bits == 32 {
		return binary32
	}
	return binary64
}

func (f floatFormat) sign() uint64 { return 1 << (f.bits - 1) }

func (f floatFormat) nan(pattern uint64) bool {
	exponent := pattern >> f.fraction & (1<<f.exponent - 1)
	return exponent == 1<<f.exponent-1 && pattern&(1<<f.fraction-1) != 0
}

// quiet is the pattern the suite writes for "some NaN": which NaN an
// operation yields is the implementation's (docs/spec/20-types.md section
// 11.3.3), so a program reads every NaN an operation computed as this one.
func (f floatFormat) quiet() uint64 {
	return (1<<f.exponent-1)<<f.fraction | 1<<(f.fraction-1)
}

// value is the pattern as a binary64, which holds every binary32 exactly.
func (f floatFormat) value(pattern uint64) float64 {
	if f.bits == 32 {
		return float64(math.Float32frombits(uint32(pattern)))
	}
	return math.Float64frombits(pattern)
}

// round is the pattern of the format's value nearest to an exact rational,
// ties to even (section 11.3.3): negative says which zero an exact zero or
// a value that rounds to zero is.
func (f floatFormat) round(exact *big.Rat, negative bool) uint64 {
	var pattern uint64
	if f.bits == 32 {
		nearest, _ := exact.Float32()
		pattern = uint64(math.Float32bits(nearest))
	} else {
		nearest, _ := exact.Float64()
		pattern = math.Float64bits(nearest)
	}
	if pattern&^f.sign() == 0 {
		// A zero has the sign the operation's rule gives it.
		pattern = 0
		if negative {
			pattern = f.sign()
		}
	}
	return pattern
}

// rational is a finite pattern's exact value.
func (f floatFormat) rational(pattern uint64) *big.Rat {
	return new(big.Rat).SetFloat64(f.value(pattern))
}

func (f floatFormat) infinite(pattern uint64) bool {
	return math.IsInf(f.value(pattern), 0)
}

func (f floatFormat) negative(pattern uint64) bool { return pattern&f.sign() != 0 }

func (f floatFormat) zero(pattern uint64) bool { return pattern&^f.sign() == 0 }

// infinity is the pattern of an infinity of a sign.
func (f floatFormat) infinity(negative bool) uint64 {
	pattern := uint64(1<<f.exponent-1) << f.fraction
	if negative {
		pattern |= f.sign()
	}
	return pattern
}

// sum is x + y in one rounding. The sum of two infinities of opposite
// signs is a NaN; an exact zero is negative only when both operands are
// (section 11.3.3: IEEE 754 addition under round to nearest).
func (f floatFormat) sum(x, y uint64) uint64 {
	switch {
	case f.nan(x) || f.nan(y):
		return f.quiet()
	case f.infinite(x) && f.infinite(y):
		if f.negative(x) != f.negative(y) {
			return f.quiet()
		}
		return x
	case f.infinite(x):
		return x
	case f.infinite(y):
		return y
	}
	exact := new(big.Rat).Add(f.rational(x), f.rational(y))
	if exact.Sign() == 0 {
		return f.round(exact, f.negative(x) && f.negative(y))
	}
	return f.round(exact, exact.Sign() < 0)
}

// negate flips the sign bit, which is what negation is: of a NaN too.
func (f floatFormat) negate(x uint64) uint64 { return x ^ f.sign() }

// product is x * y in one rounding: an infinity times a zero is a NaN, and
// the sign of any other product is the signs' difference.
func (f floatFormat) product(x, y uint64) uint64 {
	negative := f.negative(x) != f.negative(y)
	switch {
	case f.nan(x) || f.nan(y):
		return f.quiet()
	case f.infinite(x) || f.infinite(y):
		if f.zero(x) || f.zero(y) {
			return f.quiet()
		}
		return f.infinity(negative)
	}
	return f.round(new(big.Rat).Mul(f.rational(x), f.rational(y)), negative)
}

// quotient is x / y in one rounding: zero by zero and infinity by infinity
// are NaNs, and a finite value by zero is an infinity.
func (f floatFormat) quotient(x, y uint64) uint64 {
	negative := f.negative(x) != f.negative(y)
	switch {
	case f.nan(x) || f.nan(y):
		return f.quiet()
	case f.infinite(x) && f.infinite(y), f.zero(x) && f.zero(y):
		return f.quiet()
	case f.infinite(x) || f.zero(y):
		return f.infinity(negative)
	case f.infinite(y):
		return f.round(new(big.Rat), negative)
	}
	return f.round(new(big.Rat).Quo(f.rational(x), f.rational(y)), negative)
}

// fused is x * y + z in one rounding (section 11.3.7, `fma`).
func (f floatFormat) fused(x, y, z uint64) uint64 {
	negative := f.negative(x) != f.negative(y)
	switch {
	case f.nan(x) || f.nan(y) || f.nan(z):
		return f.quiet()
	case f.infinite(x) || f.infinite(y):
		if f.zero(x) || f.zero(y) {
			return f.quiet()
		}
		if f.infinite(z) && f.negative(z) != negative {
			return f.quiet()
		}
		return f.infinity(negative)
	case f.infinite(z):
		return z
	}
	product := new(big.Rat).Mul(f.rational(x), f.rational(y))
	exact := new(big.Rat).Add(product, f.rational(z))
	if exact.Sign() == 0 {
		// An exact zero: the product and the addend are zeros or cancel.
		// It is negative only when both are negative zeros.
		return f.round(exact, product.Sign() == 0 && negative && f.negative(z) && f.zero(z))
	}
	return f.round(exact, exact.Sign() < 0)
}

// least and greatest are IEEE 754-2019 minimum and maximum (section
// 11.3.7): a NaN operand yields a NaN, and the negative zero orders below
// the positive one.
func (f floatFormat) least(x, y uint64) uint64 {
	switch {
	case f.nan(x) || f.nan(y):
		return f.quiet()
	case f.zero(x) && f.zero(y):
		return x | y
	case f.value(y) < f.value(x):
		return y
	}
	return x
}

func (f floatFormat) greatest(x, y uint64) uint64 {
	switch {
	case f.nan(x) || f.nan(y):
		return f.quiet()
	case f.zero(x) && f.zero(y):
		return x & y
	case f.value(y) > f.value(x):
		return y
	}
	return x
}

// root is the square root in one rounding: of a negative value a NaN, of
// either zero itself.
func (f floatFormat) root(x uint64) uint64 {
	switch {
	case f.nan(x):
		return f.quiet()
	case f.zero(x):
		return x
	case f.negative(x):
		return f.quiet()
	case f.infinite(x):
		return x
	}
	// The square root of a binary64 is correctly rounded by the host, and
	// that of a binary32 rounded again from binary64 is its correct
	// rounding: the binary64 result holds more than twice the digits.
	root := math.Sqrt(f.value(x))
	if f.bits == 32 {
		return uint64(math.Float32bits(float32(root)))
	}
	return math.Float64bits(root)
}

// floatLane is a lane-wise operation of the floating-point vectors
// (docs/spec/93-simd.md section 1.2a) on bit patterns. copies says that
// the operation copies a pattern and computes nothing: its result is
// compared bit for bit, and a NaN it computed is some NaN.
func (f floatFormat) lane(operation string, x, y, z uint64) (lane uint64, copies, known bool) {
	switch operation {
	case "add":
		return f.sum(x, y), false, true
	case "sub":
		// x - y is x + (-y), with the NaN of the operation.
		if f.nan(x) || f.nan(y) {
			return f.quiet(), false, true
		}
		return f.sum(x, f.negate(y)), false, true
	case "mul":
		return f.product(x, y), false, true
	case "div":
		return f.quotient(x, y), false, true
	case "min":
		return f.least(x, y), false, true
	case "max":
		return f.greatest(x, y), false, true
	case "fma":
		return f.fused(x, y, z), false, true
	case "sqrt":
		return f.root(x), false, true
	case "neg":
		return f.negate(x), true, true
	case "abs":
		return x &^ f.sign(), true, true
	}
	return 0, false, false
}

// pairwise is `simd.reduce_add` of a floating-point vector: (l0 + l1) +
// (l2 + l3) for four lanes and l0 + l1 for two, the grouping being the
// operation's meaning (section 1.2a).
func (f floatFormat) pairwise(lanes []uint64) uint64 {
	if len(lanes) == 2 {
		return f.sum(lanes[0], lanes[1])
	}
	return f.sum(f.sum(lanes[0], lanes[1]), f.sum(lanes[2], lanes[3]))
}
