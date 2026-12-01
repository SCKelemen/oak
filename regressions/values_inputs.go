package regressions

import (
	"hash/fnv"
	"math"
	"math/big"
	"math/bits"
	"slices"
	"strings"
)

// The inputs of the value differential (values/README.md, "The inputs").
// An operand takes its values from classes: each class is a rule that
// yields bit patterns for an operand of an operation, and a sentence that
// says what it holds. The rows of an operation are made of the classes of
// its operands (valueRows), then of seeded random patterns.

// valueClass is one class of inputs.
type valueClass struct {
	Name string
	// Sentence says what the class holds, for the suite's page and for a
	// reader of a row.
	Sentence string
	// Corner marks a class whose values an operation of two operands takes
	// in every pair with the corner values of the other operand.
	Corner bool
	// values are the patterns the class gives operand `at` of the
	// operation; none when the class is not about that operand.
	values func(op valueOperation, at int) []word
}

// besideWider names the class of the narrower of two floating-point
// arguments, which an operation of three operands takes whole beside
// fewer of the other corner values.
const besideWider = "beside-wider"

// DefaultValueSeed seeds the random rows. A run with another seed
// (OAK_REGRESSIONS_VALUES_SEED) takes other random rows and the same class
// rows; the recorded files are those of this seed.
const DefaultValueSeed uint64 = 20261201

// How many rows an operation takes beyond the pairs of its corner values.
const (
	// unaryRandom is the number of random patterns of an operation of one
	// operand, which also takes every value of every class.
	unaryRandom = 16
	// classPairs is the number of seeded pairs of class values, and
	// randomPairs of random patterns, of an operation of two operands of
	// one type; mixedClassPairs and mixedRandomPairs are those of an
	// operation of two types.
	classPairs       = 72
	randomPairs      = 16
	mixedClassPairs  = 16
	mixedRandomPairs = 4
	// tripleCorners is how many corner values of each operand an operation
	// of three operands takes in every triple; classTriples and
	// randomTriples are its seeded rows.
	tripleCorners = 6
	classTriples  = 96
	randomTriples = 32
)

// valueClasses are the classes, in the order their values are taken. The
// sentences are the documentation of the inputs: values/README.md repeats
// them, and TestValueClasses holds the two together.
var valueClasses = []valueClass{
	{
		Name:     "zero-one",
		Sentence: "Zero, one, and minus one, which is the pattern with every bit set.",
		Corner:   true,
		values: integerOperand(func(t valueType) []word {
			return []word{{}, {Lo: 1}, allOnes(t.Bits)}
		}),
	},
	{
		Name:     "extremes",
		Sentence: "The smallest and the largest value of the type read as a signed integer; read as unsigned they are the values on both sides of the sign bit.",
		Corner:   true,
		values: integerOperand(func(t valueType) []word {
			minimum := word{Lo: 1}.shl(t.Bits - 1)
			return []word{minimum, minimum.sub(word{Lo: 1})}
		}),
	},
	{
		Name:     "beside-extremes",
		Sentence: "The value beside each extreme: two, the largest unsigned value less one, the signed minimum plus one and the signed maximum less one.",
		values: integerOperand(func(t valueType) []word {
			minimum := word{Lo: 1}.shl(t.Bits - 1)
			return []word{{Lo: 2}, allOnes(t.Bits).sub(word{Lo: 1}), minimum.add(word{Lo: 1}), minimum.sub(word{Lo: 2})}
		}),
	},
	{
		Name:     "powers",
		Sentence: "Each power of two with the value below it and the value above it, and the negation of each power of two.",
		values: integerOperand(func(t valueType) []word {
			var values []word
			for k := range t.Bits {
				power := word{Lo: 1}.shl(k)
				values = append(values, power.sub(word{Lo: 1}), power, power.add(word{Lo: 1}).mask(t.Bits), word{}.sub(power).mask(t.Bits))
			}
			return values
		}),
	},
	{
		Name:     "shift-counts",
		Sentence: "For the count of a shift or a rotation: zero, one, the width less one, the width, the width plus one, twice the width less one, twice the width, and the largest count the type holds.",
		Corner:   true,
		values: countOperand(func(t valueType) []word {
			width := uint64(t.Bits)
			return []word{{}, {Lo: 1}, {Lo: width - 1}, {Lo: width}, {Lo: width + 1}, {Lo: 2*width - 1}, word{Lo: 2 * width}.mask(t.Bits), allOnes(t.Bits)}
		}),
	},
	{
		Name:     "each-count",
		Sentence: "For the count of a shift or a rotation: every count below the width.",
		values: countOperand(func(t valueType) []word {
			values := make([]word, t.Bits)
			for k := range values {
				values[k] = word{Lo: uint64(k)}
			}
			return values
		}),
	},
	{
		Name:     "float-specials",
		Sentence: "Both zeros and both infinities; a format without infinities gives its largest finite value of both signs in their place.",
		Corner:   true,
		values: floatOperand(func(t valueType) []word {
			return []word{t.float(false, 0, 0), t.float(true, 0, 0), t.infinity(false), t.infinity(true)}
		}),
	},
	{
		Name:     "nans",
		Sentence: "The quiet NaN without a payload and a signaling NaN with one.",
		Corner:   true,
		values: floatOperand(func(t valueType) []word {
			nans := t.nans()
			return []word{nans[0], nans[len(nans)-1]}
		}),
	},
	{
		Name:     "nan-payloads",
		Sentence: "Quiet and signaling NaNs with payloads, of both signs.",
		values:   floatOperand(func(t valueType) []word { return t.nans() }),
	},
	{
		Name:     "float-ones",
		Sentence: "One and minus one.",
		Corner:   true,
		values: floatOperand(func(t valueType) []word {
			return []word{t.float(false, t.bias(), 0), t.float(true, t.bias(), 0)}
		}),
	},
	{
		Name:     "float-ends",
		Sentence: "The largest normal value and the smallest subnormal value.",
		Corner:   true,
		values: floatOperand(func(t valueType) []word {
			return []word{t.largest(false), t.float(false, 0, 1)}
		}),
	},
	{
		Name:     besideWider,
		Sentence: "For a floating-point argument beside one of a wider type, where widening it and reading its bits as the wider type differ most plainly: a negative value with a fraction, a quiet NaN with a payload of each sign, the largest subnormal value and the negative smallest one.",
		Corner:   true,
		values: func(op valueOperation, at int) []word {
			types := op.operandTypes()
			t, wider := types[at], false
			for _, other := range types {
				wider = wider || (other.floating() && other.Bits > t.Bits)
			}
			if !t.floating() || !wider {
				return nil
			}
			quiet := uint64(1) << (t.Fraction - 1)
			payload := quiet | 0x5555555555555555&(quiet-1)
			return []word{
				t.float(true, t.bias()+1, quiet>>1), // -2.5
				t.float(false, t.exponentMask(), payload),
				t.float(true, t.exponentMask(), payload),
				t.float(false, 0, t.fractionMask()),
				t.float(true, 0, 1),
			}
		},
	},
	{
		Name:     "float-bounds",
		Sentence: "The smallest and the largest subnormal value and the smallest and the largest normal value, of both signs.",
		values: floatOperand(func(t valueType) []word {
			var values []word
			for _, negative := range []bool{false, true} {
				values = append(values, t.float(negative, 0, 1), t.float(negative, 0, t.fractionMask()), t.float(negative, 1, 0), t.largest(negative))
			}
			return values
		}),
	},
	{
		Name:     "float-halves",
		Sentence: "A half, one and a half, two, two and a half and three and a half, of both signs, the values beside one, and the largest value below a half: the ties of the rounding intrinsics and the values that round across them.",
		values: floatOperand(func(t valueType) []word {
			bias, top := t.bias(), uint64(1)<<(t.Fraction-1)
			var values []word
			for _, negative := range []bool{false, true} {
				values = append(values,
					t.float(negative, bias-1, 0),          // 0.5
					t.float(negative, bias, top),          // 1.5
					t.float(negative, bias+1, 0),          // 2
					t.float(negative, bias+1, top>>1),     // 2.5
					t.float(negative, bias+1, top|top>>1), // 3.5
					t.float(negative, bias-1, t.fractionMask()),
					t.float(negative, bias, 1),
					t.float(negative, bias-2, t.fractionMask()))
			}
			return values
		}),
	},
	{
		Name:     "float-integers",
		Sentence: "Where the format stops holding fractions and where it stops holding every integer, and the powers of two at the bounds of the integer types (2^7, 2^8, 2^15, 2^16, 2^31, 2^32, 2^63, 2^64) where the format reaches them: each with the value below it and the value above it, of both signs.",
		values: floatOperand(func(t valueType) []word {
			var values []word
			for _, exponent := range []int{t.Fraction, t.Fraction + 1, 7, 8, 15, 16, 31, 32, 63, 64} {
				field := t.bias() + uint64(exponent)
				if field > t.largestExponent() {
					continue
				}
				for _, negative := range []bool{false, true} {
					values = append(values, t.float(negative, field-1, t.fractionMask()), t.float(negative, field, 0), t.float(negative, field, 1))
				}
			}
			return values
		}),
	},
	{
		Name:     "every-pattern",
		Sentence: "Every pattern of an 8-bit storage format.",
		values: func(op valueOperation, at int) []word {
			t := op.operandTypes()[at]
			if t.Kind != kindStorage || t.Bits != 8 {
				return nil
			}
			values := make([]word, 256)
			for i := range values {
				values[i] = word{Lo: uint64(i)}
			}
			return values
		},
	},
	{
		Name:     "ties",
		Sentence: "For a conversion to a floating-point format: in each binade where the source holds more digits than the format, the tie that rounds down to even, the tie that rounds up to even and the last tie, which rounds into the next binade, each with the source's value just below it and just above it. Below the format's normal values, the ties between its subnormal values the same way.",
		values:   tieValues,
	},
	{
		Name:     "bounds",
		Sentence: "For a conversion from a floating-point type to an integer: at the smallest value of the target, at its largest value and at one past each, the source's values at, just below and just above the bound, and those a half and a whole below and above it.",
		values:   boundValues,
	},
	{
		Name:     "booleans",
		Sentence: "False and true.",
		Corner:   true,
		values: func(op valueOperation, at int) []word {
			if op.operandTypes()[at].Kind != kindBool {
				return nil
			}
			return []word{{}, {Lo: 1}}
		},
	},
}

func allOnes(width int) word { return word{^uint64(0), ^uint64(0)}.mask(width) }

// counts reports the operand that is the count of a shift or of a
// rotation: the second operand of << and >>, and of an instruction function
// that rotates.
func counts(op valueOperation, at int) bool {
	if at != 1 {
		return false
	}
	return op.Template == "{0} << {1}" || op.Template == "{0} >> {1}" || strings.Contains(op.callee(), "ror") || strings.Contains(op.callee(), "rol")
}

// integerOperand makes a class of an integer operand that is not a count.
func integerOperand(values func(valueType) []word) func(valueOperation, int) []word {
	return func(op valueOperation, at int) []word {
		if t := op.operandTypes()[at]; t.integer() && !counts(op, at) {
			return values(t)
		}
		return nil
	}
}

func countOperand(values func(valueType) []word) func(valueOperation, int) []word {
	return func(op valueOperation, at int) []word {
		if t := op.operandTypes()[at]; t.integer() && counts(op, at) {
			return values(t)
		}
		return nil
	}
}

func floatOperand(values func(valueType) []word) func(valueOperation, int) []word {
	return func(op valueOperation, at int) []word {
		if t := op.operandTypes()[at]; t.floating() {
			return values(t)
		}
		return nil
	}
}

// The parts of a floating-point format.

func (t valueType) bias() uint64         { return 1<<(t.Exponent-1) - 1 }
func (t valueType) exponentMask() uint64 { return 1<<t.Exponent - 1 }
func (t valueType) fractionMask() uint64 { return 1<<t.Fraction - 1 }

// largestExponent is the largest exponent field of a finite value.
func (t valueType) largestExponent() uint64 {
	if t.NoInfinity {
		return t.exponentMask()
	}
	return t.exponentMask() - 1
}

// float is the pattern of a sign, an exponent field and a fraction.
func (t valueType) float(negative bool, exponent, fraction uint64) word {
	pattern := exponent<<t.Fraction | fraction
	if negative {
		pattern |= 1 << (t.Bits - 1)
	}
	return word{Lo: pattern}
}

// largest is the largest finite value: in f8e4m3 the pattern below the NaN
// code (docs/spec/20-types.md section 11.3.1).
func (t valueType) largest(negative bool) word {
	if t.NoInfinity {
		return t.float(negative, t.exponentMask(), t.fractionMask()-1)
	}
	return t.float(negative, t.exponentMask()-1, t.fractionMask())
}

func (t valueType) infinity(negative bool) word {
	if t.NoInfinity {
		return t.largest(negative)
	}
	return t.float(negative, t.exponentMask(), 0)
}

// nans are NaN patterns of the format: the quiet NaN without a payload
// first, then quiet with a payload, then signaling ones, of both signs. A
// signaling NaN is last. f8e4m3 has one NaN code of each sign.
func (t valueType) nans() []word {
	if t.NoInfinity {
		return []word{t.float(false, t.exponentMask(), t.fractionMask()), t.float(true, t.exponentMask(), t.fractionMask())}
	}
	quiet := uint64(1) << (t.Fraction - 1)
	quiets, signalings := []uint64{quiet, quiet | 1}, []uint64{1}
	if t.Fraction >= 3 {
		// A payload of alternating bits below the quiet bit, and a
		// signaling payload with its top bit set.
		quiets = append(quiets, quiet|(0x5555555555555555&(quiet-1)))
		signalings = append(signalings, quiet>>1|1)
	}
	var values []word
	for _, negative := range []bool{false, true} {
		for _, fraction := range quiets {
			values = append(values, t.float(negative, t.exponentMask(), fraction))
		}
	}
	for _, negative := range []bool{true, false} {
		for _, fraction := range signalings {
			values = append(values, t.float(negative, t.exponentMask(), fraction))
		}
	}
	return values
}

// nan reports a NaN pattern of the format.
func (t valueType) nan(w word) bool {
	if !t.floating() {
		return false
	}
	exponent := w.Lo >> t.Fraction & t.exponentMask()
	fraction := w.Lo & t.fractionMask()
	if t.NoInfinity {
		return exponent == t.exponentMask() && fraction == t.fractionMask()
	}
	return exponent == t.exponentMask() && fraction != 0
}

// signaling reports a NaN whose quiet bit is clear.
func (t valueType) signaling(w word) bool {
	return t.nan(w) && !t.NoInfinity && w.Lo&(1<<(t.Fraction-1)) == 0
}

// tieValues are the ties of a conversion to a floating-point format, with
// the source's value on each side of each: the inputs whose rounding
// depends on a digit the format does not hold. A conversion that rounds
// twice, through a wider format, goes wrong exactly beside them.
func tieValues(op valueOperation, at int) []word {
	target, how, _, isConversion := op.conversionParts()
	if !isConversion || at != 0 || (how != "round" && how != "saturating") {
		return nil
	}
	format, _ := valueTypeNamed(target)
	source := op.operandTypes()[0]
	switch {
	case !format.floating():
		return nil
	case source.integer():
		return integerTies(source, format)
	case source.floating() && source.Fraction > format.Fraction:
		return floatTies(source, format)
	}
	return nil
}

// integerTies are the integers of the source type that lie halfway between
// two values of the format, and the integers beside them. In the binade
// from 2^k the format's values are 2^(k-p+1) apart, for a precision of p
// bits, so half of that is 2^(k-p) and there are ties from k = p up.
func integerTies(source, format valueType) []word {
	precision := format.Fraction + 1
	top := source.Bits - 1 // the last binade of the magnitude
	if source.Kind == kindSigned {
		top--
	}
	var values []word
	one := word{Lo: 1}
	add := func(v word) {
		largest := allOnes(source.Bits)
		if source.Kind == kindSigned {
			largest = one.shl(source.Bits - 1).sub(one)
		}
		if !largest.less(v) {
			values = append(values, v)
		}
		if source.Kind == kindSigned && !one.shl(source.Bits-1).less(v) {
			values = append(values, word{}.sub(v).mask(source.Bits))
		}
	}
	for k := precision; k <= top; k++ {
		start, half := one.shl(k), one.shl(k-precision)
		end := start.add(start) // 2^(k+1): zero when it is 2^128, and end-half is still right
		for _, tie := range []word{start.add(half), start.add(half).add(half).add(half), end.sub(half)} {
			add(tie.sub(one))
			add(tie)
			add(tie.add(one))
		}
	}
	return values
}

// floatTies are the values of the source format that lie halfway between
// two values of the narrower format, and the source's values beside them:
// in a sample of the format's binades, and between its subnormal values.
func floatTies(source, format valueType) []word {
	lowest := 1 - int(format.bias())
	highest := int(format.largestExponent()) - int(format.bias())
	var binades []int
	for e := lowest; e <= highest; e++ {
		if highest-lowest < 32 || e <= lowest+1 || e >= highest-1 || e%16 == 0 {
			binades = append(binades, e)
		}
	}
	shift := source.Fraction - format.Fraction - 1
	var values []word
	// The values of a format are in the order of their patterns below the
	// sign, so the value beside one is the pattern less one or plus one.
	beside := func(exponent, fraction uint64) {
		magnitude := exponent<<source.Fraction | fraction
		for _, negative := range []bool{false, true} {
			for _, pattern := range []uint64{magnitude - 1, magnitude, magnitude + 1} {
				values = append(values, source.float(negative, pattern>>source.Fraction, pattern&source.fractionMask()))
			}
		}
	}
	last := uint64(1)<<format.Fraction - 1
	for _, e := range binades {
		field := uint64(e + int(source.bias()))
		steps := []uint64{0, 1, last}
		if e == highest {
			// The tie below the format's last code, which in f8e4m3 is
			// the tie between its largest value and its NaN.
			steps = append(steps, last-1)
		}
		for _, j := range steps {
			beside(field, (2*j+1)<<shift)
		}
	}
	// Between subnormal values: (2j+1) halves of the format's least value,
	// which the source holds as a normal value or, for bf16 out of f32, as
	// a subnormal one.
	least := lowest - format.Fraction // the exponent of the least subnormal value
	for _, j := range []uint64{0, 1, 2, last} {
		odd := 2*j + 1
		high := bits.Len64(odd) - 1
		exponent := least - 1 + high
		if field := exponent + int(source.bias()); field >= 1 {
			beside(uint64(field), (odd-1<<high)<<(source.Fraction-high))
			continue
		}
		sourceLeast := 1 - int(source.bias()) - source.Fraction
		if up := least - 1 - sourceLeast; up >= 1 {
			beside(0, odd<<up)
		}
	}
	return values
}

// boundValues are the values of a floating-point source at and beside each
// bound of an integer target: where a conversion that truncates starts to
// trap, one that saturates to clamp, and a checked one to report.
func boundValues(op valueOperation, at int) []word {
	target, how, _, isConversion := op.conversionParts()
	if !isConversion || at != 0 || (how != "trunc" && how != "saturating" && how != "checked") {
		return nil
	}
	integer, _ := valueTypeNamed(target)
	source := op.operandTypes()[0]
	if !integer.integer() || source.Kind != kindFloat {
		return nil
	}
	smallest, largest := new(big.Int), new(big.Int).Lsh(big.NewInt(1), uint(integer.Bits))
	if integer.Kind == kindSigned {
		largest.Rsh(largest, 1)
		smallest.Neg(largest)
	}
	largest.Sub(largest, big.NewInt(1))
	var values []word
	for _, bound := range []*big.Int{new(big.Int).Sub(smallest, big.NewInt(1)), smallest, largest, new(big.Int).Add(largest, big.NewInt(1))} {
		for _, halves := range []int64{-2, -1, 0, 1, 2} {
			x := new(big.Float).SetPrec(256).SetInt(bound)
			x.Add(x, new(big.Float).SetPrec(256).Quo(big.NewFloat(float64(halves)), big.NewFloat(2)))
			values = append(values, around(source, x)...)
		}
	}
	return values
}

// around returns the source format's values at an exact number: the
// nearest value not above it, the nearest not below it, and the value
// beyond each.
func around(source valueType, x *big.Float) []word {
	if source.Bits == 32 {
		nearest, accuracy := x.Float32()
		below, above := nearest, nearest
		switch accuracy {
		case big.Below:
			above = math.Nextafter32(nearest, float32(math.Inf(1)))
		case big.Above:
			below = math.Nextafter32(nearest, float32(math.Inf(-1)))
		}
		var values []word
		for _, v := range []float32{math.Nextafter32(below, float32(math.Inf(-1))), below, above, math.Nextafter32(above, float32(math.Inf(1)))} {
			values = append(values, word{Lo: uint64(math.Float32bits(v))})
		}
		return values
	}
	nearest, accuracy := x.Float64()
	below, above := nearest, nearest
	switch accuracy {
	case big.Below:
		above = math.Nextafter(nearest, math.Inf(1))
	case big.Above:
		below = math.Nextafter(nearest, math.Inf(-1))
	}
	var values []word
	for _, v := range []float64{math.Nextafter(below, math.Inf(-1)), below, above, math.Nextafter(above, math.Inf(1))} {
		values = append(values, word{Lo: math.Float64bits(v)})
	}
	return values
}

// valueRandom is the generator of the random rows: SplitMix64, written
// here so that a seed gives the same rows on every host and with every
// release of Go.
type valueRandom struct{ state uint64 }

func (r *valueRandom) next() uint64 {
	r.state += 0x9e3779b97f4a7c15
	z := r.state
	z = (z ^ z>>30) * 0xbf58476d1ce4e5b9
	z = (z ^ z>>27) * 0x94d049bb133111eb
	return z ^ z>>31
}

// below is a number from 0 to n-1.
func (r *valueRandom) below(n int) int { return int(r.next() % uint64(n)) }

// valueRandomFor seeds a generator for one operation, so that the rows of
// an operation do not depend on which other operations there are.
func valueRandomFor(seed uint64, operation string) *valueRandom {
	hash := fnv.New64a()
	hash.Write([]byte(operation))
	return &valueRandom{state: seed ^ hash.Sum64()}
}

// random draws a pattern for an operand. One draw in three takes every bit
// at random. The others keep to what the first rarely gives: for an
// integer, a value of a few bits and the negation of one; for a
// floating-point operand, an exponent near that of one, so that sums and
// products of two random operands are neither all infinite nor all zero;
// for the count of a shift, a count below twice the width.
func (r *valueRandom) random(op valueOperation, at int) word {
	t := op.operandTypes()[at]
	raw := word{r.next(), r.next()}.mask(t.Bits)
	style := r.below(3)
	switch {
	case t.Kind == kindBool:
		return word{Lo: raw.Lo & 1}
	case counts(op, at):
		return word{Lo: uint64(r.below(2 * t.Bits))}.mask(t.Bits)
	case t.integer() && style == 1:
		return raw.mask(1 + r.below(t.Bits))
	case t.integer() && style == 2:
		return word{}.sub(raw.mask(1 + r.below(t.Bits))).mask(t.Bits)
	case t.floating() && style != 0:
		span := min(40, int(t.bias())-1)
		exponent := uint64(int(t.bias()) - span + r.below(2*span+1))
		return t.float(raw.Lo>>(t.Bits-1) == 1, exponent, raw.Lo&t.fractionMask())
	}
	return raw
}

// valueRow is one input of an operation: a pattern for each operand, and
// the class or the rule the row comes from.
type valueRow struct {
	Operands []word
	From     string
}

// key identifies the input of a row within its operation: the operands'
// patterns, as the recorded files spell them, or "-" for an operation
// that has no operand.
func (row valueRow) key(op valueOperation) string {
	if len(row.Operands) == 0 {
		return noOperands
	}
	parts := make([]string, len(row.Operands))
	for i, t := range op.operandTypes() {
		parts[i] = row.Operands[i].hex(t.Bits)
	}
	return strings.Join(parts, ",")
}

// noOperands is the input of the one row of an operation without operands.
const noOperands = "-"

// parseValueInput reads what key writes.
func parseValueInput(op valueOperation, text string) (valueRow, error) {
	if len(op.Operands) == 0 && text == noOperands {
		return valueRow{From: "ledger"}, nil
	}
	parts := strings.Split(text, ",")
	if len(parts) != len(op.Operands) {
		return valueRow{}, errOperandCount(op, text)
	}
	row := valueRow{From: "ledger"}
	for i, t := range op.operandTypes() {
		w, err := parseWord(parts[i])
		if err != nil {
			return valueRow{}, err
		}
		if w != w.mask(t.Bits) {
			return valueRow{}, errOperandWidth(op, text)
		}
		row.Operands = append(row.Operands, w)
	}
	return row, nil
}

// valueRows are the rows of an operation for a seed, in a fixed order:
// what the classes give, then seeded rows. An operation of one operand
// takes every value of every class. One of two takes every pair of the
// corner values of its operands, then seeded pairs of the values of all
// their classes, then pairs of random patterns; one of three does the same
// with triples, of fewer corner values.
func valueRows(op valueOperation, seed uint64) []valueRow {
	types := op.operandTypes()
	corners := make([][]word, len(types))
	beside := make([][]word, len(types))
	every := make([][]word, len(types))
	from := make([]map[word]string, len(types))
	for at := range types {
		from[at] = map[word]string{}
		for _, class := range valueClasses {
			for _, value := range class.values(op, at) {
				if _, seen := from[at][value]; seen {
					continue
				}
				from[at][value] = class.Name
				every[at] = append(every[at], value)
				switch {
				case class.Name == besideWider:
					beside[at] = append(beside[at], value)
				case class.Corner:
					corners[at] = append(corners[at], value)
				}
			}
		}
	}
	random := valueRandomFor(seed, op.Name())
	var rows []valueRow
	seen := map[string]bool{}
	add := func(rule string, operands ...word) {
		row := valueRow{Operands: operands, From: rule}
		if key := row.key(op); !seen[key] && specified(op, row) {
			seen[key] = true
			rows = append(rows, row)
		}
	}
	draw := func(values []word) word { return values[random.below(len(values))] }
	switch len(types) {
	case 0:
		// A literal is its own input.
		add("literal")
	case 1:
		for _, value := range every[0] {
			add(from[0][value], value)
		}
		for range unaryRandom {
			add("random", random.random(op, 0))
		}
	case 2:
		for _, a := range append(slices.Clone(corners[0]), beside[0]...) {
			for _, b := range append(slices.Clone(corners[1]), beside[1]...) {
				add("corners", a, b)
			}
		}
		pairs, patterns := classPairs, randomPairs
		if types[0].Name != types[1].Name {
			pairs, patterns = mixedClassPairs, mixedRandomPairs
		}
		for range pairs {
			add("classes", draw(every[0]), draw(every[1]))
		}
		for range patterns {
			add("random", random.random(op, 0), random.random(op, 1))
		}
	case 3:
		// The narrower of two floating-point arguments gives up two of
		// its corner values for the values of its own class.
		few := func(at int) []word {
			keep := tripleCorners
			if len(beside[at]) != 0 {
				keep -= 2
			}
			return append(slices.Clone(corners[at][:min(len(corners[at]), keep)]), beside[at]...)
		}
		for _, a := range few(0) {
			for _, b := range few(1) {
				for _, c := range few(2) {
					add("corners", a, b, c)
				}
			}
		}
		for range classTriples {
			add("classes", draw(every[0]), draw(every[1]), draw(every[2]))
		}
		for range randomTriples {
			add("random", random.random(op, 0), random.random(op, 1), random.random(op, 2))
		}
	}
	return rows
}

// specified reports whether the specification settles what the operation
// yields on the row. One case is left open: min_num and max_num of a
// signaling NaN beside a number yield the number or some NaN
// (docs/spec/20-types.md section 11.3.5), so no two lanes need agree.
func specified(op valueOperation, row valueRow) bool {
	if callee := op.callee(); callee != "min_num" && callee != "max_num" {
		return true
	}
	types := op.operandTypes()
	a, b := row.Operands[0], row.Operands[1]
	return !(types[0].signaling(a) && !types[1].nan(b)) && !(types[1].signaling(b) && !types[0].nan(a))
}

// widens reports whether the operand is a floating-point argument beside
// one of a wider floating-point type. The checker widens it
// (docs/spec/20-types.md section 11.3.4), and a widening is an operation:
// where it yields a NaN, the NaN is some NaN, of either sign (section
// 11.3.3).
func (op valueOperation) widens(at int) bool {
	types := op.operandTypes()
	if !types[at].floating() {
		return false
	}
	for _, other := range types {
		if other.floating() && other.Bits > types[at].Bits {
			return true
		}
	}
	return false
}

// open reports a row whose result the specification leaves to the lane
// because the result reads the NaN that the widening of a narrower
// argument yields: total_order orders that NaN ("at one of the two ends,
// which end and where within it unspecified", section 11.3.3), and
// copysign takes its sign from that NaN when it is the second argument.
// Nothing else is open: the rows of min_num and max_num that the
// specification does not settle are not rows (specified).
func (op valueOperation) open(row valueRow) bool {
	types := op.operandTypes()
	switch op.callee() {
	case "total_order":
		for at, t := range types {
			if op.widens(at) && t.nan(row.Operands[at]) {
				return true
			}
		}
	case "copysign":
		return op.widens(1) && types[1].nan(row.Operands[1])
	}
	return false
}

// allows reports whether the words are a result the specification allows
// on an open row: false or true for total_order, and for copysign its
// first argument with either sign. Any other result is a value like that
// of any other row, and disagrees.
func (op valueOperation) allows(row valueRow, words [2]uint64) bool {
	if words[1] != 0 {
		return false
	}
	if op.callee() == "copysign" {
		t, _, _ := op.resultType()
		sign := uint64(1) << (t.Bits - 1)
		return words[0]&^sign == row.Operands[0].Lo&^sign
	}
	return words[0] <= 1
}

// addValueRows appends the rows a recorded file names to those the classes
// give, so that a known disagreement is observed again whatever the seed.
func addValueRows(op valueOperation, rows []valueRow, more []valueRow) []valueRow {
	seen := map[string]bool{}
	for _, row := range rows {
		seen[row.key(op)] = true
	}
	for _, row := range more {
		if key := row.key(op); !seen[key] {
			seen[key] = true
			rows = append(rows, row)
		}
	}
	return rows
}

// valueLiteralClass is a class of floating-point literals. The operands of
// the checker's operations are bit patterns, which is right for comparing
// operations and says nothing about how a lane reads a literal: each
// literal here is an operation of its own without operands, `f32(1.5)`,
// observed through its bits like any other result.
type valueLiteralClass struct {
	Name, Sentence string
	// Literals are spelled as the source spells them; Types are the types
	// each is read at.
	Literals []string
	Types    []string
	// Calls marks a class whose entries are whole expressions, an
	// intrinsic called on literals alone, and whose one type is the type
	// of each result.
	Calls bool
}

// valueLiterals are the literals, by class (docs/spec/20-types.md section
// 11.3.2: a literal is converted to its type by one correct rounding of
// its exact value).
var valueLiterals = []valueLiteralClass{
	{
		Name:     "literal-double-rounding",
		Sentence: "Decimals that are not ties of binary32 and whose rounding to binary64 is one: read through binary64, they round twice and to the other neighbor.",
		Literals: []string{"8.46465253829956", "1.60561865568161", "0.463376447558403"},
		Types:    []string{"f32", "f64"},
	},
	{
		Name:     "literal-beside-ties",
		Sentence: "The tie above one at each precision (1 + 2^-24 and 1 + 2^-53), written out in full, and the decimals one digit below it and one digit above it.",
		Literals: []string{
			"1.000000059604644775390624", "1.000000059604644775390625", "1.000000059604644775390626",
			"1.00000000000000011102230246251565404236316680908203124", "1.00000000000000011102230246251565404236316680908203125", "1.00000000000000011102230246251565404236316680908203126",
		},
		Types: []string{"f32", "f64"},
	},
	{
		Name:     "literal-bounds-f32",
		Sentence: "The shortest decimal of the largest and the smallest normal value and of the largest and the smallest subnormal value of binary32.",
		Literals: []string{"3.4028235e38", "1.1754944e-38", "1.1754942e-38", "1e-45"},
		Types:    []string{"f32", "f64"},
	},
	{
		Name:     "literal-bounds-f64",
		Sentence: "The same four of binary64; read at f32 the three small ones underflow to zero.",
		Literals: []string{"2.2250738585072014e-308", "2.225073858507201e-308", "5e-324"},
		Types:    []string{"f32", "f64"},
	},
	{
		Name:     "literal-largest-f64",
		Sentence: "The shortest decimal of the largest value of binary64, which binary32 does not hold.",
		Literals: []string{"1.7976931348623157e308"},
		Types:    []string{"f64"},
	},
	{
		Name:     "literal-long",
		Sentence: "Decimals with more digits than either width holds: fifty digits of pi, and the exact value of the binary64 nearest to a tenth.",
		Literals: []string{"3.14159265358979323846264338327950288419716939937510", "0.1000000000000000055511151231257827021181583404541015625"},
		Types:    []string{"f32", "f64"},
	},
	{
		Name:     "literal-underflow",
		Sentence: "Decimals below the smallest subnormal value: one that underflows to zero at both widths, and at each width one just below and one just above half the smallest subnormal value.",
		Literals: []string{"1e-400", "7.0064923216240853e-46", "7.0064923216240854e-46", "2.4703282292062327e-324", "2.4703282292062328e-324"},
		Types:    []string{"f32", "f64"},
	},
	{
		Name:     "literal-negative-zero",
		Sentence: "Zero and its negation, which a constructor reads as one literal.",
		Literals: []string{"0.0", "-0.0"},
		Types:    []string{"f32", "f64"},
	},
	{
		Name:     "literal-hexadecimal",
		Sentence: "Hexadecimal literals: values both widths hold, the tie above one of binary32, and that tie with one more bit set beyond what binary64 holds, which rounds up once and down when it is rounded twice.",
		Literals: []string{"0x1.8p1", "0x1p-126", "0x1.fffffep127", "0x1p-149", "0x1.000001p0", "0x1.00000100000000000001p0"},
		Types:    []string{"f32", "f64"},
	},
	{
		Name:     "literal-arguments-bool",
		Sentence: "A classification called on a literal alone, which is a call at f64 (section 11.3.5): of values that are subnormal or infinite at f32 and normal at f64, and of the two zeros in the total order.",
		Literals: []string{"is_normal(0x1p-130)", "is_finite(0x1p1000)", "is_infinite(0x1p1000)", "is_normal(1e-40)", "is_finite(1e300)", "is_nan(0.0)", "total_order(-0.0, 0.0)"},
		Types:    []string{"Bool"},
		Calls:    true,
	},
	{
		Name:     "literal-arguments-f64",
		Sentence: "An intrinsic called on literals alone, whose result is an f64: a square root, an absolute value, a minimum, a rounding and a fused multiply-add of decimals that are not exact.",
		Literals: []string{"sqrt(2.0)", "abs(-0.0)", "min(0.1, 0.2)", "floor(-0.5)", "fma(0.1, 10.0, -1.0)"},
		Types:    []string{"f64"},
		Calls:    true,
	},
}

// valueLiteralOperations are the literals as operations: each literal at
// each of its types.
func valueLiteralOperations() []valueOperation {
	var ops []valueOperation
	for _, class := range valueLiterals {
		for _, literal := range class.Literals {
			if class.Calls {
				ops = append(ops, valueOperation{Family: familyLiterals, Template: literal, Result: class.Types[0]})
				continue
			}
			for _, name := range class.Types {
				ops = append(ops, valueOperation{Family: familyLiterals, Template: name + "(" + literal + ")", Result: name})
			}
		}
	}
	return ops
}
