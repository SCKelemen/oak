package asm

import (
	"fmt"
	"maps"
	"math"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// Floating point at the bit level (docs/spec/125-verification.md section
// 3). The decider models an f32 or f64 as its IEEE 754 bit pattern and
// lowers the total operations to bit operations: negation flips the sign,
// abs clears it, copysign mixes sign and magnitude, the classifiers test
// the exponent and mantissa fields, the comparisons are the sign-magnitude
// order with NaN below nothing, min and max are the backend's helpers
// (docs/spec/20-types.md section 11.3.5: a NaN operand yields a NaN whose
// bits the platform's addition chooses, so here it yields a fresh symbol
// no law can pin down; equal operands pick by sign; the rest by order),
// and total_order compares the backend's total keys signed. Arithmetic,
// sqrt, fma, min_num/max_num, and the conversions are not bit operations:
// they are uninterpreted operation terms (asm/floats_ops.go), so a unit
// is verified up to the IEEE operations themselves. The rounding
// intrinsics (floor, ceil, trunc, round, round_even) still fail closed.

// floatWidthOf reports the width of a floating-point expression, or false.
// A literal has no width of its own (the context decides).
func (lo *oakLowering) floatWidthOf(expr ast.Expression) (int, bool) {
	switch e := expr.(type) {
	case *ast.Identifier:
		w, isFloat := lo.floats[e.Value]
		return w, isFloat
	case *ast.FloatLiteral:
		return 0, true
	case *ast.PrefixExpression:
		if e.Operator == "-" {
			return lo.floatWidthOf(e.Right)
		}
	case *ast.InfixExpression:
		switch e.Operator {
		case "+", "-", "*", "/":
			// The operation is at the wider operand's width: the narrower
			// one widens (docs/spec/20-types.md section 11.3.4).
			left, leftFloat := lo.floatWidthOf(e.Left)
			right, rightFloat := lo.floatWidthOf(e.Right)
			return max(left, right), leftFloat || rightFloat
		}
	case *ast.BlockExpression:
		if typ, ok := lo.checkedScalar(e); ok {
			return typ.width, typ.float
		}
		if result := e.Result(); result != nil {
			return lo.blockTypeScope(e).floatWidthOf(result)
		}
	case *ast.MatchExpression:
		if typ, ok := lo.checkedScalar(e); ok {
			return typ.width, typ.float
		}
		if yes, no, isBool := boolConditional(e); isBool {
			w, floating := lo.floatWidthOf(yes)
			if w != 0 {
				return w, floating
			}
			if other, ok := lo.floatWidthOf(no); ok {
				return other, true
			}
			return w, floating
		}
	case *ast.IndexExpression:
		// An element of a float span is a float of the element width; so
		// is an element of a local float array, and a float field of a
		// record local (`out[3] == -1.0` compared at the element's width,
		// not the literal's default).
		if base, isIdent := e.Left.(*ast.Identifier); isIdent {
			if contract, isSpan := lo.spans[base.Value]; isSpan && !e.Dot && contract.float {
				return contract.elemWidth, true
			}
			if local, isLocal := lo.locals[base.Value]; isLocal && local.agg != nil {
				typ := local.agg.typ
				switch {
				case !e.Dot && typ.kind == oakArray && typ.elem != nil && typ.elem.kind == oakScalar && typ.elem.float:
					return typ.elem.width, true
				case e.Dot && typ.kind == oakRecord:
					if field, isName := e.Index.(*ast.Identifier); isName {
						for _, f := range typ.fields {
							if f.name == field.Value && f.typ.kind == oakScalar && f.typ.float {
								return f.typ.width, true
							}
						}
					}
				}
			}
		}
	case *ast.InvocationExpression:
		if member, isSimd := simdMember(e.Function); isSimd {
			// extract/reduce_add over a float vector yield its lane type.
			return simdFloatScalarWidth(member)
		}
		ident, isIdent := e.Function.(*ast.Identifier)
		if !isIdent {
			return 0, false
		}
		if callee, known := lo.functions[ident.Value]; known {
			// A call to a program function returning f32 or f64 is a float
			// of that width: its body inlines at that width (inlineCall),
			// so `-sum(a, b)` flips a sign bit and `sum(a, b) < 0.0`
			// compares at the callee's width (docs/spec/125-verification.md
			// section 6).
			if callee.ReturnType != nil {
				switch typeText(callee.ReturnType) {
				case "f32":
					return 32, true
				case "f64":
					return 64, true
				}
			}
			return 0, false
		}
		switch ident.Value {
		case "f32":
			return 32, true
		case "f64":
			return 64, true
		}
		if target, _, _, isConv := typechecker.ConversionParts(ident.Value); isConv {
			switch target {
			case "f32":
				return 32, true
			case "f64":
				return 64, true
			}
			return 0, false
		}
		if typechecker.FloatIntrinsicName(ident.Value) {
			switch ident.Value {
			case "is_nan", "is_finite", "is_infinite", "is_normal", "total_order":
				return 0, false
			}
			// A typed argument fixes the call's width; a call over
			// literals alone is f64 whatever its context (typechecker
			// checkFloatIntrinsic), so it is no literal for the context
			// to type.
			return lo.floatArgumentWidth(e, 64), true
		}
	}
	return 0, false
}

// blockTypeScope reads the declared types visible at the trailing
// expression without executing the preceding statements.
func (lo *oakLowering) blockTypeScope(block *ast.BlockExpression) *oakLowering {
	scope := lo
	for _, stmt := range block.Block.Statements {
		decl, isDecl := stmt.(*ast.VariableDeclaration)
		if !isDecl || decl.Name == nil {
			continue
		}
		if scope == lo {
			child := *lo
			child.floats = make(map[string]int, len(lo.floats))
			maps.Copy(child.floats, lo.floats)
			child.locals = make(map[string]*oakLocal, len(lo.locals))
			maps.Copy(child.locals, lo.locals)
			child.spans = maps.Clone(lo.spans)
			scope = &child
		}
		name := decl.Name.Value
		delete(scope.floats, name)
		delete(scope.locals, name)
		delete(scope.spans, name)
		if typ, ok := scope.oakTypeOf(decl.Type); ok {
			if typ.kind == oakScalar {
				scope.locals[name] = &oakLocal{width: typ.width, signed: typ.signed}
				if typ.float {
					scope.floats[name] = typ.width
				}
			} else {
				scope.locals[name] = &oakLocal{agg: &oakValue{typ: typ}}
			}
		}
	}
	return scope
}

func floatMasks(w int) (sign, magnitude, exponent, mantissa uint64) {
	sign = uint64(1) << uint(w-1)
	magnitude = sign - 1
	if w == 32 {
		exponent = 0x7F800000
	} else {
		exponent = 0x7FF0000000000000
	}
	mantissa = magnitude &^ exponent
	return
}

func bit(t *term) *term          { return truncate(t, 1) }
func notBit(t *term) *term       { return binaryTerm("xor", bit(t), constTerm(1, 1)) }
func andBit(a, b *term) *term    { return binaryTerm("and", bit(a), bit(b)) }
func orBit(a, b *term) *term     { return binaryTerm("or", bit(a), bit(b)) }
func isBits(a, b *term) *term    { return bit(cmpTerm("eq", a, b)) }
func isNotBits(a, b *term) *term { return bit(cmpTerm("ne", a, b)) }

// floatIsNaN: exponent all ones and a nonzero mantissa.
func floatIsNaN(x *term, w int) *term {
	_, _, exponent, mantissa := floatMasks(w)
	return andBit(isBits(binaryTerm("and", x, constTerm(exponent, w)), constTerm(exponent, w)),
		isNotBits(binaryTerm("and", x, constTerm(mantissa, w)), constTerm(0, w)))
}

// floatCompare lowers an IEEE comparison of two w-bit patterns to a 1-bit
// term: NaN compares false to everything, the zeros are equal, and the
// rest is the sign-magnitude order.
func floatCompare(op string, a, b *term, w int) (*term, bool) {
	sign, magnitude, _, _ := floatMasks(w)
	nan := orBit(floatIsNaN(a, w), floatIsNaN(b, w))
	sa := bit(binaryTerm("shr", a, constTerm(uint64(w-1), w)))
	sb := bit(binaryTerm("shr", b, constTerm(uint64(w-1), w)))
	_ = sign
	magA := binaryTerm("and", a, constTerm(magnitude, w))
	magB := binaryTerm("and", b, constTerm(magnitude, w))
	bothZero := isBits(binaryTerm("or", magA, magB), constTerm(0, w))
	eq := andBit(notBit(nan), orBit(isBits(a, b), bothZero))
	less := func(x, y, sx, sy, magX, magY *term) *term {
		negOnly := andBit(sx, notBit(sy))
		bothNeg := andBit(andBit(sx, sy), bit(cmpTerm("hi", magX, magY)))
		bothPos := andBit(andBit(notBit(sx), notBit(sy)), bit(cmpTerm("lo", magX, magY)))
		return andBit(notBit(nan), andBit(notBit(bothZero), orBit(negOnly, orBit(bothNeg, bothPos))))
	}
	switch op {
	case "==":
		return eq, true
	case "!=":
		return notBit(eq), true
	case "<":
		return less(a, b, sa, sb, magA, magB), true
	case ">":
		return less(b, a, sb, sa, magB, magA), true
	case "<=":
		return orBit(less(a, b, sa, sb, magA, magB), eq), true
	case ">=":
		return orBit(less(b, a, sb, sa, magB, magA), eq), true
	}
	return nil, false
}

// floatArgumentWidth picks the operand width of a float intrinsic call:
// a typed argument's, else the context's.
func (lo *oakLowering) floatArgumentWidth(call *ast.InvocationExpression, width int) int {
	// The widest typed argument: narrower ones widen exactly first
	// (docs/spec/20-types.md section 11.3.4), so the first argument's
	// width is not the call's when a later one is wider.
	widest := 0
	for _, arg := range call.Arguments {
		widest = max(widest, lo.floatOperandWidth(arg))
	}
	if widest != 0 {
		return widest
	}
	// Literals alone: f64, whatever the context's width.
	return 64
}

// lowerFloatIntrinsic lowers a float intrinsic to bit operations, or fails
// closed for the ones that are not.
func (lo *oakLowering) lowerFloatIntrinsic(name string, call *ast.InvocationExpression, width int) (*term, string, bool) {
	w := lo.floatArgumentWidth(call, width)
	sign, magnitude, exponent, mantissa := floatMasks(w)
	args := make([]*term, len(call.Arguments))
	for i, arg := range call.Arguments {
		own := lo.floatOperandWidth(arg)
		if own == 0 && floatLiteralComposite(arg) {
			return nil, floatLiteralCompositeReason, false
		}
		if own == 0 || own == w {
			own = w
		}
		value, reason, ok := lo.lower(arg, own)
		if !ok {
			return nil, reason, false
		}
		if own != w {
			value = lo.floatOp("fcvt", w, value)
		}
		args[i] = value
	}
	asBool := func(t *term) (*term, string, bool) { return zeroExtend(bit(t), width), "", true }
	asFloat := func(t *term) (*term, string, bool) {
		if w < width {
			return zeroExtend(t, width), "", true
		}
		return truncate(t, width), "", true
	}
	switch name {
	case "abs":
		return asFloat(binaryTerm("and", args[0], constTerm(magnitude, w)))
	case "copysign":
		return asFloat(binaryTerm("or", binaryTerm("and", args[0], constTerm(magnitude, w)), binaryTerm("and", args[1], constTerm(sign, w))))
	case "is_nan":
		return asBool(floatIsNaN(args[0], w))
	case "is_finite":
		return asBool(isNotBits(binaryTerm("and", args[0], constTerm(exponent, w)), constTerm(exponent, w)))
	case "is_infinite":
		return asBool(andBit(isBits(binaryTerm("and", args[0], constTerm(exponent, w)), constTerm(exponent, w)),
			isBits(binaryTerm("and", args[0], constTerm(mantissa, w)), constTerm(0, w))))
	case "is_normal":
		field := binaryTerm("and", args[0], constTerm(exponent, w))
		return asBool(andBit(isNotBits(field, constTerm(0, w)), isNotBits(field, constTerm(exponent, w))))
	case "total_order":
		key := func(x *term) *term {
			negative := bit(binaryTerm("shr", x, constTerm(uint64(w-1), w)))
			return iteTerm(negative, binaryTerm("xor", x, constTerm(magnitude, w)), x)
		}
		return asBool(cmpTerm("le", key(args[0]), key(args[1])))
	case "min", "max":
		return asFloat(lo.floatMinMax(name, args[0], args[1], w))
	case "sqrt":
		return asFloat(lo.floatOp("fsqrt", w, args[0]))
	case "fma":
		return asFloat(lo.floatOp("fma", w, args[0], args[1], args[2]))
	case "min_num":
		return asFloat(lo.floatMinMaxNum("min", args[0], args[1], w))
	case "max_num":
		return asFloat(lo.floatMinMaxNum("max", args[0], args[1], w))
	}
	return nil, fmt.Sprintf("the float intrinsic %s (not a bit operation)", name), false
}

// floatMinMax is IEEE 754-2019 minimum/maximum over w-bit patterns
// (docs/spec/20-types.md §11.3.5, the semantics of fmin/fmax on AArch64):
// equal operands pick by sign (-0.0 below +0.0), the rest by order, and a
// NaN operand yields some NaN, the implementation's choice — the
// uninterpreted `fnan` of the two operands, one function on both sides,
// since no law may rely on its sign, quiet bit, or payload.
func floatMinMax(name string, a, b *term, w int) *term {
	nan := orBit(floatIsNaN(a, w), floatIsNaN(b, w))
	return iteTerm(nan, floatSomeNaN(a, b, w), floatOrdered(name, a, b, w))
}

// floatOrdered is the minimum or maximum of two numbers by the IEEE order
// with -0.0 below +0.0: the part of min, max, min_num, and max_num that is
// a bit operation.
func floatOrdered(name string, a, b *term, w int) *term {
	eq, _ := floatCompare("==", a, b, w)
	lt, _ := floatCompare("<", a, b, w)
	sa := bit(binaryTerm("shr", a, constTerm(uint64(w-1), w)))
	if name == "min" {
		return iteTerm(eq, iteTerm(sa, a, b), iteTerm(lt, a, b))
	}
	return iteTerm(eq, iteTerm(sa, b, a), iteTerm(lt, b, a))
}

// floatSomeNaN is the NaN a min or max yields on a NaN operand: the
// operation term `fnan` (the implementation's choice of NaN) with the
// exponent bits forced and the fraction made nonzero, so the decider knows
// the value is a NaN and nothing else about it — floatCanonicalNaN
// identifies it with every other NaN. Its sign, quiet bit, and payload stay
// the operation's: docs/spec/20-types.md section 11.3.3 leaves all three to
// the implementation (the compiled min of a signaling NaN and -0.0 is that
// signaling NaN), so no law about them may be decided. The quiet bit is set
// only where the operation's fraction is zero, which keeps every NaN
// pattern reachable. The witness value is unchanged: `fnan` evaluates to a
// NaN already.
func floatSomeNaN(a, b *term, w int) *term {
	_, _, exponent, mantissa := floatMasks(w)
	nan := binaryTerm("or", floatTerm("fnan", w, a, b), constTerm(exponent, w))
	empty := isBits(binaryTerm("and", nan, constTerm(mantissa, w)), constTerm(0, w))
	return iteTerm(empty, binaryTerm("or", nan, constTerm((mantissa+1)>>1, w)), nan)
}

// floatMinMaxNum is IEEE 754-2008 minNum/maxNum over w-bit patterns
// (Oak's `min_num`/`max_num`; Arm's fminnm/fmaxnm, RISC-V's fmin/fmax,
// RVV's vfmin/vfmax): on numbers it is the same order as minimum/maximum
// (-0.0 below +0.0), so that part is the bit-level chain floatMinMax
// uses; a NaN operand yields the `fminnm`/`fmaxnm` operation term (the
// other operand for a quiet NaN, a quieted signaling NaN on Arm, the
// canonical NaN for two NaNs on RISC-V — the platform's rule, left to the
// operation). Both sides build the same shape, so a unit's min/max on
// numbers is decided exactly and its NaN handling up to the operation.
func floatMinMaxNum(name string, a, b *term, w int) *term {
	nan := orBit(floatIsNaN(a, w), floatIsNaN(b, w))
	eq, _ := floatCompare("==", a, b, w)
	lt, _ := floatCompare("<", a, b, w)
	sa := bit(binaryTerm("shr", a, constTerm(uint64(w-1), w)))
	var ordered *term
	op := "fminnm"
	if name == "min" {
		ordered = iteTerm(eq, iteTerm(sa, a, b), iteTerm(lt, a, b))
	} else {
		ordered = iteTerm(eq, iteTerm(sa, b, a), iteTerm(lt, b, a))
		op = "fmaxnm"
	}
	return iteTerm(nan, floatTerm(op, w, a, b), ordered)
}

// floatCanonicalNaN maps every NaN pattern of a w-bit float to the
// canonical quiet NaN: the verdict on a float result is taken up to the
// NaN payload, which docs/spec/20-types.md §11.3.5 leaves to the platform
// (no law may rely on it), so two units that yield NaNs of different
// payloads on the same input agree.
func floatCanonicalNaN(t *term, w int) *term {
	_, _, exponent, mantissa := floatMasks(w)
	canonical := constTerm(exponent|(mantissa+1)>>1, w)
	return iteTerm(floatIsNaN(t, w), canonical, t)
}

// floatConversion lowers `f32(x)`, `f64(x)`, and the integer constructors
// over a float operand to conversion terms: between float widths `fcvt`,
// from an integer `scvtf`/`ucvtf` at the integer's width, to an integer
// `fcvtzs`/`fcvtzu` (toward zero, saturating, NaN to zero — the backends'
// rule) at the integer's width.
func (lo *oakLowering) floatConversion(target string, operand ast.Expression, width int) (*term, string, bool) {
	return lo.floatConversionTrapping(target, "", operand, width, false)
}

// truncRangeTrap is the 1-bit trap condition of a w-bit float x truncated
// to a bits-wide integer: NaN, or outside the open interval
// (-2^(bits-1) - 1, 2^(bits-1)) for a signed target and (-1, 2^bits) for an
// unsigned one. Where the format cannot hold the lower bound exactly (-2^31
// - 1 in f32, -2^63 - 1 in either), the inclusive bound -2^(bits-1) is the
// same set of floats. Every constant is exact in the format.
func truncRangeTrap(x *term, w, bits int, signed bool) *term {
	significand := 53
	if w == 32 {
		significand = 24
	}
	high := math.Ldexp(1, bits)
	low, lowOp := -1.0, ">"
	if signed {
		high = math.Ldexp(1, bits-1)
		low = -math.Ldexp(1, bits-1) - 1
		if bits > significand {
			low, lowOp = -math.Ldexp(1, bits-1), ">="
		}
	}
	lowConst, _ := floatLiteralBits(low, w)
	highConst, _ := floatLiteralBits(high, w)
	above, _ := floatCompare(lowOp, x, lowConst, w)
	below, _ := floatCompare("<", x, highConst, w)
	return notBit(andBit(above, below))
}

// floatConversionTrapping lowers a conversion to or from a float. source
// is the operand type a named conversion states (`{target}_{op}_{source}`),
// empty for a constructor: the checker types the operand by it, so an
// operand of literals is that type's constant, converted — `f32_round_f64(
// 0.1)` rounds the f64 nearest 0.1, which is not always the f32 nearest
// 0.1 — and an integer operand is lowered at that type's width. With trunc
// (`{target}_trunc_{source}` from a float) the conversion toward zero
// carries its trap: the C helper traps on NaN and on a value outside the
// target's open interval (codegen/floats.go floatIntegerBounds), as the
// native lowering does. The value on the other paths is fcvtz*'s.
func (lo *oakLowering) floatConversionTrapping(target, source string, operand ast.Expression, width int, trunc bool) (*term, string, bool) {
	targetBits, targetSigned, ok := contractBits(&ast.Identifier{Value: target})
	if !ok {
		return nil, fmt.Sprintf("conversion to %s", target), false
	}
	targetFloat := target == "f32" || target == "f64"
	srcFloatWidth, srcFloat := lo.floatWidthOf(operand)
	if source == "f32" || source == "f64" {
		srcFloatWidth, srcFloat = 32, true
		if source == "f64" {
			srcFloatWidth = 64
		}
	} else if source == "" && lo.contextTyped(operand) {
		return nil, contextTypedReason, false
	}
	if srcFloat && srcFloatWidth == 0 {
		// A literal: it is the target's constant.
		if !targetFloat {
			return nil, "a float literal converted to an integer", false
		}
		value, reason, ok := lo.lower(operand, targetBits)
		if !ok {
			return nil, reason, false
		}
		return adaptWidth(value, width), "", true
	}
	var converted *term
	switch {
	case targetFloat && srcFloat:
		value, reason, ok := lo.lower(operand, srcFloatWidth)
		if !ok {
			return nil, reason, false
		}
		converted = value
		if srcFloatWidth != targetBits {
			converted = lo.floatOp("fcvt", targetBits, value)
		}
	case targetFloat:
		srcWidth, srcSigned, known := lo.operandContract(operand)
		if source != "" {
			srcWidth, srcSigned, known = contractBits(&ast.Identifier{Value: source})
		}
		if !known {
			return nil, fmt.Sprintf("conversion to %s from an operand of unknown width", target), false
		}
		value, reason, ok := lo.lower(operand, srcWidth)
		if !ok {
			return nil, reason, false
		}
		op := "ucvtf"
		if srcSigned {
			op = "scvtf"
		}
		converted = floatTerm(op, targetBits, value)
	case srcFloat:
		if targetBits < 32 && lo.nans == nil {
			// The asm verifier's machine side does not model the narrow
			// saturation (docs/spec/94-assembler.md); the theorem decider
			// takes it (floatToInteger).
			return nil, fmt.Sprintf("conversion of a float to %s (the narrow saturation is not modeled)", target), false
		}
		value, reason, ok := lo.lower(operand, srcFloatWidth)
		if !ok {
			return nil, reason, false
		}
		if trunc {
			// Oak traps out of range; the obligation, the witness's trap,
			// or the trap domain, as a zero divisor is recorded.
			trap := truncRangeTrap(value, srcFloatWidth, targetBits, targetSigned)
			if lo.trapsTracked || lo.trapDomainTracked {
				lo.addTrap(trap)
			}
			if lo.concrete != nil {
				lo.addTrap(trap)
				if lo.witnessTrapped {
					return nil, "a float out of the target's range on this input", false
				}
			}
		}
		converted = floatToInteger(value, targetBits, targetSigned, !trunc)
	default:
		return nil, fmt.Sprintf("conversion to %s", target), false
	}
	if targetBits < width {
		return extendTerm(converted, targetBits, width, targetSigned), "", true
	}
	return truncate(converted, width), "", true
}

// floatToInteger converts a float x toward zero to a bits-wide integer:
// fcvtzs or fcvtzu at the target's width, which saturates there and sends
// NaN to zero. fcvtz* saturates at its own width, so an 8- or 16-bit
// target converts at 32 bits, where every value of its range is exact, and
// then is clamped to its range when clamp is set (the saturating row and
// the constructor: evaluator/floats.go saturateFloatToInteger) or keeps
// the low bits (the trunc and checked rows, whose values outside the range
// trap or are Err). The twin of lower.oak step_float_conv and
// clamp_narrow.
func floatToInteger(x *term, bits int, signed, clamp bool) *term {
	op := "fcvtzu"
	if signed {
		op = "fcvtzs"
	}
	if bits >= 32 {
		return floatTerm(op, bits, x)
	}
	wide := floatTerm(op, 32, x)
	if clamp {
		if signed {
			most := constTerm(mask(bits-1), 32)
			least := constTerm(mask(32)^mask(bits-1), 32)
			wide = iteTerm(cmpTerm("gt", wide, most), most, iteTerm(cmpTerm("lt", wide, least), least, wide))
		} else {
			most := constTerm(mask(bits), 32)
			wide = iteTerm(cmpTerm("hi", wide, most), most, wide)
		}
	}
	return truncate(wide, bits)
}

// floatLiteralBits is a literal at the context's width.
func floatLiteralBits(value float64, width int) (*term, bool) {
	switch width {
	case 32:
		return constTerm(uint64(math.Float32bits(float32(value))), 32), true
	case 64:
		return constTerm(math.Float64bits(value), 64), true
	}
	return nil, false
}

// lowerFloatOperands lowers the two operands of a floating-point operator
// at the operation's width: the wider of the operands' own widths, with the
// narrower operand widened exactly by `fcvt`, as the language says
// (docs/spec/20-types.md section 11.3.4, "Widening between floating-point
// types is implicit and exact"). An operand's width is the checker's
// recorded type when there is one and the declaration-derived width
// otherwise; it is never the other operand's. Reading an f32 at 64 bits is
// not its f64: `a - b` over (f64, f32) computed on the f32's raw bits was
// proven against machine code that made the same mistake. A literal has no
// width of its own and is the operation's constant; fallback is the width
// when both operands are literals.
func (lo *oakLowering) lowerFloatOperands(leftExpr, rightExpr ast.Expression, fallback int) (left, right *term, width int, reason string, ok bool) {
	leftWidth, rightWidth := lo.floatOperandWidth(leftExpr), lo.floatOperandWidth(rightExpr)
	width = max(leftWidth, rightWidth)
	if width == 0 {
		width = fallback
	}
	if width != 32 && width != 64 {
		return nil, nil, 0, fmt.Sprintf("a floating-point operation at %d bits", width), false
	}
	operand := func(expr ast.Expression, own int) (*term, string, bool) {
		if own == 0 && floatLiteralComposite(expr) {
			return nil, floatLiteralCompositeReason, false
		}
		if own == 0 || own == width {
			return lo.lower(expr, width)
		}
		value, reason, ok := lo.lower(expr, own)
		if !ok {
			return nil, reason, false
		}
		return lo.floatOp("fcvt", width, value), "", true
	}
	if left, reason, ok = operand(leftExpr, leftWidth); !ok {
		return nil, nil, 0, reason, false
	}
	if right, reason, ok = operand(rightExpr, rightWidth); !ok {
		return nil, nil, 0, reason, false
	}
	return left, right, width, "", true
}

// floatLiteralCompositeReason is why an operation over a conditional of
// float literals is not lowered without the checker's types.
const floatLiteralCompositeReason = "a conditional or block of float literals as an operand (the checker types it by its context, f64 by default; the checker's types are not attached)"

// floatLiteralComposite reports a conditional, match, or block as a float
// operand whose own width is not known: its arms are literals. It is not a
// literal for its peer to type: the checker types it by the expected type
// and as f64 where there is none, so `(c ? 0.1 | 2.5) - b` over an f32 b
// is an f64 difference.
func floatLiteralComposite(expr ast.Expression) bool {
	switch expr.(type) {
	case *ast.MatchExpression, *ast.BlockExpression:
		return true
	}
	return false
}

// floatOperandWidth is one operand's own float width, 0 for a literal or a
// non-float.
func (lo *oakLowering) floatOperandWidth(expr ast.Expression) int {
	if _, literal := expr.(*ast.FloatLiteral); !literal && lo.checkedTypes != nil {
		if typ, ok := lo.checkedScalar(expr); ok && typ.float {
			return typ.width
		}
	}
	width, _ := lo.floatWidthOf(expr)
	return width
}
