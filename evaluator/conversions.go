package evaluator

// Interpreter semantics for the explicit integer conversion family
// (docs/spec/20-types.md): total two's-complement trunc, saturating, and
// same-width cross-sign bits — matching the C helpers exactly.

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

// evalConversionCall evaluates {target}_{op}_{source}(x) when the name is a
// conversion function. Reports whether it was one.
func evalConversionCall(name string, args []ast.Expression, env *object.Environment) (object.Object, bool) {
	target, op, source, ok := typechecker.ConversionParts(name)
	if !ok {
		return nil, false
	}
	if typechecker.IsFloatName(target) || typechecker.IsFloatName(source) ||
		typechecker.IsStorageFloatName(target) || typechecker.IsStorageFloatName(source) {
		// Floating-point rows (docs/spec/20-types.md section 11.3.4).
		if len(args) != 1 {
			return newError("%s takes exactly one argument", name), true
		}
		operandObject := Eval(args[0], env)
		if isAbrupt(operandObject) {
			return operandObject, true
		}
		return evalFloatConversion(name, target, op, source, operandObject, env), true
	}
	if op == "checked" {
		return evalCheckedConversion(name, target, source, args, env), true
	}
	if len(args) != 1 {
		return newError("%s takes exactly one argument", name), true
	}
	operandObject := Eval(args[0], env)
	if isAbrupt(operandObject) {
		return operandObject, true
	}
	if wide, isWide := operandObject.(*object.U128); isWide || source == "u128" {
		if !isWide {
			wide, isWide = asU128(operandObject)
		}
		if !isWide || source != "u128" {
			return newError("%s requires a %s operand, got %s", name, source, operandObject.Type()), true
		}
		return evalU128Narrowing(name, target, op, wide), true
	}
	operand, isInt := operandObject.(*object.Integer)
	if !isInt {
		return newError("%s requires an integer operand, got %s", name, operandObject.Type()), true
	}

	targetBits := uint(typechecker.PrimitiveBits(target))
	sourceSigned := source[0] == 'i'
	targetSigned := target[0] == 'i'
	value := operand.Value

	switch op {
	case "bits":
		// Same-width reinterpretation of the two's-complement pattern.
		mask := widthMask(targetBits)
		pattern := uint64(value) & mask
		if targetSigned {
			return &object.Integer{Value: signExtend(pattern, targetBits)}, true
		}
		return &object.Integer{Value: int64(pattern)}, true

	case "trunc":
		pattern := uint64(value) & widthMask(targetBits)
		if targetSigned {
			return &object.Integer{Value: signExtend(pattern, targetBits)}, true
		}
		return &object.Integer{Value: int64(pattern)}, true

	case "saturating":
		if targetSigned {
			max := int64(1)<<(targetBits-1) - 1
			min := -(int64(1) << (targetBits - 1))
			if value > max {
				value = max
			}
			if value < min {
				value = min
			}
			return &object.Integer{Value: value}, true
		}
		var maxUnsigned uint64 = widthMask(targetBits)
		unsignedValue := uint64(value)
		if sourceSigned && value < 0 {
			unsignedValue = 0 // saturating from a negative signed source clamps at zero
		}
		if unsignedValue > maxUnsigned {
			unsignedValue = maxUnsigned
		}
		return &object.Integer{Value: int64(unsignedValue)}, true
	}
	return newError("unknown conversion %s", name), true
}

// checkedFormVariants are the variants a checked form builds (docs/spec/
// 20-types.md section 11): Ok and Err of the Result the program resolves,
// and the Overflow variant of its Overflow (stdlib/std.oak), found by name
// as the Wasm and native lanes and the Oak prover find them
// (prove/solver/syntax.oak sr_checked_result). By position, a program's
// own Result declared Err first was read backwards: in range was Err.
func checkedFormVariants(name string, env *object.Environment) (ok, err, overflow string, missing *object.Error) {
	resultADT, hasResult := env.GetADTType("Result")
	overflowADT, hasOverflow := env.GetADTType("Overflow")
	has := func(adt *object.ADTType, variant string) bool {
		for _, v := range adt.Variants {
			if v.Name == variant {
				return true
			}
		}
		return false
	}
	if !hasResult || !hasOverflow || !has(resultADT, "Ok") || !has(resultADT, "Err") || !has(overflowADT, "Overflow") {
		return "", "", "", newError("%s requires declared Result[T, E] with variants Ok and Err, and Overflow with a variant Overflow (docs/spec/20-types.md)", name)
	}
	return "Ok", "Err", "Overflow", nil
}

// evalCheckedConversion returns Result[target, Overflow]: Ok on in-range
// values, Err(Overflow) otherwise — the same contract as the C helper.
// Requires the program to declare Result (Ok/Err) and Overflow.
func evalCheckedConversion(name, target, source string, args []ast.Expression, env *object.Environment) object.Object {
	if len(args) != 1 {
		return newError("%s takes exactly one argument", name)
	}
	okVariant, errVariant, overflowVariant, missing := checkedFormVariants(name, env)
	if missing != nil {
		return missing
	}
	operandObject := Eval(args[0], env)
	if isAbrupt(operandObject) {
		return operandObject
	}
	targetBits := uint(typechecker.PrimitiveBits(target))
	if source == "u128" {
		wide, ok := asU128(operandObject)
		if !ok {
			return newError("%s requires an integer operand, got %s", name, operandObject.Type())
		}
		// u64_checked_u128 and narrower: Ok carries the low bits.
		if u128InRange(wide, targetBits) {
			return &object.ADTValue{TypeName: "Result", Variant: okVariant, Value: &object.Integer{Value: int64(wide.Lo)}}
		}
		overflow := &object.ADTValue{TypeName: "Overflow", Variant: overflowVariant}
		return &object.ADTValue{TypeName: "Result", Variant: errVariant, Value: overflow}
	}
	operand, isInt := operandObject.(*object.Integer)
	if !isInt {
		return newError("%s requires an integer operand, got %s", name, operandObject.Type())
	}

	inRange := false
	if target[0] == 'i' {
		max := int64(1)<<(targetBits-1) - 1
		min := -(int64(1) << (targetBits - 1))
		inRange = operand.Value >= min && operand.Value <= max
	} else {
		inRange = operand.Value >= 0 && uint64(operand.Value) <= widthMask(targetBits)
	}

	if inRange {
		return &object.ADTValue{TypeName: "Result", Variant: okVariant, Value: operand}
	}
	overflow := &object.ADTValue{TypeName: "Overflow", Variant: overflowVariant}
	return &object.ADTValue{TypeName: "Result", Variant: errVariant, Value: overflow}
}

func widthMask(bits uint) uint64 {
	if bits >= 64 {
		return ^uint64(0)
	}
	return (uint64(1) << bits) - 1
}

func signExtend(pattern uint64, bits uint) int64 {
	if bits >= 64 {
		return int64(pattern)
	}
	signBit := uint64(1) << (bits - 1)
	if pattern&signBit != 0 {
		return int64(pattern | ^widthMask(bits))
	}
	return int64(pattern)
}
