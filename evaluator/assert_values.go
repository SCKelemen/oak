package evaluator

import "github.com/SCKelemen/oak/object"

// evalAssertValues implements assert_eq (wantEqual) and assert_ne over the
// interpreter's scalar objects: integers, Booleans, and floats compare by
// value (a NaN is never equal, as in the compiled helper), and a failure
// names both values in the same words the C runtime prints
// (docs/spec/85-discipline.md section 5).
//
// operandType is the type the checker recorded for the operands at the
// call (typechecker.assertOperandName), or "" where there is none: an
// integer is named in decimal in its own signedness, which the type says
// and the interpreter's 64 bits do not. Without a type an integer is named
// as Inspect reads it.
func evalAssertValues(name string, wantEqual bool, args []object.Object, operandType string) object.Object {
	if len(args) != 2 {
		return newError("%s expects exactly two arguments: got and want, got %d", name, len(args))
	}
	got, want := args[0], args[1]
	// An operation's NaN is unequal to everything and prints as "NaN",
	// whichever NaN it is (nan_observation.go, useAssert).
	if some, isSome := got.(object.SomeNaN); isSome {
		got = some.Carried()
	}
	if some, isSome := want.(object.SomeNaN); isSome {
		want = some.Carried()
	}
	var equal bool
	switch g := got.(type) {
	case *object.Integer, *object.U128:
		switch want.(type) {
		case *object.Integer, *object.U128:
			equal = valuesEqual(got, want)
		default:
			return newError("%s operands must have one type, got %s and %s", name, got.Type(), want.Type())
		}
	case *object.Boolean:
		w, ok := want.(*object.Boolean)
		if !ok {
			return newError("%s operands must have one type, got %s and %s", name, got.Type(), want.Type())
		}
		equal = g.Value == w.Value
	case *object.Float:
		w, ok := want.(*object.Float)
		if !ok {
			return newError("%s operands must have one type, got %s and %s", name, got.Type(), want.Type())
		}
		equal = g.Value == w.Value
	default:
		return newError("%s compares fixed-width integers, f32/f64, or Bool, got %s", name, got.Type())
	}
	if wantEqual && !equal {
		return newError("assertion failed: got %s, want %s", assertOperandText(got, operandType), assertOperandText(want, operandType))
	}
	if !wantEqual && equal {
		return newError("assertion failed: got %s, want anything but %s", assertOperandText(got, operandType), assertOperandText(want, operandType))
	}
	return NULL
}

// assertOperandText names one operand of a failed assertion. An Integer of
// an unsigned type is spelled unsigned (object.UnsignedDecimal): a u64 of
// 2^63 or more was named as a negative number, where the built program
// names the value.
func assertOperandText(value object.Object, operandType string) string {
	if integer, isInteger := value.(*object.Integer); isInteger {
		if bits := object.UnsignedWidth(operandType); bits != 0 {
			return object.UnsignedDecimal(integer.Value, bits)
		}
	}
	return value.Inspect()
}
