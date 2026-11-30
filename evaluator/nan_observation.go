package evaluator

import (
	"runtime"
	"strings"

	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/typechecker"
)

// Which NaN an operation yields is the implementation's (docs/spec/
// 20-types.md section 11.3.3). An evaluation that tracks them
// (object.NaNs, ApplyTrackingNaNs) holds each as an object.SomeNaN and
// counts every use that could tell which NaN it is; the prover's
// exhaustive rung rests a case on the interpreter only when the count
// stayed at zero (prove/prove.go, docs/spec/125-verification.md section 3).
//
// The count is fail-closed. A SomeNaN is not a *object.Float, so code that
// was not written for one cannot read it as a float: it takes the path it
// has for a value of the wrong type, and the three things any code can do
// with an object it does not know count or stop (object.SomeNaN). What
// keeps a case uncounted is this file's allowlist alone: the uses below
// whose outcome is the same whichever NaN the value is. A use that is not
// listed is an observation, and so is one nobody thought of.
//
// Without a list, by the representation:
//
//   - copies that keep the value an object: binding, assignment, passing
//     and returning, a record field, an array element, an ADT payload, and
//     the reads of those. The interpreter moves the object itself.
//
// By the table (nanUses), each entry checked by execution over a spread of
// NaN patterns (TestNaNAllowlistIsNaNIndependent):
//
//   - carried: the result is a NaN for every NaN operand, so it is a
//     SomeNaN again. Arithmetic, fma, sqrt, the integer roundings, min and
//     max (IEEE 754-2019 minimum/maximum, section 11.3.5: a NaN operand
//     yields NaN), the conversions between f32 and f64, and the sign-bit
//     copies -x and abs, whose result is the operand's NaN with one bit
//     set: some NaN still, and held as one.
//   - constant: the result is one value for every NaN operand. The IEEE
//     comparisons (section 11.3.3: false, and != true), is_nan, is_finite,
//     is_infinite, is_normal, the saturating and checked conversions to an
//     integer (section 11.3.4: 0, and Err(Overflow)), the trapping
//     conversion (traps on every NaN), == and != on records and sum types
//     (field by field by the field's own equality, docs/spec/40-records.md
//     section 16 and 30-adts-patterns.md section 14), assert_eq and
//     assert_ne (the same equality; a failure prints "NaN"), zeroing, and
//     the text of the value ("NaN" for every NaN).
//
// Observed, listed so that the classification is explicit: the bits
// conversions, copysign (its second operand's sign is read), total_order,
// min_num and max_num (a NaN beside a number loses only when it is quiet),
// every conversion into or out of a storage format (f8e4m3 and f8e5m2
// define the NaN they yield from the operand's), and every SIMD lane.
type nanUse int

const (
	// nanObserved is the zero value: a use that is not in the table.
	nanObserved nanUse = iota
	// nanCarried: a NaN operand makes the result a NaN, whichever it is.
	nanCarried
	// nanConstant: a NaN operand makes the result one fixed value.
	nanConstant
)

// nanUses classifies every use of a float value the interpreter has. The
// keys are the operator spellings, the intrinsic names of
// typechecker.FloatIntrinsicNames, and for the rest the names in
// floatUses; TestNaNUsesAreClassified holds the table to those lists, so
// a float operation added without a row fails there, and until it has one
// it is observed.
var nanUses = map[string]nanUse{
	// Operators.
	"+": nanCarried, "-": nanCarried, "*": nanCarried, "/": nanCarried,
	"<": nanConstant, "<=": nanConstant, ">": nanConstant, ">=": nanConstant,
	"==": nanConstant, "!=": nanConstant,
	useNegate: nanCarried,

	// Intrinsics (docs/spec/20-types.md section 11.3.5).
	"fma": nanCarried, "sqrt": nanCarried, "abs": nanCarried,
	"floor": nanCarried, "ceil": nanCarried, "trunc": nanCarried,
	"round": nanCarried, "round_even": nanCarried,
	"min": nanCarried, "max": nanCarried,
	"is_nan": nanConstant, "is_finite": nanConstant,
	"is_infinite": nanConstant, "is_normal": nanConstant,
	"copysign": nanObserved, "total_order": nanObserved,
	"min_num": nanObserved, "max_num": nanObserved,

	// Conversions (section 11.3.4) and constructors.
	useConstructorCopy:    nanCarried,
	useConstructorWiden:   nanCarried,
	useRoundFloat:         nanCarried,
	useSaturatingInteger:  nanConstant,
	useCheckedInteger:     nanConstant,
	useTruncInteger:       nanConstant,
	useBits:               nanObserved,
	useStorageConversion:  nanObserved,
	useConstructorStorage: nanObserved,

	// Aggregates and the rest.
	useNoFloat:        nanConstant,
	useAggregateEqual: nanConstant,
	useZero:           nanConstant,
	useAssert:         nanConstant,
	useSimdLane:       nanObserved,
	useInspect:        nanConstant,
}

// The uses of a float value that are not an operator or an intrinsic.
const (
	useNegate             = "-x"
	useConstructorCopy    = "constructor at the value's own width"
	useConstructorWiden   = "f64(x: f32)"
	useConstructorStorage = "constructor over a storage format"
	useRoundFloat         = "f32_round_f64"
	useSaturatingInteger  = "{integer}_saturating_{float}"
	useCheckedInteger     = "{integer}_checked_{float}"
	useTruncInteger       = "{integer}_trunc_{float}"
	useBits               = "{integer}_bits_{float}"
	useStorageConversion  = "{storage format}_{round,saturating}_f32"
	useAggregateEqual     = "== and != on a record, a sum type, or an array"
	useZero               = "volatile_zero"
	useAssert             = "assert_eq and assert_ne"
	useSimdLane           = "simd lane"
	useInspect            = "Inspect"
)

// floatUses lists the keys of nanUses that are not operators or
// intrinsics: every place outside those where the interpreter reads a
// float value.
var floatUses = []string{
	useNegate, useConstructorCopy, useConstructorWiden, useConstructorStorage,
	useRoundFloat, useSaturatingInteger, useCheckedInteger, useTruncInteger,
	useBits, useStorageConversion, useAggregateEqual, useZero, useAssert,
	useSimdLane, useInspect, useNoFloat,
}

// floatOperators are the operators evalFloatInfixExpression evaluates.
var floatOperators = []string{"+", "-", "*", "/", "<", "<=", ">", ">=", "==", "!="}

// nanMints are the uses whose result can be a NaN the use itself made:
// the operations of docs/spec/20-types.md section 11.3.3, whose NaN result
// is some NaN. The other carried uses are copies (nanCopies): they hand on
// the NaN they were given, with at most its sign bit set.
// TestNaNRolesCoverTheTable holds the two sets to nanUses.
var nanMints = map[string]bool{
	"+": true, "-": true, "*": true, "/": true,
	"fma": true, "sqrt": true,
	"floor": true, "ceil": true, "trunc": true, "round": true, "round_even": true,
	"min": true, "max": true, "min_num": true, "max_num": true,
	useConstructorWiden: true, useRoundFloat: true,
	useStorageConversion: true, useConstructorStorage: true,
	useSimdLane: true,
}

var nanCopies = map[string]bool{useNegate: true, "abs": true, useConstructorCopy: true}

// NaNRole is what a use of float values does with NaNs, for a reader of
// source rather than of values: whether it can make a NaN whose identity
// is the implementation's, and whether its outcome can depend on which
// NaN an operand is.
type NaNRole struct {
	Mints    bool
	Observes bool
}

// NaNRoleOf is the role of the use named by a key of nanUses. A name the
// table does not classify does both: nothing is known of it.
func NaNRoleOf(use string) NaNRole {
	class, classified := nanUses[use]
	if !classified {
		return NaNRole{Mints: true, Observes: true}
	}
	return NaNRole{Mints: nanMints[use], Observes: class == nanObserved}
}

// NaNRoleOfCall is the role of a call to the name the source spells, as
// the interpreter resolves a callee that is no program binding: a float
// intrinsic, a {target}_{op}_{source} conversion, a builtin. known is
// false for a name the interpreter gives no meaning of its own (a program
// function, a parameter, a constructor: the caller's to resolve). The
// float constructors f32(x) and f64(x) are reported as the widening, which
// mints; a caller that knows the operand's width may know better.
func NaNRoleOfCall(name string) (role NaNRole, known bool) {
	switch {
	case typechecker.FloatIntrinsicName(name):
		return NaNRoleOf(name), true
	case typechecker.IsFloatName(name):
		return NaNRoleOf(useConstructorWiden), true
	case isPrimitiveConstructorType(name):
		return NaNRole{}, true
	case strings.HasPrefix(name, "__abstract_") || strings.HasPrefix(name, "__concrete_"):
		return NaNRole{}, true
	}
	if target, op, source, ok := typechecker.ConversionParts(name); ok {
		return NaNRoleOf(conversionUse(target, op, source)), true
	}
	if _, _, _, ok := typechecker.ArithmeticParts(name); ok {
		return NaNRole{}, true // integers
	}
	if _, atomic := semir.LookupAtomicBuiltin(name); atomic {
		return NaNRole{}, true // integer carriers
	}
	switch name {
	case "view", "span", "view_as", "span_as", "subslice":
		return NaNRole{}, true // borrows move values
	case "assert_eq", "assert_ne":
		return NaNRoleOf(useAssert), true
	case "volatile_zero":
		return NaNRoleOf(useZero), true
	}
	if _, builtin := getBuiltin(name); builtin {
		return NaNRole{}, true
	}
	return NaNRole{}, false
}

// useNoFloat is the row of a conversion that reads no float value.
const useNoFloat = "conversion of an integer"

// conversionUse names the row of nanUses for the conversion
// {target}_{op}_{source}, by the types its name spells.
func conversionUse(target, op, source string) string {
	floatSource := typechecker.IsFloatName(source) || typechecker.IsStorageFloatName(source)
	storage := typechecker.IsStorageFloatName(source) || typechecker.IsStorageFloatName(target)
	switch {
	case !floatSource && !storage:
		// An integer in: a number out, or the pattern the program wrote.
		return useNoFloat
	case op == "bits" && !floatSource:
		return useNoFloat
	case op == "bits":
		return useBits
	case storage:
		return useStorageConversion
	case op == "saturating":
		return useSaturatingInteger
	case op == "round":
		return useRoundFloat
	case op == "trunc":
		return useTruncInteger
	case op == "checked":
		return useCheckedInteger
	}
	return ""
}

// floatOperand is the float a use reads from obj: the Float itself, or for
// an operation's NaN the interpreter's choice, counted unless the use is
// on the allowlist. record is the NaN's record when the use carried one
// uncounted, so that a NaN result is held as some NaN again (carry).
func floatOperand(obj object.Object, use string, env *object.Environment) (f *object.Float, record *object.NaNs, ok bool) {
	switch v := obj.(type) {
	case *object.Float:
		return v, nil, true
	case object.SomeNaN:
		if nanUses[use] == nanObserved {
			return v.Observe(env.NaNs()), nil, true
		}
		return v.Carried(), v.Record(), true
	}
	return nil, nil, false
}

// observedFloat is floatOperand for a use that is not on the allowlist.
func observedFloat(obj object.Object, env *object.Environment) (*object.Float, bool) {
	switch v := obj.(type) {
	case *object.Float:
		return v, true
	case object.SomeNaN:
		return v.Observe(env.NaNs()), true
	}
	return nil, false
}

// carry is the result of an allowlisted use that read an operation's NaN
// of record: a NaN result is some NaN of that record, where the scope the
// use ran in tracked none.
func carry(result object.Object, record *object.NaNs) object.Object {
	if record == nil {
		return result
	}
	if f, isFloat := result.(*object.Float); isFloat {
		return record.Some(f)
	}
	return result
}

// operation is the result of an operation: a NaN is some NaN in a scope
// that tracks them, and the Float itself in any other. Which NaN an
// operation yields is the implementation's (docs/spec/20-types.md section
// 11.3.3), and this interpreter's is one choice; copies of a NaN are not
// operations, and keep their pattern.
func operation(result *object.Float, env *object.Environment) object.Object {
	if result.Value != result.Value {
		return env.NaNs().Some(result)
	}
	return result
}

// evalFloatInfix evaluates an operator over two float values, either of
// which may be an operation's NaN.
func evalFloatInfix(operator string, left, right object.Object, env *object.Environment) object.Object {
	if l, isFloat := left.(*object.Float); isFloat {
		if r, isFloat := right.(*object.Float); isFloat {
			return evalFloatInfixExpression(operator, l, r, env)
		}
	}
	l, lRecord, lOK := floatOperand(left, operator, env)
	r, rRecord, rOK := floatOperand(right, operator, env)
	if !lOK || !rOK {
		return newError("type mismatch: %s %s %s", left.Type(), operator, right.Type())
	}
	if lRecord == nil {
		lRecord = rRecord
	}
	return carry(evalFloatInfixExpression(operator, l, r, env), lRecord)
}

// negateSomeNaN is -x over an operation's NaN: the sign-bit flip of some
// NaN is some NaN.
func negateSomeNaN(operand object.SomeNaN) object.Object {
	f := operand.Carried()
	return operand.Record().Some(&object.Float{Value: -f.Value, Bits: f.Bits, Format: f.Format})
}

// GuardSomeNaN runs eval, an evaluation that tracks NaNs under nans, and
// turns the stop the representation of an operation's NaN forces on code
// nobody classified — comparing one by identity, hashing one, asserting
// one to be a Float without a check: each a runtime error that names
// object.SomeNaN — into an observation and a failed evaluation, reported
// by stopped. Any other panic continues: one that is not a runtime error,
// whatever its text, and a runtime error about anything else.
func GuardSomeNaN(nans *object.NaNs, eval func() object.Object) (outcome object.Object, stopped bool) {
	defer func() {
		raised := recover()
		if raised == nil {
			return
		}
		failure, isRuntime := raised.(runtime.Error)
		if !isRuntime || !strings.Contains(failure.Error(), "object.SomeNaN") {
			panic(raised)
		}
		nans.Observe()
		outcome, stopped = &object.Error{Message: "the interpreter has no rule for an operation's NaN here: " + failure.Error()}, true
	}()
	return eval(), false
}

// ApplyNoCopyTrackingNaNs is ApplyNoCopy in an evaluation that tracks the
// NaNs its operations yield (ApplyTrackingNaNs).
func ApplyNoCopyTrackingNaNs(fn object.Object, args []object.Object, nans *object.NaNs) object.Object {
	return applyFunction(fn, args, object.Evaluation{NaNs: nans})
}

// ApplyNoCopyCaptureTrackingNaNs is ApplyNoCopyCapture in an evaluation
// that tracks the NaNs its operations yield (ApplyTrackingNaNs).
func ApplyNoCopyCaptureTrackingNaNs(fn object.Object, args []object.Object, localName string, nans *object.NaNs) (object.Object, object.Object) {
	return applyNoCopyCapture(fn, args, localName, object.Evaluation{NaNs: nans})
}

// ApplyTrackingNaNs is Apply in an evaluation that tracks the NaNs its
// operations yield: each is an object.SomeNaN of nans, and nans counts
// the uses that depend on which NaN one is. A result reached with
// nans.Observed() unchanged is the language's for every NaN the
// operations may have yielded (docs/spec/20-types.md section 11.3.3).
func ApplyTrackingNaNs(fn object.Object, args []object.Object, nans *object.NaNs) object.Object {
	return applyFunction(fn, snapshotArguments(args), object.Evaluation{NaNs: nans})
}
