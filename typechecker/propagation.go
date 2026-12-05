package typechecker

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
)

// CodeTryType refuses a `try` whose function's result, or whose operand,
// is no type the try propagates through (docs/spec/10-syntax.md section
// 2d).
const CodeTryType = "OAK-M0402"

// A `try` is lowered before checking to the match the library wrote by
// hand (compiler/try.go): `e ? | .Err(b) => .Err(b) | .Ok(x) => rest`, or
// the pair None and Some. Which pair is read from the spelling of the
// function's result, `Result[…]` or `Option[…]`, and the lowering knows
// nothing else about the name: a program may declare a type under it
// (whether it may is the road map's question 65), and the operand is
// whatever the program wrote.
//
// The arms of that match were then read as the program's own. A program
// whose `Option` has the variants `Present` and `Absent` was told "variant
// None not found in ADT Option" at a `try`; one whose `Result` has a third
// variant, "match is not exhaustive"; a record under the name, "variant
// pattern used on non-ADT type": refusals of text the program did not
// write, in words about a match it cannot see.
//
// What the spelled name is, and what the operand is, is decided here,
// where both are resolved. The lowering marks the match it writes
// (ast.MatchExpression.Try) at each of its three sites: a function of the
// package, a function literal and a function declared in a body. A marked
// match is judged before its arms are read, against exactly what the arms
// need of the two types, and what does not hold is refused once, at the
// `try`, with OAK-M0402 and the program's types. Nothing is refused that
// was accepted, and nothing accepted that was refused: the judgment asks
// what the arms would have asked.

// callable is the function whose body is being checked: its result as the
// declaration gave it, nil for one that declares none and for one whose
// result did not resolve.
type callable struct {
	result Type
}

// enterCallable records the result of the function whose body is about to
// be checked and returns the one around it.
func (tc *TypeChecker) enterCallable(result Type) callable {
	outer := tc.callable
	tc.callable = callable{result: result}
	return outer
}

// tryPropagates judges the match that stands for a `try`: whether the
// function's result and the operand are types the try propagates through.
// It reports what is not, and returns false: the arms are then not read,
// since nothing in them is the program's but the rest of the block, which
// has no binding to stand on. operandFailed says that the operand did not
// check and has said why: the try has nothing to add to that (failed.go).
// A type that nothing declares is not judged: it returns true, and the arms
// say of the name what every other use of it says.
func (tc *TypeChecker) tryPropagates(expr *ast.MatchExpression, operand Type, analysis MatchAnalysis, operandFailed bool) bool {
	if operandFailed {
		tc.markFailed(expr)
		return false
	}
	// A name that nothing declares is no type, and nothing is judged of
	// it here. It is reported where it is written (unknown_types.go), and
	// every use of it that needs the sum type says so in the same words
	// (OAK-T1002, "ADT type Option not found"). The arms are read as they
	// were, so that the `try` is one more use of the name and says what
	// the others say.
	if tc.namesNoDeclaredSum(operand) || tc.namesNoDeclaredSum(tc.callable.result) {
		return true
	}
	pair := expr.Try
	written := "Result[…]"
	leaves := "what " + pair.Err + " carries"
	if !pair.ErrPayload {
		written = "Option[…]"
		leaves = pair.Err
	}
	refuse := func(help string, format string, args ...interface{}) bool {
		d := tc.addTypeDiagnostic(expr, CodeTryType, "try: "+fmt.Sprintf(format, tc.distinctSpellings(args)...))
		d.AddNote(fmt.Sprintf("the function's result is written %s, so a try in it binds the payload of %s and leaves the function with %s (docs/spec/10-syntax.md section 2d)", written, pair.Ok, leaves))
		d.AddHelp(help)
		return false
	}
	const writeTheMatch = "write the match the try stands for, with the variants the type has"

	// The arm that leaves the function. An instance of a generic function
	// does not read it where the instance's indices exclude the variant
	// (ruled_out_arms.go), so nothing is asked of the result there.
	leavingRead := true
	if len(expr.Arms) == 2 && len(analysis.Arms) == 2 && analysis.Arms[0].Impossible {
		leavingRead = !tc.armOfAnotherInstance(operand, expr.Arms[0].Pattern)
	}

	// The function's result: the arm that leaves the function makes a
	// value of it with the variant that carries the error, and `try e`
	// as a block's value makes one with the other. A result that did not
	// resolve has said why where it is written, and the try has nothing
	// to add (failed.go).
	result := tc.callable.result
	if result == nil {
		tc.markFailed(expr)
		return false
	}
	var resultErr, resultOk Type
	{
		name, _, _, isSum := adtInstantiation(result)
		declared := tc.adtTypes[name]
		if !isSum || declared == nil {
			return refuse("declare the result as a sum type with the variants "+pair.Ok+" and "+pair.Err+", or write the match the try stands for",
				"the function's result is %s, which is not a sum type", result)
		}
		made := []string{pair.Err}
		if pair.Rewrap {
			made = append(made, pair.Ok)
		}
		for _, variantName := range made {
			if variantName == pair.Err && !leavingRead {
				continue
			}
			variant, has := tc.findADTVariant(name, variantName)
			if !has {
				return refuse(writeTheMatch, "the function's result %s has no variant %s: %s", result, variantName, variantsOf(declared))
			}
			carries := variant.Payload != ""
			wanted := variantName == pair.Ok || pair.ErrPayload
			if carries != wanted {
				if wanted {
					return refuse(writeTheMatch, "the variant %s of the function's result %s carries nothing, and the try leaves the function with what the operand's %s carries", variantName, result, variantName)
				}
				return refuse(writeTheMatch, "the variant %s of the function's result %s carries a payload, and the try leaves the function with %s alone", variantName, result, variantName)
			}
			payload := tc.variantPayloadType(result, variant)
			if payload == nil {
				return refuse(writeTheMatch, "no value of the function's result %s is the variant %s", result, variantName)
			}
			if variantName == pair.Err {
				resultErr = payload
			} else {
				resultOk = payload
			}
		}
	}

	// The operand: one arm for each of the two variants, a binding for
	// the payload of the one, and nothing for a third.
	name, _, _, isSum := adtInstantiation(operand)
	declared := tc.adtTypes[name]
	if !isSum || declared == nil {
		return refuse("give the try a value of a sum type with the variants "+pair.Ok+" and "+pair.Err,
			"the operand is %s, which is not a sum type", operand)
	}
	okVariant, hasOk := tc.findADTVariant(name, pair.Ok)
	errVariant, hasErr := tc.findADTVariant(name, pair.Err)
	switch {
	case !hasOk && !hasErr:
		return refuse(writeTheMatch, "the operand's type %s has no variant %s and no variant %s: %s", operand, pair.Ok, pair.Err, variantsOf(declared))
	case !hasOk:
		return refuse(writeTheMatch, "the operand's type %s has no variant %s: %s", operand, pair.Ok, variantsOf(declared))
	case !hasErr:
		return refuse(writeTheMatch, "the operand's type %s has no variant %s: %s", operand, pair.Err, variantsOf(declared))
	}
	if okVariant.Payload == "" {
		return refuse(writeTheMatch, "the variant %s of the operand's type %s carries nothing for the try to bind", pair.Ok, operand)
	}
	if carries := errVariant.Payload != ""; carries != pair.ErrPayload {
		if pair.ErrPayload {
			return refuse(writeTheMatch, "the variant %s of the operand's type %s carries nothing for the try to leave the function with", pair.Err, operand)
		}
		return refuse(writeTheMatch, "the variant %s of the operand's type %s carries a payload, and the try leaves the function with %s alone", pair.Err, operand, pair.Err)
	}
	if analysis.Reliable && len(analysis.Missing) != 0 {
		return refuse(writeTheMatch, "the operand's type %s has more than the variants %s and %s, and the try has no arm for %s", operand, pair.Ok, pair.Err, strings.Join(analysis.Missing, ", "))
	}

	// What the operand carries is what the function's result is made of.
	if resultErr != nil && pair.ErrPayload {
		if carried := tc.variantPayloadType(operand, errVariant); carried != nil && !tc.isAssignable(carried, resultErr) {
			return refuse("match the operand and make the function's own "+pair.Err+" from what it carries",
				"the operand's %s carries %s, and the %s of the function's result %s carries %s", pair.Err, carried, pair.Err, result, resultErr)
		}
	}
	if resultOk != nil {
		if carried := tc.variantPayloadType(operand, okVariant); carried != nil && !tc.isAssignable(carried, resultOk) {
			return refuse("bind the payload (`x := try e`) and make the function's own "+pair.Ok+" from it",
				"the operand's %s carries %s, and the %s of the function's result %s carries %s", pair.Ok, carried, pair.Ok, result, resultOk)
		}
	}
	return true
}

// namesNoDeclaredSum reports a type that is written as a sum type's, a
// name or a name with arguments, and that no declaration of a type names.
func (tc *TypeChecker) namesNoDeclaredSum(of Type) bool {
	name, _, _, written := adtInstantiation(of)
	return written && name != "" && tc.adtTypes[name] == nil && !tc.declaresTypeNamed(name)
}

// variantsOf names the variants a sum type declares, for a message that
// says a variant is not among them.
func variantsOf(declared *object.ADTType) string {
	names := make([]string, 0, len(declared.Variants))
	for _, variant := range declared.Variants {
		names = append(names, variant.Name)
	}
	switch len(names) {
	case 0:
		return "it declares no variant"
	case 1:
		return "its one variant is " + names[0]
	}
	return "its variants are " + strings.Join(names[:len(names)-1], ", ") + " and " + names[len(names)-1]
}
