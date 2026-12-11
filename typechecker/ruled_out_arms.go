package typechecker

import "github.com/SCKelemen/oak/ast"

// An arm the pattern analysis rules out is one that earlier arms cover
// (OAK-T0202) or that the scrutinee's refinement makes impossible
// (OAK-T0203): docs/spec/35-pattern-analysis.md sections 4 and 5. It is
// semantically never, so its type stays out of the join of the match
// (section 7). What stands in it is still an expression of the program,
// and every lane writes it: its names are resolved, its calls are bound
// and its operators take their checked forms like any other arm's, and
// its errors are errors. An arm that was left unread was written as it
// is spelled: a name that nothing declares stopped the C compiler, and a
// division was C's.
//
// The body is read with its binders at the payload types the sum type
// declares, and with the scrutinee as the variant the pattern names, so
// nothing in it follows from the impossibility.

// armScope is an arm with the scope its pattern was checked in and the
// type its scrutinee has inside it.
type armScope struct {
	arm      *ast.MatchArm
	env      *TypeEnvironment
	narrowed Type
	// anotherInstance marks the arm of a variant the instance of a generic
	// function excludes. Its body belongs to the instance that has the
	// variant, so it is read here for the errors every instance reports —
	// names, calls and constructors — but its type is not held to this
	// instance's result (docs/spec/35-pattern-analysis.md section 7.1).
	anotherInstance bool
}

// checkArmBody checks the body of one arm in the arm's scope, which the
// caller has entered, and returns its type: never for a body that did not
// check. Arms are alternatives: each starts from the facts live before
// the match, and the caller joins what each leaves dead.
func (tc *TypeChecker) checkArmBody(expr *ast.MatchExpression, checked armScope, armsBefore []bool, statementPosition bool, expected Type) Type {
	arm, armEnv := checked.arm, checked.env
	// What the body is told about a narrowing that ended is told for
	// the body alone (narrowing.go).
	defer func(mark int) { tc.endedNarrowings = tc.endedNarrowings[:mark] }(len(tc.endedNarrowings))
	tc.restoreDead(armsBefore)
	// Capture the pattern's own binders before installing a narrowed
	// type for the original scrutinee.
	shadowed := tc.hideBinderFacts(armEnv.store)

	// A binder that bound a narrowed scrutinee whole keeps the narrowing
	// only where the body cannot change the binder (narrowing.go).
	tc.widenBindersThatMayChange(armEnv, arm.Body)

	// If pattern narrowed the type, bind it in the environment
	// This allows the arm body to use the narrowed type
	if narrowedVariant, ok := checked.narrowed.(*NarrowedADTVariantType); ok {
		// The scrutinee is narrowed only where its original binding is
		// visible. A payload of the same name keeps its payload type.
		if ident, ok := expr.Scrutinee.(*ast.Identifier); ok {
			// A name the body may give another value is not narrowed
			// (narrowing.go).
			if _, boundByPattern := armEnv.store[ident.Value]; !boundByPattern {
				if at, changes := tc.whatChangesNarrowedName(ident.Value, arm.Body); changes {
					tc.endedNarrowings = append(tc.endedNarrowings, endedNarrowing{name: ident.Value, constructor: narrowedVariant.VariantName, at: at})
				} else {
					armEnv.SetType(ident.Value, narrowedVariant)
				}
			}
		}
	}

	// Type check arm body expression with narrowed type context,
	// inferring literals against the expected result type.
	var armType Type
	armMark := tc.enterArmFacts(expr, arm)
	if statementPosition {
		armType = tc.checkExpressionContext(arm.Body, true)
	} else if expected != nil {
		armType = tc.checkExpression(arm.Body, expected)
	} else {
		armType = tc.checkExpression(arm.Body)
	}
	tc.popExtentFacts(armMark)
	tc.restoreBinderFacts(shadowed)
	if armType == nil {
		// Unreachable or error - use never type
		return &NeverType{}
	}
	if checked.anotherInstance {
		// The body is typed by the result of the instance that has the
		// variant, not by this instance's. It was read above so that a name
		// or constructor nothing declares is an error here too.
		return &NeverType{}
	}
	if expected != nil && !tc.isAssignable(armType, expected) {
		tc.addCodedError(whereValueEnds(arm.Body, armType, arm.Body), CodeTypeMismatch, "match arm: expected type %s, got %s", expected, armType)
	}
	return armType
}

// valueTypeOfArms is the type the arms that count give a match no
// position types, where it is one a value has: an arm ruled out is
// checked against it. A join that is never (no arm counts), or that has
// no representation (the match is refused for it), types nothing.
func valueTypeOfArms(join Type) Type {
	switch join.(type) {
	case nil, *NeverType, *UnionType, *AnyType:
		return nil
	}
	return join
}

// armOfAnotherInstance reports whether an impossible arm is one the
// instance of a generic function has from its template: an arm for a
// variant that the instance's indices exclude
// (docs/spec/30-adts-patterns.md section 9.1). The template writes it for
// the instance that has the variant, and its body is typed by that
// variant's result (`.Flag(b) => b` gives a Bool, in the instance at
// Bool); here it has no type to be checked at. It is checked in the
// instance that has the variant.
//
// An arm that names another constructor than the one an enclosing arm
// narrowed the scrutinee to is no such arm: the instance has the variant.
func (tc *TypeChecker) armOfAnotherInstance(scrutineeType Type, pattern ast.Pattern) bool {
	if !tc.checkingSpecialization && tc.instanceBodies == 0 {
		return false
	}
	variantPattern, isVariant := pattern.(*ast.VariantPattern)
	narrowed, isNarrowed := scrutineeType.(*NarrowedADTVariantType)
	if !isVariant || !isNarrowed || variantPattern.Variant.Value == narrowed.VariantName {
		return true
	}
	variant, declared := tc.findADTVariant(narrowed.ADTName, variantPattern.Variant.Value)
	return !declared || !tc.variantReachable(scrutineeType, narrowed.ADTName, variant)
}
