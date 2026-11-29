package typechecker

import (
	"fmt"
	"sort"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// Refinement types (docs/spec/20-types.md section 12, docs/spec/125-verification.md
// §7). `Small: type = u16 where value < u16(256)` declares a nominal type
// whose values are the base type's values satisfying the predicate. The
// predicate is a Bool expression over `value`, checked like any expression
// with `value` bound at the base type. A refined value flows to its base
// freely (the refinement is dropped, as arithmetic drops it); a base value
// becomes refined only through the checked construction `Small(v)`, which
// the backend realizes as the base value guarded by the predicate — a trap,
// never a wrong value — and the interpreter as an assertion. Inside a body,
// a parameter or binding of a refined type carries the predicate as extent
// facts, so `table[i]` with `i: Small` and a 256-element table is proven.

// CodeRefinementShape reports a refinement declaration outside the shape:
// a base that is not a machine integer, a predicate that is not Bool.
const CodeRefinementShape = "OAK-T0602"

// CodeRefinementLiteral reports an integer literal written where a refined
// type is expected whose predicate is not proven of the literal at compile
// time (docs/spec/20-types.md section 12).
const CodeRefinementLiteral = "OAK-T0603"

type refinementInfo struct {
	base      *PrimitiveType
	predicate ast.Expression
}

// checkRefinementType registers `Name: type = Base where pred`.
func (tc *TypeChecker) checkRefinementType(stmt *ast.ADTType) {
	if len(stmt.TypeParams) != 0 || len(stmt.Variants) != 1 || stmt.Variants[0].Payload == nil {
		tc.addTypeDiagnostic(stmt.Name, CodeRefinementShape,
			fmt.Sprintf("refinement %s: a refinement names one base type and no type parameters", stmt.Name.Value))
		return
	}
	baseType := tc.parseTypeExpression(stmt.Variants[0].Payload)
	base, isPrim := baseType.(*PrimitiveType)
	if !isPrim || !tc.isNumericType(base) || base.Refinement != "" {
		tc.addTypeDiagnostic(stmt.Name, CodeRefinementShape,
			fmt.Sprintf("refinement %s: the base must be a machine integer type, not %s", stmt.Name.Value, stmt.Variants[0].Payload.String()))
		return
	}
	// The predicate types with `value` at the base.
	predicateEnv := NewEnclosedTypeEnvironment(tc.env)
	predicateEnv.SetType("value", &PrimitiveType{Name: base.Name})
	outer := tc.env
	tc.env = predicateEnv
	predicateType := tc.checkExpression(stmt.Refinement, &BoolType{})
	tc.env = outer
	if predicateType == nil {
		return
	}
	if !predicateType.Equals(&BoolType{}) {
		tc.addTypeDiagnostic(stmt.Refinement, CodeRefinementShape,
			fmt.Sprintf("refinement %s: the predicate is %s, not Bool", stmt.Name.Value, predicateType.String()))
		return
	}
	if tc.refinements == nil {
		tc.refinements = map[string]*refinementInfo{}
	}
	tc.refinements[stmt.Name.Value] = &refinementInfo{base: &PrimitiveType{Name: base.Name}, predicate: stmt.Refinement}
	tc.env.SetType(stmt.Name.Value, &PrimitiveType{Name: base.Name, Refinement: stmt.Name.Value})
}

// checkRefinementConstruction types `Name(v)` for a refinement Name: the
// argument at the base type, the result refined, the call recorded for
// the backend's guard. Nil when name is not a refinement.
func (tc *TypeChecker) checkRefinementConstruction(name string, call *ast.InvocationExpression) Type {
	info, isRefinement := tc.refinements[name]
	if !isRefinement {
		return nil
	}
	if len(call.Arguments) != 1 {
		tc.addError(call, "refinement %s takes one value to check, got %d", name, len(call.Arguments))
		return nil
	}
	argType := tc.checkExpression(call.Arguments[0], info.base)
	if argType == nil {
		return nil
	}
	if !tc.isAssignable(argType, info.base) {
		if prim, isPrim := argType.(*PrimitiveType); !isPrim || prim.Refinement == "" || !tc.isAssignable(&PrimitiveType{Name: prim.Name}, info.base) {
			tc.addError(call.Arguments[0], "refinement %s checks a %s, got %s", name, info.base.Name, argType.String())
			return nil
		}
	}
	if tc.refinementChecks == nil {
		tc.refinementChecks = map[tokenKey]string{}
	}
	tc.refinementChecks[positionKey(call.Token)] = name
	// Static discharge: the facts in scope prove the predicate of the
	// argument — by the index laws for a bound, by evaluation for a
	// constant, by shape for divisibility (typechecker/discharge.go); the
	// guard is then never emitted, unless another construction at this
	// position keeps its own (typechecker/extents.go recordRefinementDischarge).
	tc.recordRefinementDischarge(call.Token, tc.dischargePredicate(info.predicate, call.Arguments[0], argType, info.base.Name))
	return &PrimitiveType{Name: info.base.Name, Refinement: name}
}

// unrefined is the type an operator computes at: the base of a refined
// type, and any other type unchanged. An operator reads a refined operand
// at its base and yields a base value (docs/spec/20-types.md section 12),
// so `s + s` with s: Slot is a u16 and returns to Slot only through the
// checked construction.
func unrefined(typ Type) Type {
	if prim, isPrim := typ.(*PrimitiveType); isPrim && prim != nil && prim.Refinement != "" {
		return &PrimitiveType{Name: prim.Name}
	}
	return typ
}

// checkRefinedLiteral decides an integer literal written where a refined
// type is expected: a declaration, an assignment, an argument, a field, an
// element, a payload, a return (docs/spec/20-types.md section 12). The
// literal stands for the construction Name(literal) with its check made at
// compile time, so it is admitted exactly when the static discharge proves
// the predicate of it (typechecker/discharge.go) and refused otherwise: a
// literal has no guard to fall back on. negated marks the operand of a
// unary minus, which is one constant with its sign; the diagnostic points
// at node. An expected type that is not refined admits every literal that
// fits it.
func (tc *TypeChecker) checkRefinedLiteral(node ast.Expression, literal *ast.IntegerLiteral, negated bool, expected *PrimitiveType) {
	if expected.Refinement == "" {
		return
	}
	constant, text := literal, literal.Token.Literal
	if negated {
		constant, text = &ast.IntegerLiteral{Token: literal.Token, Value: -literal.Value}, "-"+literal.Token.Literal
	}
	info, declared := tc.refinements[expected.Refinement]
	if !declared {
		tc.addTypeDiagnostic(node, CodeRefinementLiteral,
			fmt.Sprintf("literal %s is not proven inside the refinement %s", text, expected.Refinement))
		return
	}
	if tc.dischargePredicate(info.predicate, constant, info.base, info.base.Name) {
		return
	}
	domain := fmt.Sprintf("%s holds the %s values where %s", expected.Refinement, info.base.Name, info.predicate.String())
	if holds, decided := tc.foldPredicate(info.predicate, constant.Value, info.base.Name); decided && !holds {
		d := tc.addTypeDiagnostic(node, CodeRefinementLiteral,
			fmt.Sprintf("literal %s is outside the refinement %s", text, expected.Refinement))
		d.AddNote(domain)
		return
	}
	// The predicate is outside what the checker evaluates. The literal is
	// refused rather than assumed, and the construction keeps its guard.
	d := tc.addTypeDiagnostic(node, CodeRefinementLiteral,
		fmt.Sprintf("literal %s is not proven inside the refinement %s", text, expected.Refinement))
	d.AddNote(domain + "; a literal is admitted only when that is decided at compile time")
	d.AddHelp(fmt.Sprintf("construct it with %s(%s), which checks the predicate at run time", expected.Refinement, text))
}

// predicateBound reads the exclusive upper bound a predicate puts on
// `value`: `value < K` or `value <= K` with a literal K (either order),
// the tightest such conjunct of an `&&`.
func predicateBound(predicate ast.Expression) (int64, bool) {
	infix, isInfix := predicate.(*ast.InfixExpression)
	if !isInfix {
		return 0, false
	}
	if infix.Operator == "&&" {
		left, okLeft := predicateBound(infix.Left)
		right, okRight := predicateBound(infix.Right)
		switch {
		case okLeft && okRight && right < left:
			return right, true
		case okLeft:
			return left, true
		default:
			return right, okRight
		}
	}
	return upperBoundOf(infix)
}

// predicateNonNegative reports a refinement predicate that bounds its
// value below by zero: a conjunct `value >= K` (or its mirror forms) with
// K at least 0, anywhere in an && chain.
func predicateNonNegative(predicate ast.Expression) bool {
	infix, isInfix := predicate.(*ast.InfixExpression)
	if !isInfix {
		return false
	}
	if infix.Operator == "&&" {
		return predicateNonNegative(infix.Left) || predicateNonNegative(infix.Right)
	}
	low, ok := lowerBoundOf(infix)
	return ok && low >= 0
}

// RefinementDischarged reports whether the construction at tok was proven
// by the facts in scope, so the backend emits no guard.
func (tc *TypeChecker) RefinementDischarged(tok token.Token) bool {
	return tc.refinementDischarged[positionKey(tok)]
}

// Refinement reports a declared refinement: its base type name and predicate.
func (tc *TypeChecker) Refinement(name string) (string, ast.Expression, bool) {
	info, ok := tc.refinements[name]
	if !ok {
		return "", nil, false
	}
	return info.base.Name, info.predicate, true
}

// RefinedConstruction reports the refinement a call at tok constructs.
func (tc *TypeChecker) RefinedConstruction(tok token.Token) (string, bool) {
	name, ok := tc.refinementChecks[positionKey(tok)]
	return name, ok
}

// refinementFacts are the extent facts a binding of a refined type carries:
// the predicate with `value` read as the binding, through the same reader
// the loop guards use (typechecker/extents.go).
func (tc *TypeChecker) refinementFacts(binding string, typ Type) []extentFact {
	prim, isPrim := typ.(*PrimitiveType)
	if !isPrim || prim.Refinement == "" || !tc.localBinding(binding) {
		return nil
	}
	info, ok := tc.refinements[prim.Refinement]
	if !ok {
		return nil
	}
	predicate := substituteIdentifier(info.predicate, "value", binding)
	if predicate == nil {
		return nil
	}
	return tc.factsFromCondition(predicate)
}

// substituteIdentifier copies the expression forms a predicate may use,
// renaming one identifier; anything else yields nil (no facts, never a
// wrong one).
func substituteIdentifier(expr ast.Expression, from, to string) ast.Expression {
	switch e := expr.(type) {
	case *ast.Identifier:
		if e.Value == from {
			return &ast.Identifier{Token: e.Token, Value: to}
		}
		return &ast.Identifier{Token: e.Token, Value: e.Value}
	case *ast.IntegerLiteral:
		return e
	case *ast.Boolean:
		return e
	case *ast.PrefixExpression:
		right := substituteIdentifier(e.Right, from, to)
		if right == nil {
			return nil
		}
		return &ast.PrefixExpression{Token: e.Token, Operator: e.Operator, Right: right}
	case *ast.InfixExpression:
		left := substituteIdentifier(e.Left, from, to)
		right := substituteIdentifier(e.Right, from, to)
		if left == nil || right == nil {
			return nil
		}
		return &ast.InfixExpression{Token: e.Token, Left: left, Operator: e.Operator, Right: right}
	case *ast.InvocationExpression:
		fn, isIdent := e.Function.(*ast.Identifier)
		if !isIdent {
			return nil
		}
		args := make([]ast.Expression, len(e.Arguments))
		for i, arg := range e.Arguments {
			if args[i] = substituteIdentifier(arg, from, to); args[i] == nil {
				return nil
			}
		}
		return &ast.InvocationExpression{Token: e.Token, Function: &ast.Identifier{Token: fn.Token, Value: fn.Value}, Arguments: args}
	}
	return nil
}

// refinedBelow recognizes a construction `Name(e)` of a refinement whose
// predicate is `value < K` or `value <= K`, and returns the exclusive
// bound the constructed value satisfies.
func (tc *TypeChecker) refinedBelow(expr ast.Expression) (string, int64, bool) {
	call, isCall := expr.(*ast.InvocationExpression)
	if !isCall || len(call.Arguments) != 1 {
		return "", 0, false
	}
	// The index is proven before it is typed, so the construction is
	// recognized by its spelling: a call to a declared refinement's name,
	// which the checker types as nothing else.
	fn, isIdent := call.Function.(*ast.Identifier)
	if !isIdent {
		return "", 0, false
	}
	info, ok := tc.refinements[fn.Value]
	if !ok {
		return "", 0, false
	}
	name := fn.Value
	bound, ok := predicateBound(info.predicate)
	if !ok {
		return "", 0, false
	}
	return name, bound, true
}

// recordRefinedIndexProof proves `c[e]` when e has a refined type whose
// predicate bounds it below the container's static extent: the value was
// constructed through the guard, whatever expression produced it.
func (tc *TypeChecker) recordRefinedIndexProof(expr *ast.IndexExpression, arr *ArrayType, indexType Type) {
	prim, isPrim := indexType.(*PrimitiveType)
	if !isPrim || prim.Refinement == "" || arr == nil || arr.Length < 0 || arr.IsSlice || arr.IsSpan {
		return
	}
	info, ok := tc.refinements[prim.Refinement]
	if !ok {
		return
	}
	bound, ok := predicateBound(info.predicate)
	if !ok || bound > arr.Length {
		return
	}
	if info.base != nil && isSignedName(info.base.Name) && !predicateNonNegative(info.predicate) {
		// An upper bound alone does not keep a signed value in range:
		// `S: type = i32 where value < 4` admits S(-3), and TABLE[S(-3)]
		// was emitted unchecked (review: redteam-memory-safety MS-5). The
		// extent laws are stated over naturals, so the predicate must
		// also bound the value below by zero.
		return
	}
	name, _ := extentContainerPath(expr.Left)
	tc.recordCheckedIndexProof(expr.Token, name, arr, "index-in-extent", "checked refinement predicate", "refinement="+prim.Refinement)
}

// RefinementConstructions counts the constructions the program makes: the
// ones whose guard stays (a runtime check) and the ones the facts in scope
// discharged.
func (tc *TypeChecker) RefinementConstructions() (guarded, discharged int) {
	for key := range tc.refinementChecks {
		if tc.refinementDischarged[key] {
			discharged++
		} else {
			guarded++
		}
	}
	return guarded, discharged
}

// Refinements lists the declared refinements by name, sorted.
func (tc *TypeChecker) Refinements() []string {
	names := make([]string, 0, len(tc.refinements))
	for name := range tc.refinements {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// RefinementPredicateOver returns name's predicate with `value` read as
// binding — the hypothesis a theorem over a refined parameter carries.
// False when name is not a refinement or the predicate is outside the
// copyable forms.
func (tc *TypeChecker) RefinementPredicateOver(name, binding string) (ast.Expression, bool) {
	info, ok := tc.refinements[name]
	if !ok {
		return nil, false
	}
	predicate := substituteIdentifier(info.predicate, "value", binding)
	return predicate, predicate != nil
}

// zeroOutsideRefinement reports a refined component of typ whose predicate
// zero does not satisfy — the field path from the binding and the
// refinement's name — for a binding declared without an initializer.
func (tc *TypeChecker) zeroOutsideRefinement(typ Type, path string, visiting map[string]bool) (string, string, bool) {
	switch t := typ.(type) {
	case *PrimitiveType:
		if t.Refinement == "" {
			return "", "", false
		}
		info, ok := tc.refinements[t.Refinement]
		if !ok {
			return "", "", false
		}
		if holds, decided := tc.foldPredicate(info.predicate, 0, info.base.Name); decided && holds {
			return "", "", false
		}
		return path, t.Refinement, true
	case *ArrayType:
		if t.IsSlice || t.IsSpan {
			return "", "", false
		}
		return tc.zeroOutsideRefinement(t.ElementType, path+"[]", visiting)
	case *RecordType:
		if t.Name == "" || visiting[t.Name] {
			return "", "", false
		}
		visiting[t.Name] = true
		order, fields, ok := tc.RecordFields(t.Name)
		if !ok {
			return "", "", false
		}
		for _, field := range order {
			if p, name, outside := tc.zeroOutsideRefinement(fields[field], path+"."+field, visiting); outside {
				return p, name, true
			}
		}
	}
	return "", "", false
}
