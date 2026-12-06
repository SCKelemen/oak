package typechecker

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
)

// flattenTypeApplicationSyntax decodes the parser's left-associated
// IndexExpression representation: F[A][B] becomes F with arguments A, B.
func flattenTypeApplicationSyntax(expr ast.Expression) (string, []ast.Expression, bool) {
	switch e := expr.(type) {
	case *ast.Identifier:
		return e.Value, nil, e.Value != ""
	case *ast.IndexExpression:
		name, args, ok := flattenTypeApplicationSyntax(e.Left)
		if !ok || e.Index == nil {
			return "", nil, false
		}
		if marker, ok := e.Index.(*ast.Identifier); ok && (marker.Value == "" || marker.Value == "*") {
			return "", nil, false
		}
		if _, arrayLength := e.Index.(*ast.IntegerLiteral); arrayLength {
			return "", nil, false
		}
		return name, append(args, e.Index), true
	default:
		return "", nil, false
	}
}

func (tc *TypeChecker) parseGenericTypeApplication(expr ast.Expression) (Type, bool) {
	name, argExprs, ok := flattenTypeApplicationSyntax(expr)
	if !ok || len(argExprs) == 0 {
		return nil, false
	}
	if name == "Buffer" {
		// Owned foreign buffers (docs/spec/92-ffi.md section 2.8): the
		// element type must have one meaning on both sides of the boundary.
		if len(argExprs) != 1 && len(argExprs) != 2 {
			tc.addError(expr, "Buffer[T] or Buffer[T, Custody]: an element type and at most one custody state")
			return nil, true
		}
		element := tc.parseTypeExpression(argExprs[0])
		if element == nil {
			return nil, true
		}
		if !tc.boundarySpanElement(element, map[string]bool{}) {
			tc.addError(argExprs[0], "Buffer[%s]: the element type must be a boundary type — a fixed-width integer, a floating-point or storage format, Bool, a proven-layout struct of those, or a boundary tagged union (docs/spec/92-ffi.md section 2.5.1)", element)
			return nil, true
		}
		custody := HostCustody
		if len(argExprs) == 2 {
			// The custody state is a marker name, never a type
			// (docs/spec/92-ffi.md section 2.8.5).
			marker, isName := argExprs[1].(*ast.Identifier)
			if !isName || marker.Value == "" {
				tc.addError(argExprs[1], "Buffer[T, S]: the custody state is a bare name such as Host or Device")
				return nil, true
			}
			_, isValue := tc.env.Get(marker.Value)
			_, isType := tc.env.GetType(marker.Value)
			// The marker keeps the spelling the program wrote
			// (compiler/builtin_shadow.go, labelsOf), and a declaration
			// of that spelling may stand under an internal name: a
			// binder of the body that holds a function under a builtin's
			// name, in any package, and in the root's own text a
			// function of the root under one and a declaration that gave
			// its name up. The state names each as it did when every
			// identifier of the spelling was renamed with it.
			if !isValue && !isType {
				isValue, isType = tc.custodyStateNamesInternal(marker)
			}
			if isValue || isType {
				tc.addError(argExprs[1], "Buffer[T, %s]: the custody state names a state, not the declared type %s", marker.Value, marker.Value)
				return nil, true
			}
			custody = marker.Value
		}
		return &BufferType{Element: element, Custody: custody}, true
	}
	if name == "Atomic" {
		if len(argExprs) != 1 {
			tc.addError(expr, "Atomic[...] expects exactly one fixed-width integer carrier")
			return nil, true
		}
		element := tc.parseTypeExpression(argExprs[0])
		if element == nil {
			return nil, true
		}
		if tc.refinedAtomicCarrier(argExprs[0], element) {
			return nil, true
		}
		atomicType, err := NewAtomicType(element)
		if err != nil {
			tc.addError(expr, "%v", err)
			return nil, true
		}
		return atomicType, true
	}
	args := make([]Type, 0, len(argExprs))
	for _, argExpr := range argExprs {
		arg := tc.parseTypeExpression(argExpr)
		if arg == nil {
			return nil, true
		}
		args = append(args, arg)
	}
	// A concrete application of a declared generic RECORD instantiates to a
	// nominal record type right here (field access, layout, and mutation
	// then need no special cases); other concrete applications are recorded
	// for the backend to monomorphize (typechecker/mono.go).
	if template, isRecordTemplate := tc.recordTemplates[name]; isRecordTemplate {
		// An argument the template stores in a field is the type of a
		// value (docs/spec/20-types.md section 3.2).
		admitted, restricted := tc.requireValueTypeArguments(expr, name, args)
		if !admitted {
			return nil, true
		}
		// The application may stand in a field of the instance it names.
		if reference := tc.recordInstanceReference(template, args); reference != nil {
			return reference, true
		}
		if instantiated := tc.instantiateApplication(template, args, restricted); instantiated != nil {
			return instantiated, true
		}
		for _, arg := range args {
			if _, isVar := arg.(*TypeVar); isVar {
				return nil, true // open application inside a template signature
			}
		}
		tc.addError(expr, "cannot instantiate %s with these arguments", name)
		return nil, true
	}
	if symbol, recorded := tc.recordADTInstantiation(name, args); recorded {
		tc.noteWrittenInstance(name, symbol, expr)
	}
	return &GenericType{Name: name, TypeArgs: args}, true
}

func adtInstantiation(typ Type) (name, onlyVariant string, args []Type, ok bool) {
	switch t := typ.(type) {
	case *ADTType:
		return t.Name, "", nil, true
	case *GenericType:
		return t.Name, "", t.TypeArgs, true
	case *NarrowedADTVariantType:
		return t.ADTName, t.VariantName, t.TypeArgs, true
	default:
		return "", "", nil, false
	}
}

func (tc *TypeChecker) storedIndexType(spelling string) Type {
	return tc.parseTypeExpression(&ast.Identifier{Value: spelling})
}

func typeListsEqual(left, right []Type) bool {
	if len(left) != len(right) {
		return false
	}
	for i := range left {
		if !left[i].Equals(right[i]) {
			return false
		}
	}
	return true
}

func (tc *TypeChecker) instantiateStoredType(spelling string, bindings map[string]Type) Type {
	if bound, ok := bindings[spelling]; ok {
		return bound
	}
	return tc.storedIndexType(spelling)
}

// substituteNamedADTParameters replaces the parameters a declaration's
// payload type names. It serves the arguments that are not all concrete
// (a type variable of a constrained generic, no argument at all): the
// payload of an instance is instantiated from the declaration's syntax
// instead (instancePayload). An application whose arguments the
// substitution closes is the instance it names.
func (tc *TypeChecker) substituteNamedADTParameters(typ Type, bindings map[string]Type) Type {
	if typ == nil {
		return nil
	}
	switch t := typ.(type) {
	case *ADTType:
		if bound, ok := bindings[t.Name]; ok {
			return bound
		}
		return t
	case *ArrayType:
		return &ArrayType{
			Length: t.Length, IsSlice: t.IsSlice, IsSpan: t.IsSpan,
			ElementType: tc.substituteNamedADTParameters(t.ElementType, bindings),
		}
	case *GenericType:
		arguments := make([]Type, len(t.TypeArgs))
		for i, argument := range t.TypeArgs {
			arguments[i] = tc.substituteNamedADTParameters(argument, bindings)
		}
		// Recorded when the arguments are now concrete, so the instance is
		// laid out; left alone while one still names a parameter.
		tc.recordADTInstantiation(t.Name, arguments)
		return &GenericType{Name: t.Name, TypeArgs: arguments}
	case *RecordType:
		// A record template applied to the parameters is that template at
		// the substituted arguments (Pair[T, u8] at T := u16 is Pair[u16,
		// u8]), never the declaration-time record with its fields
		// replaced: that one keeps the name it had under the parameters.
		if instance, isInstance := tc.recordInstantiationArgs[t.Name]; isInstance && t.Name != "" {
			arguments := make([]Type, len(instance.Args))
			for i, argument := range instance.Args {
				arguments[i] = tc.substituteNamedADTParameters(argument, bindings)
			}
			if closed := tc.instantiateRecordTemplate(tc.recordTemplates[instance.Template], arguments); closed != nil {
				return closed
			}
		}
		fields := make(map[string]Type, len(t.Fields))
		for name, field := range t.Fields {
			fields[name] = tc.substituteNamedADTParameters(field, bindings)
		}
		result := *t
		result.Fields = fields
		return &result
	case *FunctionType:
		parameters := make([]Type, len(t.Parameters))
		for i, parameter := range t.Parameters {
			parameters[i] = tc.substituteNamedADTParameters(parameter, bindings)
		}
		return &FunctionType{
			Parameters: parameters,
			ReturnType: tc.substituteNamedADTParameters(t.ReturnType, bindings),
			Variadic:   t.Variadic,
		}
	default:
		return typ
	}
}

func (tc *TypeChecker) instantiatedVariantPayload(adtName string, variant *object.ADTVariantDef, bindings map[string]Type) Type {
	if variant == nil || variant.Payload == "" {
		return nil
	}
	// An instance of a generic sum has the payloads its declaration's
	// syntax gives under its arguments (typechecker/sum_instances.go).
	// A payload may name a record that was declared after the sum
	// (forward_records.go): what a reader gets is the record.
	if payload, concrete := tc.instancePayload(adtName, variant, bindings); concrete {
		return tc.declaredRecords(payload)
	}
	if variants := tc.adtPayloadTypes[adtName]; variants != nil {
		if checked := variants[variant.Name]; checked != nil {
			// The sum's own parameters stay in scope: an application the
			// bindings leave open is still no instance.
			return tc.declaredRecords(tc.withTemplateParameters(sumParameters(tc.sums.templates[adtName]), func() Type {
				return tc.substituteNamedADTParameters(checked, bindings)
			}))
		}
	}
	return tc.declaredRecords(tc.instantiateStoredType(variant.Payload, bindings))
}

// variantIndexBindings is the first concrete GADT solver. Constructor-result
// equations are solved under one accumulated substitution. Named result
// parameters and fixed positional indices must agree with every prior equation.
func (tc *TypeChecker) variantIndexBindings(
	adt *object.ADTType,
	variant *object.ADTVariantDef,
	actual []Type,
) (map[string]Type, Substitution, bool) {
	if adt == nil || variant == nil {
		return nil, nil, false
	}
	// The declaration of an instance, handed to a checker that validates
	// a rewritten program, says itself which variants it lacks
	// (ast.ADTVariant.Excluded): the checker that made the instance
	// decided it, by the equations below.
	if variant.Excluded {
		return nil, nil, false
	}
	if variant.ResultName != "" && variant.ResultName != adt.Name {
		return nil, nil, false
	}
	indices := variant.ResultIndices
	if len(indices) == 0 && len(adt.TypeParams) > 0 {
		indices = adt.TypeParams
	}
	if len(indices) != len(actual) {
		return nil, nil, len(indices) == 0 && len(actual) == 0
	}

	params := make(map[string]bool, len(adt.TypeParams))
	for _, name := range adt.TypeParams {
		params[name] = true
	}
	bindings := make(map[string]Type)
	substitution := make(Substitution)
	applyBindings := func() {
		for name, bound := range bindings {
			bindings[name] = substitution.Apply(bound)
		}
	}
	unify := func(left, right Type) bool {
		equation := NewUnifier().Unify(substitution.Apply(left), substitution.Apply(right))
		if equation == nil {
			return false
		}
		substitution = substitution.Compose(equation)
		applyBindings()
		return true
	}
	bind := func(name string, value Type) bool {
		value = substitution.Apply(value)
		if prior, exists := bindings[name]; exists {
			if !unify(prior, value) {
				return false
			}
			bindings[name] = substitution.Apply(prior)
			return true
		}
		bindings[name] = value
		return true
	}

	for i, expected := range indices {
		actualIndex := substitution.Apply(actual[i])
		if params[expected] {
			if !bind(expected, actualIndex) {
				return nil, nil, false
			}
			continue
		}

		concrete := tc.storedIndexType(expected)
		if concrete == nil || !unify(actualIndex, concrete) {
			return nil, nil, false
		}
		// A fixed result at position i also refines the ADT parameter occupying
		// that position. Compose it with any equation already established for
		// that parameter; never overwrite an earlier binding.
		if i < len(adt.TypeParams) && !bind(adt.TypeParams[i], concrete) {
			return nil, nil, false
		}
	}
	return bindings, substitution, true
}

func (tc *TypeChecker) variantReachable(typ Type, adtName string, variant *object.ADTVariantDef) bool {
	name, _, args, ok := adtInstantiation(typ)
	if !ok || name != adtName {
		return false
	}
	adt := tc.adtTypes[adtName]
	_, _, reachable := tc.variantIndexBindings(adt, variant, args)
	return reachable
}

func (tc *TypeChecker) variantResultType(
	adt *object.ADTType,
	variant *object.ADTVariantDef,
	expected Type,
) Type {
	if expected != nil {
		if name, _, _, ok := adtInstantiation(expected); ok && name == adt.Name && tc.variantReachable(expected, adt.Name, variant) {
			return expected
		}
	}
	if len(variant.ResultIndices) == 0 {
		return &ADTType{Name: adt.Name}
	}
	args := make([]Type, 0, len(variant.ResultIndices))
	param := make(map[string]bool, len(adt.TypeParams))
	for _, name := range adt.TypeParams {
		param[name] = true
	}
	for _, spelling := range variant.ResultIndices {
		if param[spelling] {
			return &ADTType{Name: adt.Name}
		}
		arg := tc.storedIndexType(spelling)
		if arg == nil {
			return nil
		}
		args = append(args, arg)
	}
	return &GenericType{Name: adt.Name, TypeArgs: args}
}

func variantResultString(adt *object.ADTType, variant *object.ADTVariantDef) string {
	name := variant.ResultName
	if name == "" && adt != nil {
		name = adt.Name
	}
	if len(variant.ResultIndices) == 0 {
		return name
	}
	return fmt.Sprintf("%s[%s]", name, strings.Join(variant.ResultIndices, ", "))
}

func constructorResultSyntax(result ast.Expression) (string, []string, error) {
	name, args, ok := flattenTypeApplicationSyntax(result)
	if !ok || len(args) == 0 {
		return "", nil, fmt.Errorf("result must be an applied ADT type")
	}
	indices := make([]string, 0, len(args))
	for _, arg := range args {
		ident, atomic := arg.(*ast.Identifier)
		if !atomic || ident.Value == "" {
			return "", nil, fmt.Errorf("result indices must be atomic type names or parameters")
		}
		indices = append(indices, ident.Value)
	}
	return name, indices, nil
}

// custodyStateNamesInternal reports whether the custody state written at
// marker names a value or a type that stands under an internal name of
// its spelling: a binder of the body that holds a function
// (ast.BuiltinShadowName), in any package; and, in the text of the root,
// what the root declares under the name and holds under an internal one,
// a function under a builtin's name or a declaration that gave its name
// up (ast.GivenUpName). Another package's state of that spelling names
// neither: the root's declaration is the root's
// (docs/spec/83-modules.md section 3.4).
func (tc *TypeChecker) custodyStateNamesInternal(marker *ast.Identifier) (isValue, isType bool) {
	name := marker.Value
	if tc.boundInBody(ast.BuiltinShadowName(name)) {
		return true, false
	}
	site := tc.packageOf(marker.Token)
	renames, elaborated := tc.packageRenames[tc.rootPackage]
	if site == "" && elaborated {
		// Syntax that carries no package in a program of packages is the
		// root's (uniformCallee).
		site = tc.rootPackage
	}
	var internals []string
	switch {
	case elaborated && site == tc.rootPackage:
		if internal, renamed := renames[name]; renamed {
			internals = append(internals, internal)
		}
	case !elaborated && site == "":
		// A bare source: the root alone.
		internals = append(internals, ast.BuiltinShadowName(name), ast.GivenUpName(name))
	}
	for _, internal := range internals {
		if _, bound := tc.env.Get(internal); bound {
			isValue = true
		}
		if _, declared := tc.env.GetType(internal); declared {
			isType = true
		}
	}
	return isValue, isType
}
