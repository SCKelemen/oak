package typechecker

// The arguments a variant's payload takes (docs/spec/30-adts-patterns.md
// sections 1a and 9, docs/spec/90-backend.md section 5c).
//
// The payload of a variant is a type expression over the parameters of
// its declaration, and an instance gives each parameter a type. Which one
// is the variant's own matter: its result is unified with the instance,
// and "the first occurrence of a result parameter binds it". A variant
// without a result returns the declaration applied to its parameters in
// their order, so each parameter takes the argument at its own place, and
// so does every result that names each parameter there. A result that
// names a parameter at another place gives it the argument of that place:
//
//	Rel[A, B]: type =
//	  | Both: B => Rel[A, B]
//	  | Swap: A => Rel[B, A]
//
// In Rel[u8, i64] the payload of Both is an i64, the second argument, and
// so is the payload of Swap: its result names A second.
//
// The checker typed a construction and an arm that way (variantIndexBindings),
// and everything that wrote a payload down for an instance substituted the
// arguments in the declaration's order: the declaration a backend lays
// out, the declaration the theorem deciders quantify over, the zero value
// the interpreter builds. A compiled lane stored the i64 in a u8, a
// decider tried a u8 where the type holds an i64, and storage declared
// without a value held a payload of the other type.
//
// ResultArgumentPlaces is the one rule for the order, read off the
// declaration, and each of those asks it. It agrees with the checker's
// equations on every instance that has the variant
// (TestPayloadArgumentsAreTheEquations).

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
)

// ResultArgumentPlaces says which argument of an instance each type
// parameter of a sum type takes in the payload of one variant. params are
// the declaration's parameters and indices the indices of the variant's
// result, in source order. places[i] is the place of the argument that
// params[i] takes: the first place where the result names the parameter,
// or the parameter's own place where the result does not name it (a
// variant without a result, a result that states a type there).
//
// It returns nil when every parameter takes the argument at its own
// place, which is the declaration's order.
func ResultArgumentPlaces(params, indices []string) []int {
	if len(indices) != len(params) {
		return nil
	}
	var places []int
	for i, param := range params {
		for j, index := range indices {
			if index != param {
				continue
			}
			if j != i {
				if places == nil {
					places = make([]int, len(params))
					for k := range places {
						places[k] = k
					}
				}
				places[i] = j
			}
			break
		}
	}
	return places
}

// ConstructorResultIndices returns the indices of a constructor's result
// as the declaration writes them, and nil for a variant without a result
// or with one that is no application of atomic indices (OAK-T0301).
func ConstructorResultIndices(result ast.Expression) []string {
	if result == nil {
		return nil
	}
	_, indices, err := constructorResultSyntax(result)
	if err != nil {
		return nil
	}
	return indices
}

// VariantArgumentPlaces is ResultArgumentPlaces for a variant of a
// declaration in syntax. A result that does not name the declaration
// with one index for each parameter gives the declaration's order.
func VariantArgumentPlaces(template *ast.ADTType, variant *ast.ADTVariant) []int {
	if template == nil || variant == nil || variant.Result == nil || len(template.TypeParams) == 0 {
		return nil
	}
	name, indices, err := constructorResultSyntax(variant.Result)
	if err != nil || template.Name == nil || name != template.Name.Value {
		return nil
	}
	params := make([]string, 0, len(template.TypeParams))
	for _, parameter := range template.TypeParams {
		if parameter == nil || parameter.Name == nil {
			return nil
		}
		params = append(params, parameter.Name.Value)
	}
	return ResultArgumentPlaces(params, indices)
}

// payloadArgumentPlaces returns the places of the arguments the payload
// of variant takes in the instance of declaration at args, or nil when it
// takes them in the declaration's order: every variant whose result names
// each parameter at its own place, and a variant the instance excludes,
// whose payload no value has and which keeps the place the declaration's
// order gives it in the layout (docs/spec/90-backend.md section 5c).
func (tc *TypeChecker) payloadArgumentPlaces(declaration *object.ADTType, variant *object.ADTVariantDef, args []Type) []int {
	if declaration == nil || variant == nil || len(args) != len(declaration.TypeParams) {
		return nil
	}
	if variant.ResultName != "" && variant.ResultName != declaration.Name {
		return nil
	}
	places := ResultArgumentPlaces(declaration.TypeParams, variant.ResultIndices)
	if places == nil {
		return nil
	}
	reachable := false
	tc.inPackageScope(func() {
		_, _, reachable = tc.variantIndexBindings(declaration, variant, args)
	})
	if !reachable {
		return nil
	}
	return places
}

// payloadArguments returns args as the payload of variant takes them
// (payloadArgumentPlaces), and reports whether that is another order than
// the declaration's.
func (tc *TypeChecker) payloadArguments(declaration *object.ADTType, variant *object.ADTVariantDef, args []Type) ([]Type, bool) {
	places := tc.payloadArgumentPlaces(declaration, variant, args)
	if places == nil {
		return args, false
	}
	moved := make([]Type, len(args))
	for i, place := range places {
		moved[i] = args[place]
	}
	return moved, true
}

// payloadBindings binds the parameters of declaration for the payload of
// variant in the instance at args: each to the argument the payload takes
// for it (payloadArguments). It is what a reader of the payload
// substitutes: the walks that look for a resource in a payload, with the
// layout, look in the payload a value of the instance holds.
func (tc *TypeChecker) payloadBindings(declaration *object.ADTType, variant *object.ADTVariantDef, args []Type) map[string]Type {
	taken, _ := tc.payloadArguments(declaration, variant, args)
	bindings := make(map[string]Type, len(declaration.TypeParams))
	for i, parameter := range declaration.TypeParams {
		if i < len(taken) {
			bindings[parameter] = taken[i]
		}
	}
	return bindings
}

// MovedPayloadArguments returns the arguments of the instance inst in the
// order the payload of its variant takes them, and reports whether that
// order is another than the declaration's. A stage that writes the
// payload of a variant down for an instance substitutes these for the
// declaration's parameters (docs/spec/90-backend.md section 5c): the
// declaration a backend lays out and a decider quantifies over, the
// layout model, the Lean extraction.
//
// It reports false, and the stage substitutes the instance's arguments
// as they stand, for a variant whose result names each parameter at its
// own place and for a variant the instance excludes
// (ast.ADTVariant.Excluded).
func (tc *TypeChecker) MovedPayloadArguments(inst Instantiation, variant string) ([]string, bool) {
	if tc == nil {
		return nil, false
	}
	declaration := tc.adtTypes[inst.ADT]
	if declaration == nil || len(inst.Args) != len(declaration.TypeParams) {
		return nil, false
	}
	candidate, found := tc.findADTVariant(inst.ADT, variant)
	if !found {
		return nil, false
	}
	if candidate.ResultName != "" && candidate.ResultName != declaration.Name {
		return nil, false
	}
	places := ResultArgumentPlaces(declaration.TypeParams, candidate.ResultIndices)
	if places == nil || tc.VariantExcluded(inst.MangledName(), variant) {
		return nil, false
	}
	moved := make([]string, len(inst.Args))
	for i, place := range places {
		moved[i] = inst.Args[place]
	}
	return moved, true
}

// MovedPayloadArgumentSyntax is MovedPayloadArguments for an instance
// written as an application: the declaration's name and the arguments as
// type expressions. A stage that places a type from its syntax, with no
// record of the instance (the layouts of an API snapshot), asks it. The
// arguments are resolved as the package writes them, and an application
// the checker cannot resolve keeps the declaration's order.
func (tc *TypeChecker) MovedPayloadArgumentSyntax(adt, variant string, args []ast.Expression) ([]ast.Expression, bool) {
	if tc == nil {
		return nil, false
	}
	declaration := tc.adtTypes[adt]
	if declaration == nil || len(args) != len(declaration.TypeParams) {
		return nil, false
	}
	candidate, found := tc.findADTVariant(adt, variant)
	if !found {
		return nil, false
	}
	if candidate.ResultName != "" && candidate.ResultName != declaration.Name {
		return nil, false
	}
	if ResultArgumentPlaces(declaration.TypeParams, candidate.ResultIndices) == nil {
		return nil, false
	}
	before := len(tc.Diagnostics())
	types := make([]Type, 0, len(args))
	for _, arg := range args {
		resolved := tc.resolveInPackageScope(arg)
		if resolved == nil || len(tc.Diagnostics()) != before {
			return nil, false
		}
		types = append(types, resolved)
	}
	places := tc.payloadArgumentPlaces(declaration, candidate, types)
	if places == nil {
		return nil, false
	}
	moved := make([]ast.Expression, len(args))
	for i, place := range places {
		moved[i] = args[place]
	}
	return moved, true
}
