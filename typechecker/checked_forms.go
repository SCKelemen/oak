package typechecker

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/object"
)

// The result of a checked form (docs/spec/20-types.md sections 11.1,
// 11.1a and 11.3.4).
//
// `u8_checked_u32(x)`, `u8_checked_add(a, b)` and `u8_checked_f64(x)` give
// `Result[u8, Overflow]`: `Ok` of the value when it is in range, and
// `Err(Overflow)` when it is not. The types are the ones the program calls
// Result and Overflow, which `import(std)` declares, and no call of the
// program makes the value: each lane makes it itself. They chose the
// variants each in its own way. The interpreter took the first variant of
// Result for success and the second for failure, the C backend the variant
// that holds the target and the one that holds Overflow, the Wasm and
// native lanes the ones named Ok and Err. A program that declared
// `Result[T, E]: type = Err: E | Ok: T` was built to say Ok where both
// provers said Err, and decided a false theorem.
//
// The rule is by name, in the Result the checker resolved: a checked form
// is the variant `Ok` of that Result or its variant `Err`, which holds the
// variant `Overflow` of Overflow, on every lane. So the checker refuses a
// checked form when the names are not there to resolve, and a lane that
// reaches one has them.

// checkedFormType is the type of the checked form at call, named form,
// whose value in range is a target: Result[target, Overflow]. It reports
// the form, and returns nil, when the program's Result or Overflow lacks
// what the form is made of.
func (tc *TypeChecker) checkedFormType(call ast.Node, form string, target *PrimitiveType) Type {
	site, own := tc.checkedFormSite(call)
	if lacks := tc.checkedResultLacks(site != ""); lacks != "" {
		d := tc.addTypeDiagnostic(call, CodeCheckedResult, fmt.Sprintf("[type error] %s gives Result[%s, Overflow], `Ok` of a value in range and `Err(Overflow)` of one that is not, and %s",
			form, target.Name, lacks))
		d.AddNote("a checked form is made of the variants `Ok` and `Err` of the type the program calls Result and of the variant `Overflow` of the type it calls Overflow, found by name on every lane (docs/spec/20-types.md section 11.1)")
		if len(own) != 0 {
			is := "is"
			if len(own) > 1 {
				is = "are"
			}
			d.AddNote(fmt.Sprintf("package %s has a type %s of its own, which %s not what a checked form gives: in every package the form gives the Result and the Overflow of the root package or of the library (docs/spec/20-types.md section 11.1)",
				site, strings.Join(own, " and a type "), is))
		}
		d.AddHelp("`import(std)` declares both; a program that declares them writes `Result[T, E]: type = Ok: T | Err: E` and `Overflow: type = | Overflow`")
		return nil
	}
	overflow := &ADTType{Name: "Overflow"}
	// The backend monomorphizes this instantiation like any other
	// (typechecker/mono.go).
	tc.recordADTInstantiation("Result", []Type{target, overflow})
	return &GenericType{Name: "Result", TypeArgs: []Type{target, overflow}}
}

// checkedResultLacks says what the types the program calls Result and
// Overflow lack for a checked form, or "" when they have it: Result is a
// sum type of two type parameters whose variant `Ok` holds the first and
// whose variant `Err` holds the second, and Overflow a sum type with a
// variant `Overflow` that holds nothing. Other variants beside them take
// nothing away. Whether a program may declare the two names at all is not
// settled, and is not decided here.
//
// The two types are the ones the checker's one scope has under the names:
// in a program of packages, the root package's or the library's. inPackage
// says the form stands in another package, where "this program declares
// none" would be said of a package that may declare one of its own
// (checkedFormSite).
func (tc *TypeChecker) checkedResultLacks(inPackage bool) string {
	none := func(name string) string {
		if inPackage {
			return "neither the root package nor the library declares a sum type " + name
		}
		return "this program declares no sum type " + name
	}
	result, declared := tc.adtTypes["Result"]
	switch {
	case !declared:
		return none("Result")
	case len(result.TypeParams) != 2:
		return fmt.Sprintf("the type this program calls Result takes %s, not the two of Result[T, E]", countOf(len(result.TypeParams), "type parameter"))
	}
	for i, name := range []string{"Ok", "Err"} {
		variant := variantNamed(result, name)
		switch {
		case variant == nil:
			return fmt.Sprintf("the type this program calls Result has no variant %s: it declares %s", name, variantNames(result))
		case variant.Payload != result.TypeParams[i]:
			holds := "holds nothing"
			if variant.Payload != "" {
				holds = "holds " + variant.Payload
			}
			return fmt.Sprintf("the variant %s of the type this program calls Result %s, not the %s type parameter, %s", name, holds, []string{"first", "second"}[i], result.TypeParams[i])
		}
	}
	overflow, declared := tc.adtTypes["Overflow"]
	switch {
	case !declared:
		return none("Overflow")
	case len(overflow.TypeParams) != 0:
		return fmt.Sprintf("the type this program calls Overflow takes %s", countOf(len(overflow.TypeParams), "type parameter"))
	}
	variant := variantNamed(overflow, "Overflow")
	switch {
	case variant == nil:
		return fmt.Sprintf("the type this program calls Overflow has no variant Overflow: it declares %s", variantNames(overflow))
	case variant.Payload != "" && !(len(overflow.Variants) == 1 && variant.Payload == "Overflow"):
		// `Overflow: type = Overflow` is one variant that names its own
		// type, a spelling the checker lets through
		// (isUnitSingletonVariant) and the interpreter runs.
		return fmt.Sprintf("the variant Overflow of the type this program calls Overflow holds %s, and `Err(Overflow)` has nothing to give it", variant.Payload)
	}
	return ""
}

// checkedFormSite is the package a checked form stands in when that is a
// package of the program other than the root, or "", and the names among
// Result and Overflow that the package binds to a sum type of its own, by
// a declaration or an import.
//
// The checker has one scope, in which a member of another package has an
// internal name (compiler/modules.go), so the Result of a checked form is
// the root package's or the library's wherever the form stands, as it was.
// Whether a form in a package that declares a Result of its own should
// give that one belongs to the open question of who may declare the two
// names; until it is settled the form means what it meant, and its
// refusal says which type it looked for.
func (tc *TypeChecker) checkedFormSite(call ast.Node) (site string, own []string) {
	site, _ = diagnostic.NodeOrigin(call)
	renames, elaborated := tc.packageRenames[site]
	if !elaborated || site == tc.rootPackage {
		return "", nil
	}
	for _, name := range []string{"Result", "Overflow"} {
		if internal, bound := renames[name]; bound {
			if _, isSum := tc.adtTypes[internal]; isSum {
				own = append(own, name)
			}
		}
	}
	return site, own
}

// variantNamed is the variant of a sum type declared under name, or nil.
func variantNamed(sum *object.ADTType, name string) *object.ADTVariantDef {
	for _, variant := range sum.Variants {
		if variant != nil && variant.Name == name {
			return variant
		}
	}
	return nil
}

// variantNames lists the variants a sum type declares, as a sentence
// names them.
func variantNames(sum *object.ADTType) string {
	names := make([]string, 0, len(sum.Variants))
	for _, variant := range sum.Variants {
		if variant != nil {
			names = append(names, variant.Name)
		}
	}
	switch len(names) {
	case 0:
		return "none"
	case 1:
		return names[0]
	}
	return strings.Join(names[:len(names)-1], ", ") + " and " + names[len(names)-1]
}
