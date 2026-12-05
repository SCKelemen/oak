package typechecker

// What a check of a program another check has changed is told
// (docs/spec/90-backend.md section 16a).
//
// CheckProgram changes the program it is handed. It takes declarations out
// of it and respells nodes of it, so that every stage behind it reads a
// program without templates, and it keeps what the tree no longer says in
// tables of its own:
//
//   - a generic refinement leaves the program for its instances
//     (refinement_templates.go), and an application of it to a parameter
//     of a generic record stays in the record's field, `slot: Under[M]`,
//     to be read when the record is instantiated;
//   - `size_of[T]()`, `align_of[T]()` and `offset_of[T](f)` are respelled
//     without the type, which is kept by the position of the call
//     (layout_builtins.go);
//   - `view_as[T](x)` and `span_as[T](x)` are respelled without the type,
//     which is kept by the position of the call (checkReinterpretCast);
//   - an instance is named by a symbol the checker chose (mono.go), and
//     the tree names instances by those symbols.
//
// The tree it leaves is therefore no program of the language: nothing in
// it declares `Under`, and `view_as(x)` without its type is refused where
// a program writes it. A build checks that tree again, with another
// checker, after a rewrite (compiler/compilation.go). That checker read
// the tree with the layout queries and the symbols and without the other
// two: it had no declaration for the `Under[41]` of an instance of the
// record and no type for `view_as(x)`, and refused, as the compiler's own
// failure, a program `oak vet` accepts.
//
// AdoptCheckedProgram is the one place that says what such a check is
// told, and every check of a tree another check has changed calls it. A
// check that takes something more out of the program, or respells one more
// node so that it no longer says what it said, keeps what it took in a
// table and hands the table on here.
//
// What is handed on is what the first check read in the program, not what
// it concluded: the second check instantiates the record, holds the
// application to the refinement's parameters and types the reinterpreted
// view itself, under the type the program wrote.
//
// The first check also writes into the tree what no program can write, and
// a check of that tree reads each as the first read the program. An
// untyped list literal carries the type its position gave it, for a span
// a form the syntax does not have (checkArrayLiteral). An instance is
// named by its symbol where a literal of a generic record stood, and the
// copy a build checks holds each instance written out as a declaration
// under that symbol (writtenOutInstance). An instance of a generic
// refinement that was made for a record's field is declared at the end
// of the tree, below the types that name it (declareWhereNamed).

import (
	"maps"

	"github.com/SCKelemen/oak/ast"
)

// AdoptCheckedProgram tells tc, which is about to check a copy of the
// program that first has checked and changed, what first took out of that
// program: the types of its layout queries, the symbols of its instances,
// its generic refinements, and the types of its reinterpreted views.
func (tc *TypeChecker) AdoptCheckedProgram(first *TypeChecker) {
	if first == nil {
		return
	}
	tc.AdoptLayoutQueries(first)
	tc.AdoptSpecializationNames(first)
	tc.adoptRefinementTemplates(first)
	tc.adoptReinterpretations(first)
}

// adoptRefinementTemplates hands on the generic refinements another check
// took out of the program, and which instances it made of them: their
// declarations are statements of the tree it left. The set is a copy, so
// that what this check adds to it, an instance the other did not make, is
// its own.
func (tc *TypeChecker) adoptRefinementTemplates(first *TypeChecker) {
	set := first.refinementTemplateSet
	if set == nil {
		return
	}
	tc.refinementTemplateSet = &refinementTemplateSet{
		templates: maps.Clone(set.templates),
		instances: map[string][]*ast.ADTType{},
		seen:      maps.Clone(set.seen),
		// The walk that replaces applications by their instances was the
		// other check's. An application met from here on is one that walk
		// left for the instantiation of a record, and is specialized
		// where it is met (refinementTemplateApplication).
		live: true,
		// The instances are declared by statements of the tree, which
		// the check finds when it reads the program
		// (specializeRefinementTemplates), and declares where a type
		// names one above its statement (declareWhereNamed).
		handedOn:     true,
		declarations: map[string]*ast.ADTType{},
		named:        map[string]bool{},
	}
}

// adoptReinterpretations hands on the types of the reinterpreted views
// another check respelled, by the position of each call.
func (tc *TypeChecker) adoptReinterpretations(first *TypeChecker) {
	if len(first.reinterpretFactors) == 0 {
		return
	}
	if tc.reinterpretFactors == nil {
		tc.reinterpretFactors = make(map[tokenKey]Reinterpretation, len(first.reinterpretFactors))
	}
	maps.Copy(tc.reinterpretFactors, first.reinterpretFactors)
}

// writtenOutInstance reports a declared sum that is an instance of
// another declared sum. No program declares one: an instance is made by
// the checker and is no declaration. The copy a build checks again holds
// each instance the first check made, written out as a declaration under
// its symbol, beside the declaration it is an instance of
// (compiler/optimize.go, addPostSpecializationValidationTypes), so that a
// name the first check wrote into the tree finds its type. A reading that
// asks which sum declares a variant does not count such a declaration: the
// variant is the one of the declaration it is an instance of, as it was
// in the first check. Counted, a constructor written without its type,
// `x := .Int(5)` over `Int: i64 => Expr[i64]`, named a variant of three
// sums and was refused as ambiguous.
func (tc *TypeChecker) writtenOutInstance(name string) bool {
	instance, named := tc.specializationNames[name]
	if !named || instance.ADT == name {
		return false
	}
	_, declared := tc.adtTypes[instance.ADT]
	return declared
}
