package typechecker

// Instances of indexed sum types (docs/spec/30-adts-patterns.md section 9,
// docs/spec/90-backend.md section 5c).
//
// A constructor of an indexed sum type states its result:
//
//	Expr[T]: type =
//	  | Int: i64   => Expr[i64]
//	  | Flag: Bool => Expr[Bool]
//	  | Id: T      => Expr[T]
//
// and a variant whose result does not unify with an instance is no value
// of it: no Expr[i64] is a Flag. One judgment decides that,
// variantIndexBindings (gadt.go). A construction asks it (OAK-T0302), and
// so do the coverage of a match and the reachability of an arm
// (OAK-T0203). This file asks it three more times, so that what the
// checker knows holds behind it too:
//
//   - VariantExcluded gives the answer for a recorded instance to the
//     stages that are handed the instance's declaration. They write it on
//     the declaration (ast.ADTVariant.Excluded) and read it there. The
//     variant keeps its place, its tag and its payload.
//   - zeroExcludedVariant refuses storage declared without a value whose
//     zero value would be an excluded variant: such storage holds the
//     first variant (section 2 of the chapter), and no constructor made
//     it. Without the refusal the answer above would be false of a value
//     the program can make.
//   - checkIndexedPayloads refuses, for the compiled lanes, an instance
//     that would lay a variant out with another payload type than the
//     one the checker gives its constructions and its arms.

import (
	"fmt"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/object"
)

// CodeZeroExcludedVariant reports storage declared without a value whose
// zero value is a variant its type excludes.
const CodeZeroExcludedVariant = "OAK-T0303"

// CodeIndexedPayloadLayout reports an instance of an indexed sum type
// that a compiled lane would lay out with another payload type than the
// checker gives the variant.
const CodeIndexedPayloadLayout = "OAK-T0304"

// indexedInstances is what the checker keeps about the instances of
// indexed sum types.
type indexedInstances struct {
	// declarations names the sum types that have a constructor with a
	// stated result. It is collected before any type is resolved, so an
	// instance named ahead of its declaration is noted like any other.
	declarations map[string]bool
	// arguments holds, by the symbol of a recorded instance of one of
	// those, each distinct list of arguments the program named the
	// instance with. One symbol has one list wherever the arguments are
	// named types; the lists are kept apart so that a variant is excluded
	// only when every one of them excludes it.
	arguments map[string][][]Type
	// written is the first type application the program wrote for a
	// symbol, which is where a refusal of the instance is reported.
	written map[string]ast.Expression
	// excluded caches VariantExcluded by symbol and variant. A list
	// noted later drops the symbol's entry.
	excluded map[string]map[string]bool
}

// collectIndexedDeclarations notes the sum types of the program whose
// constructors state a result (CheckProgram).
func (tc *TypeChecker) collectIndexedDeclarations(program *ast.Program) {
	for _, statement := range program.Statements {
		declaration, isADT := statement.(*ast.ADTType)
		if !isADT || declaration.Name == nil || len(declaration.TypeParams) == 0 {
			continue
		}
		for _, variant := range declaration.Variants {
			if variant != nil && variant.Result != nil {
				if tc.indexed.declarations == nil {
					tc.indexed.declarations = make(map[string]bool)
				}
				tc.indexed.declarations[declaration.Name.Value] = true
				break
			}
		}
	}
}

// noteIndexedInstance keeps the arguments a recorded instance of an
// indexed sum type was named with (adtInstantiationName).
func (tc *TypeChecker) noteIndexedInstance(name, symbol string, args []Type) {
	if !tc.indexed.declarations[name] {
		return
	}
	for _, known := range tc.indexed.arguments[symbol] {
		if typeListsEqual(known, args) {
			return
		}
	}
	if tc.indexed.arguments == nil {
		tc.indexed.arguments = make(map[string][][]Type)
	}
	tc.indexed.arguments[symbol] = append(tc.indexed.arguments[symbol], append([]Type(nil), args...))
	delete(tc.indexed.excluded, symbol)
}

// noteWrittenInstance keeps the first application the program wrote for
// an instance of an indexed sum type (parseGenericTypeApplication).
func (tc *TypeChecker) noteWrittenInstance(name, symbol string, expr ast.Expression) {
	if !tc.indexed.declarations[name] || expr == nil {
		return
	}
	if _, known := tc.indexed.written[symbol]; known {
		return
	}
	if tok, positioned := ast.ExpressionToken(expr); !positioned || tok.Line <= 0 {
		return
	}
	if tc.indexed.written == nil {
		tc.indexed.written = make(map[string]ast.Expression)
	}
	tc.indexed.written[symbol] = expr
}

// inPackageScope runs a judgment about an instance where its declaration
// stands: with the package's names and no type parameter of the code that
// names the instance in scope (resolveInPackageScope).
func (tc *TypeChecker) inPackageScope(judge func()) {
	env := tc.env
	if tc.globalEnv != nil {
		tc.env = tc.globalEnv
	}
	parameters := tc.sums.parameters
	tc.sums.parameters = nil
	defer func() { tc.env, tc.sums.parameters = env, parameters }()
	judge()
}

// VariantExcluded reports whether no value of the instance recorded under
// symbol can be the variant: whether its result does not unify with the
// instance (docs/spec/30-adts-patterns.md section 9). The judgment is the
// one that refuses the construction (OAK-T0302) and does not ask a match
// for the arm, variantIndexBindings, so the three cannot disagree.
//
// It is false for everything the checker has not decided: a symbol that
// is no recorded instance, an instance of a sum type that is not indexed,
// a variant the declaration does not have. A reader that leaves an
// excluded variant out of the values a type has must never leave out one
// the type has, so "not known" reads as "can be that variant".
func (tc *TypeChecker) VariantExcluded(symbol, variant string) bool {
	lists := tc.indexed.arguments[symbol]
	if len(lists) == 0 || !tc.adtInstantiations[symbol] {
		return false
	}
	if answers, cached := tc.indexed.excluded[symbol]; cached {
		return answers[variant]
	}
	declaration := tc.adtTypes[tc.specializationNames[symbol].ADT]
	answers := make(map[string]bool)
	if declaration != nil {
		tc.inPackageScope(func() {
			for _, candidate := range declaration.Variants {
				excluded := true
				for _, args := range lists {
					if _, _, reachable := tc.variantIndexBindings(declaration, candidate, args); reachable {
						excluded = false
						break
					}
				}
				if excluded {
					answers[candidate.Name] = true
				}
			}
		})
	}
	if tc.indexed.excluded == nil {
		tc.indexed.excluded = make(map[string]map[string]bool)
	}
	tc.indexed.excluded[symbol] = answers
	return answers[variant]
}

// VariantPayload is the type the checker gives the payload of a variant
// of the instance recorded under symbol, in a construction and in an arm:
// the declared payload under the equations of the variant's result
// (docs/spec/30-adts-patterns.md section 9). It reports false for a
// symbol that is no recorded instance of an indexed sum type, for a
// variant the instance excludes or the declaration lacks, and for a
// variant without a payload.
//
// For a program the compiled lanes accept it is the type the instance's
// declaration lays the variant out with (checkIndexedPayloads).
func (tc *TypeChecker) VariantPayload(symbol, variant string) (Type, bool) {
	lists := tc.indexed.arguments[symbol]
	if len(lists) == 0 || !tc.adtInstantiations[symbol] {
		return nil, false
	}
	name := tc.specializationNames[symbol].ADT
	declaration := tc.adtTypes[name]
	candidate, found := tc.findADTVariant(name, variant)
	if declaration == nil || !found || candidate.Payload == "" {
		return nil, false
	}
	var payload Type
	tc.inPackageScope(func() {
		if bindings, _, reachable := tc.variantIndexBindings(declaration, candidate, lists[0]); reachable {
			payload = tc.instantiatedVariantPayload(name, candidate, bindings)
		}
	})
	return payload, payload != nil
}

// excludedZero is an instance of an indexed sum type inside a zero value
// whose first variant the instance excludes.
type excludedZero struct {
	// path leads from the binding to the instance, as the refinement's
	// walk writes it: a field, the elements of an array, the payload of a
	// first variant.
	path     string
	instance Type
	sum      string
	variant  *object.ADTVariantDef
}

// zeroExcludedVariant finds, in the value that storage of type typ holds
// when it is declared without one, an instance of an indexed sum type
// whose first variant the instance excludes. Such storage holds a sum
// type's first variant with a zero payload
// (docs/spec/30-adts-patterns.md section 2), so the value would be a
// variant that no construction of the instance is allowed to make.
//
// The walk is over the storage the declaration constructs, as
// zeroOutsideRefinement's is: every field of a record, the elements of a
// nonempty owned array, and for a sum the payload of its first variant.
// A view or a span constructs no element. Nil when the zero value holds
// no such instance.
func (tc *TypeChecker) zeroExcludedVariant(typ Type) *excludedZero {
	if len(tc.indexed.declarations) == 0 {
		return nil
	}
	var visit func(typ Type, path string, depth int) *excludedZero
	visit = func(typ Type, path string, depth int) *excludedZero {
		if typ == nil || depth > maxRecursiveTypeCheckDepth {
			return nil
		}
		switch t := typ.(type) {
		case *RecordType:
			for _, name := range t.orderedFieldNames() {
				if found := visit(t.Fields[name], path+"."+name, depth+1); found != nil {
					return found
				}
			}
			return nil
		case *ArrayType:
			if !t.IsSlice && !t.IsSpan && t.Length != 0 {
				return visit(t.ElementType, path+"[]", depth+1)
			}
			return nil
		case *UnionType:
			for _, member := range t.Types {
				if found := visit(member, path, depth+1); found != nil {
					return found
				}
			}
			return nil
		case *IntersectionType:
			for _, member := range t.Types {
				if found := visit(member, path, depth+1); found != nil {
					return found
				}
			}
			return nil
		}
		name, _, args, ok := adtInstantiation(typ)
		if !ok {
			return nil
		}
		// An instance of a record template is named by its symbol, and a
		// name declared after its use by the environment, as in
		// zeroOutsideRefinement.
		if record := tc.recordInstantiationCache[name]; record != nil {
			return visit(record, path, depth+1)
		}
		if resolved, exists := tc.env.GetType(name); exists && resolved != typ {
			if _, unresolved := resolved.(*ADTType); !unresolved {
				return visit(resolved, path, depth+1)
			}
		}
		declaration := tc.adtTypes[name]
		if declaration == nil || len(declaration.Variants) == 0 {
			return nil
		}
		first := declaration.Variants[0]
		bindings, _, reachable := tc.variantIndexBindings(declaration, first, args)
		if !reachable {
			// A sum type named without its arguments has no instance to
			// exclude anything (inferred_arguments.go).
			if tc.indexed.declarations[name] && len(args) == len(declaration.TypeParams) {
				return &excludedZero{path: path, instance: typ, sum: name, variant: first}
			}
			return nil
		}
		if first.Payload == "" {
			return nil
		}
		return visit(tc.instantiatedVariantPayload(name, first, bindings), path+"::"+first.Name, depth+1)
	}
	return visit(typ, "", 0)
}

// reportZeroExcludedVariant refuses the value-less declaration stmt of
// type typ, whose zero value holds found.
//
// A binding of the package is told another thing to write than a local
// is. It is static storage, whose initializer is a compile-time constant,
// and a variant of a sum type is none for the compiled lanes (OAK-T0501,
// docs/spec/60-effects-allocation.md section 10a): "write an initializer"
// would send the program from this refusal to that one, which sent it
// back with "a binding of a sum type is given its value in a function".
// Both say what is left, that the binding is declared in a function
// (adviseStaticInstance).
func (tc *TypeChecker) reportZeroExcludedVariant(stmt *ast.VariableDeclaration, typ Type, found *excludedZero) {
	instance := tc.SourceSpelling(found.instance)
	where := ""
	if found.path != "" {
		where = fmt.Sprintf(" (at %s%s)", stmt.Name.Value, found.path)
	}
	static := tc.env == tc.globalEnv
	write := "write an initializer"
	if static {
		write = "declare it in a function, with an initializer"
	}
	d := tc.addTypeDiagnostic(stmt.Name, CodeZeroExcludedVariant,
		fmt.Sprintf("variable %s: declared without a value, it would hold the variant %s of %s%s, and no value of %s is that variant; %s",
			stmt.Name.Value, found.variant.Name, instance, where, instance, write))
	d.AddNote(fmt.Sprintf("storage declared without a value holds a sum type's first variant with a zero payload (docs/spec/30-adts-patterns.md section 2); %s.%s is declared to produce %s",
		found.sum, found.variant.Name, variantResultString(tc.adtTypes[found.sum], found.variant)))
	has := tc.includedVariants(found.sum, found.instance)
	if static {
		d.AddNote(fmt.Sprintf("a top-level binding is static storage, whose initializer is a compile-time constant, and a variant of a sum type is none (%s, docs/spec/60-effects-allocation.md section 10a): the compiled lanes have no declaration of a top-level binding of this type; a command that generates no code runs an initializer when it loads the program",
			CodeGlobalInitializerNotConstant))
		with := ""
		if len(has) > 0 {
			with = fmt.Sprintf(", initialized with a variant %s has (%s)", instance, strings.Join(has, ", "))
		}
		d.AddHelp(fmt.Sprintf("declare %s in a function%s, or give the static storage a type whose first variant holds no %s",
			stmt.Name.Value, with, instance))
		return
	}
	if len(has) > 0 {
		d.AddHelp(fmt.Sprintf("initialize the storage with a variant %s has: %s", instance, strings.Join(has, ", ")))
	}
}

// staticInstanceWithoutZero returns, for the top-level binding decl, the
// instance of an indexed sum type that its storage would hold without a
// value and that excludes the variant held (zeroExcludedVariant), or nil.
// It reads the type the checked declaration has.
func (tc *TypeChecker) staticInstanceWithoutZero(decl *ast.VariableDeclaration) *excludedZero {
	if decl == nil || decl.Name == nil || len(tc.indexed.declarations) == 0 {
		return nil
	}
	return tc.zeroExcludedVariant(tc.env.CheckedDeclarationType(decl))
}

// adviseStaticInstance says, on the refusal d of the initializer of the
// top-level binding decl (OAK-T0501), what is left to write when the
// binding's type has no zero value (staticInstanceWithoutZero). The
// refusal's own advice is to give the binding its value in a function, at
// the top of main, and the binding without its initializer is refused in
// turn (OAK-T0303, docs/spec/30-adts-patterns.md section 9.2).
func (tc *TypeChecker) adviseStaticInstance(d *diagnostic.Diagnostic, decl *ast.VariableDeclaration, found *excludedZero) {
	instance := tc.SourceSpelling(found.instance)
	where := ""
	if found.path != "" {
		where = fmt.Sprintf(" (at %s%s)", decl.Name.Value, found.path)
	}
	d.AddNote(fmt.Sprintf("without the initializer %s would hold the variant %s of %s%s, and no value of %s is that variant (%s, docs/spec/30-adts-patterns.md section 9.2): the compiled lanes have no declaration of a top-level binding of this type",
		decl.Name.Value, found.variant.Name, instance, where, instance, CodeZeroExcludedVariant))
	d.AddHelp(fmt.Sprintf("declare %s in a function, with its initializer, or give the static storage a type whose first variant holds no %s",
		decl.Name.Value, instance))
}

// includedVariants spells the variants an instance has, as constructors.
func (tc *TypeChecker) includedVariants(sum string, instance Type) []string {
	declaration := tc.adtTypes[sum]
	if declaration == nil {
		return nil
	}
	var has []string
	for _, variant := range declaration.Variants {
		if tc.variantReachable(instance, sum, variant) {
			has = append(has, "."+variant.Name)
		}
	}
	return has
}

// checkIndexedPayloads refuses, for the compiled lanes, each recorded
// instance of an indexed sum type that has a variant with two payload
// types: the one the checker gives its constructions and its arms, the
// declared payload under the equations of the variant's result
// (docs/spec/30-adts-patterns.md section 9), and the one the instance is
// laid out with, the declared payload under the instance's arguments in
// the order the variant takes them (payload_arguments.go,
// docs/spec/90-backend.md section 5c).
//
// The order is read off the result, so the two are one type for every
// parameter the result binds, where the result names it at its own place
// and where it names it at another:
//
//	Rel[A, B]: type =
//	  | Both: B => Rel[A, B]
//	  | Swap: A => Rel[B, A]
//
// At Rel[u8, i64] the payload of Swap is an i64 by its result, and the
// instance is laid out with an i64. It was laid out with the u8 the
// arguments give in the declaration's order, and this check refused the
// instance.
//
// What is left is a payload that names a parameter its result does not
// bind (`Twice: B => Rel[A, A]`). The equations give that payload no type
// at an instance, so no construction of the variant is typed, and a
// compiled lane has nothing to lay it out with but the argument at the
// parameter's own place. The instance is refused for the compiled lanes;
// `oak prove` and a session keep the program (docs/spec/90-backend.md
// section 5b). A difference at a parameter the result does bind would be
// a defect of the compiler, and is reported as one type against another,
// as it was.
func (tc *TypeChecker) checkIndexedPayloads() {
	if !tc.CompiledLaneChecks() || len(tc.indexed.arguments) == 0 {
		return
	}
	symbols := make([]string, 0, len(tc.indexed.arguments))
	for symbol := range tc.indexed.arguments {
		if tc.adtInstantiations[symbol] {
			symbols = append(symbols, symbol)
		}
	}
	sort.Strings(symbols)
	for _, symbol := range symbols {
		name := tc.specializationNames[symbol].ADT
		declaration, template := tc.adtTypes[name], tc.sums.templates[name]
		if declaration == nil || template == nil {
			continue
		}
		for _, args := range tc.indexed.arguments[symbol] {
			if len(args) != len(declaration.TypeParams) {
				continue
			}
			reported := false
			tc.inPackageScope(func() {
				for _, variant := range declaration.Variants {
					if variant.Payload == "" {
						continue
					}
					bindings, _, reachable := tc.variantIndexBindings(declaration, variant, args)
					if !reachable {
						continue
					}
					taken, _ := tc.payloadArguments(declaration, variant, args)
					laidOut := make(map[string]Type, len(taken))
					for i, parameter := range declaration.TypeParams {
						laidOut[parameter] = taken[i]
					}
					byResult := tc.instantiatedVariantPayload(name, variant, bindings)
					byLayout := tc.instantiatedVariantPayload(name, variant, laidOut)
					// A payload neither reading gives a type is not one a
					// construction or an arm can use.
					if byResult == nil || byLayout == nil || latticeAtomIdentical(byResult, byLayout) {
						continue
					}
					unbound := ""
					for _, parameter := range declaration.TypeParams {
						if _, bound := bindings[parameter]; !bound && unbound == "" && typeSyntaxNames(variant.PayloadType, parameter) {
							unbound = parameter
						}
					}
					tc.reportIndexedPayload(symbol, template, variant, &GenericType{Name: name, TypeArgs: args}, byResult, byLayout, unbound)
					reported = true
					return
				}
			})
			if reported {
				break
			}
		}
	}
}

// typeSyntaxNames reports a type expression that names the identifier.
func typeSyntaxNames(expr ast.Expression, name string) bool {
	switch e := expr.(type) {
	case *ast.Identifier:
		return e.Value == name
	case *ast.IndexExpression:
		return typeSyntaxNames(e.Left, name) || typeSyntaxNames(e.Index, name)
	case *ast.InfixExpression:
		return typeSyntaxNames(e.Left, name) || typeSyntaxNames(e.Right, name)
	case *ast.FunctionTypeExpression:
		for _, parameter := range e.Parameters {
			if typeSyntaxNames(parameter, name) {
				return true
			}
		}
		return typeSyntaxNames(e.Return, name)
	}
	return false
}

// reportIndexedPayload reports one instance checkIndexedPayloads refuses,
// where the program first wrote it, or at the variant when no application
// of the program names it. unbound is the parameter of the payload that
// the variant's result does not bind, or "" for a difference that no
// declaration accounts for.
func (tc *TypeChecker) reportIndexedPayload(symbol string, template *ast.ADTType, variant *object.ADTVariantDef, instance Type, byResult, byLayout Type, unbound string) {
	var at ast.Node
	if written := tc.indexed.written[symbol]; written != nil {
		at = written
	} else {
		for _, declared := range template.Variants {
			if declared != nil && declared.Name != nil && declared.Name.Value == variant.Name {
				at = declared.Name
			}
		}
	}
	spelled := tc.SourceSpelling(instance)
	result := variantResultString(tc.adtTypes[template.Name.Value], variant)
	title := fmt.Sprintf("%s: the payload of %s is %s by its result %s and %s by the arguments of %s; a compiled lane lays out one payload for a variant (docs/spec/90-backend.md section 5b)",
		spelled, variant.Name, tc.SourceSpelling(byResult), result, tc.SourceSpelling(byLayout), spelled)
	d := diagnostic.NewDiagnosticFromNodeWithCode(at, "typechecker", CodeIndexedPayloadLayout, title)
	for _, earlier := range tc.Diagnostics() {
		if earlier.Code == CodeIndexedPayloadLayout && earlier.Title == d.Title {
			return
		}
	}
	if unbound != "" {
		d.AddNote(fmt.Sprintf("a construction and an arm of %s are typed by the equations of its result (docs/spec/30-adts-patterns.md section 9), and %s does not name %s: the payload has no type at an instance, and no construction of %s is typed. An instance is laid out with the payloads those equations give, and here they give none",
			variant.Name, result, unbound, variant.Name))
		d.AddHelp(fmt.Sprintf("name %s in the result of %s, or give the payload a type that names only parameters the result names", unbound, variant.Name))
	} else {
		d.AddNote(fmt.Sprintf("a construction and an arm of %s are typed by the equations of its result (docs/spec/30-adts-patterns.md section 9), and the instance is laid out with the payload they give (docs/spec/90-backend.md section 5c): the two differ here, which is a defect of the compiler", variant.Name))
	}
	tc.noteCompiledLaneRefusal(d)
	tc.diagnostics.AddDiagnostic(d)
}
