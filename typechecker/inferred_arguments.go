package typechecker

// Type parameters that nothing determines (docs/spec/90-backend.md section
// 5b, OAK-T1005).
//
// A constructor of a generic sum type takes its instantiation from the type
// its position expects (docs/spec/30-adts-patterns.md section 2). Where no
// position expects one, `x := Option.None`, the checker types the value as
// the declaration alone: `Option`, with nothing given for T. The
// interpreter holds declarations and builds the value (section 1a), so
// `oak prove` decides theorems that use it and the REPL evaluates it. The C
// backend emits one tagged union for each instantiation and none for the
// template, so the binding reached the C compiler as the undeclared
// `oak_Option`.
//
// The restriction is the compiled lanes', like those of value_types.go: a
// compilation held to the code generator refuses the value where its type
// is accepted without a position that gives one, and a check that
// generates nothing keeps it. What the language says of the value is not
// settled. It may come to require the annotation for every command, or to
// let a later use instantiate the binding; the checker does neither today
// (`y: Option[u8] = x` is a mismatch).
//
// requireDeterminedArguments is the one judgment. Three positions accept an
// inferred type and call it: an inferred binding, local or global
// (checkVariableDeclaration), which is where an array literal, a record
// literal's field, the result of a function literal and a conditional's
// arms end when nothing types them; the value a match inspects
// (checkMatchExpressionContext); and an expression evaluated for nothing
// (checkExpressionContext in statement position). Every other position has
// a type of its own and hands it to the constructor: an annotated binding,
// a parameter, a result, a field, an element, an assignment.

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
)

// inferredArgumentState is what the judgment keeps.
type inferredArgumentState struct {
	// reported holds the types already diagnosed. A constructor that takes
	// no instantiation makes one ADTType, which every later use of the
	// value carries unchanged (a copy `y := x`, an element `a[0]`, the
	// scrutinee `x ? ...`), so the value is reported once, where it was
	// first accepted.
	reported map[*ADTType]bool
}

// undeterminedSum returns the first generic sum type that typ names without
// its arguments, and nil when every sum type in typ is an instance or
// declares no parameters.
func (tc *TypeChecker) undeterminedSum(typ Type) *ADTType {
	switch t := typ.(type) {
	case *ADTType:
		if t != nil && len(tc.undeterminedParameters(t.Name)) > 0 {
			return t
		}
	case *ArrayType:
		if t != nil {
			return tc.undeterminedSum(t.ElementType)
		}
	case *FunctionType:
		if t == nil {
			return nil
		}
		for _, parameter := range t.Parameters {
			if found := tc.undeterminedSum(parameter); found != nil {
				return found
			}
		}
		return tc.undeterminedSum(t.ReturnType)
	case *GenericType:
		if t == nil {
			return nil
		}
		for _, argument := range t.TypeArgs {
			if found := tc.undeterminedSum(argument); found != nil {
				return found
			}
		}
	case *RecordType:
		// A declared record's fields were written with their types. A
		// shape that a literal made takes each field's type from its
		// value.
		if t == nil || t.Name != "" {
			return nil
		}
		for _, name := range t.orderedFieldNames() {
			if found := tc.undeterminedSum(t.Fields[name]); found != nil {
				return found
			}
		}
	}
	return nil
}

// undeterminedParameters returns the parameters that the sum type called
// name declares, when a value typed by that name alone leaves them
// undetermined. It is empty for a sum type without parameters, for the
// symbol of an instance, for the abstract type of a sealed import (which
// shares its underlying declaration under another name, modules.go), and
// for a sum type with a const parameter: the compiled lanes refuse that
// declaration itself, and no annotation could give the parameter
// (checkConstParameterOfSum).
func (tc *TypeChecker) undeterminedParameters(name string) []string {
	declaration := tc.adtTypes[name]
	if declaration == nil || declaration.Name != name || len(declaration.TypeParams) == 0 {
		return nil
	}
	if tc.typeArguments.constParameterSums[name] != nil {
		return nil
	}
	return declaration.TypeParams
}

// requireDeterminedArguments reports the type the checker inferred for the
// value at node when it names a generic sum type without its arguments, on
// a compilation held to the code generator. subject names the position as
// the checker's other messages do ("variable x"); binding is the
// declaration the type was inferred for, nil at the other positions. The
// value keeps the type the language gives it, so the restriction is the
// only error it causes.
func (tc *TypeChecker) requireDeterminedArguments(node ast.Node, subject string, typ Type, binding *ast.VariableDeclaration) {
	if node == nil || typ == nil || !tc.CompiledLaneChecks() {
		return
	}
	sum := tc.undeterminedSum(typ)
	if sum == nil || tc.inferredArguments.reported[sum] {
		return
	}
	if tc.inferredArguments.reported == nil {
		tc.inferredArguments.reported = make(map[*ADTType]bool)
	}
	tc.inferredArguments.reported[sum] = true

	parameters := tc.undeterminedParameters(sum.Name)
	which := "type parameter " + parameters[0]
	verb := "is"
	if len(parameters) > 1 {
		which = "type parameters " + strings.Join(parameters[:len(parameters)-1], ", ") + " and " + parameters[len(parameters)-1]
		verb = "are"
	}
	inferred := ""
	if written := typ.String(); written != sum.Name {
		inferred = " (the inferred type is " + written + ")"
	}
	title := fmt.Sprintf("%s: %s of %s %s not determined%s: no position gives the constructor a type to take an argument from, and a compiled lane lays out one tagged union for each instantiation (docs/spec/90-backend.md section 5b)",
		subject, which, sum.Name, verb, inferred)
	d := diagnostic.NewDiagnosticFromNodeWithCode(node, "typechecker", CodeUndeterminedTypeParameter, title)
	// One position is reported once: the checker reads a function's body
	// again for each specialization of a template.
	for _, earlier := range tc.Diagnostics() {
		if earlier.Code == CodeUndeterminedTypeParameter && earlier.Range == d.Range && earlier.Title == d.Title {
			return
		}
	}
	d.AddHelp(determinedArgumentHelp(sum.Name, parameters, typ, binding))
	tc.noteCompiledLaneRefusal(d)
	tc.diagnostics.AddDiagnostic(d)
}

// determinedArgumentHelp says how the argument is given: by the type of the
// position, which a binding writes as its annotation. The example
// instantiates every parameter with u8, and says so.
func determinedArgumentHelp(sum string, parameters []string, typ Type, binding *ast.VariableDeclaration) string {
	arguments := make([]string, len(parameters))
	for i := range arguments {
		arguments[i] = "u8"
	}
	instance := sum + "[" + strings.Join(arguments, ", ") + "]"
	stands := "u8 stands for the type you mean"
	if binding == nil || binding.Name == nil {
		return fmt.Sprintf("give the value a position that has a type: bind it with an annotation, `x: %s = ...`, or pass it where a parameter of that type takes it (%s)", instance, stands)
	}
	name := binding.Name.Value
	if name == "_" {
		name = "x"
	}
	annotation, value := "", "..."
	switch t := typ.(type) {
	case *ADTType:
		annotation = instance
		if variant, payload, isConstructor := constructorSyntax(binding.Value); isConstructor {
			value = "." + variant
			if payload {
				value += "(...)"
			}
		}
	case *ArrayType:
		element, isSum := t.ElementType.(*ADTType)
		literal, isLiteral := binding.Value.(*ast.ArrayLiteral)
		if isSum && element.Name == sum && isLiteral && len(literal.Elements) > 0 {
			annotation, value = fmt.Sprintf("[%d]%s", len(literal.Elements), instance), "[...]"
		}
	}
	if annotation == "" {
		return fmt.Sprintf("write the type on the binding, with %s named by its instance: `%s` in place of `%s` (%s)", sum, instance, sum, stands)
	}
	return fmt.Sprintf("write the type on the binding: `%s: %s = %s` (%s)", name, annotation, value, stands)
}

// constructorSyntax reads the variant a constructor names, and whether it
// has a payload, from either spelling: the shorthand `.None`, which is also
// what a compilation makes of the qualified form before it checks
// (compiler/variants.go), and the qualified `Option.None` and
// `Tagged.V(7)` as the parser leaves them.
func constructorSyntax(value ast.Expression) (variant string, payload, ok bool) {
	qualified := func(expr ast.Expression) (string, bool) {
		access, isAccess := expr.(*ast.IndexExpression)
		if !isAccess || !access.Dot {
			return "", false
		}
		if _, isType := access.Left.(*ast.Identifier); !isType {
			return "", false
		}
		name, isName := access.Index.(*ast.Identifier)
		if !isName {
			return "", false
		}
		return name.Value, true
	}
	switch e := value.(type) {
	case *ast.VariantExpression:
		if e.Variant != nil {
			return e.Variant.Value, e.Payload != nil, true
		}
	case *ast.IndexExpression:
		if name, isQualified := qualified(e); isQualified {
			return name, false, true
		}
	case *ast.InvocationExpression:
		if name, isQualified := qualified(e.Function); isQualified && len(e.Arguments) == 1 {
			return name, true, true
		}
	}
	return "", false, false
}
