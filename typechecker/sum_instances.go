package typechecker

// Instances of generic sums (docs/spec/20-types.md §11.2,
// docs/spec/30-adts-patterns.md §1a).
//
// A generic sum is a template, as a generic record is: its payloads are
// type expressions over its parameters. The payload types of an instance
// are those expressions under the instance's arguments, substituted by the
// one substitution authority (SubstituteTypeAST, each argument spelled by
// argumentSpelling) and resolved again, exactly as the fields of a record
// instance are (instantiateRecordTemplate). A payload that applies another
// template to the parameters, at any depth (Wrap: Box[Pair[T, u8]]), is
// therefore that template's instance at the arguments, and it is recorded
// for the backends when the instance that holds it is.
//
// The declaration is not an instance. Its payloads are resolved once with
// the parameters standing for themselves, for the analyses that reason
// about every instance at once, and an application that mentions a
// parameter there is never recorded: the review found `oak_T Put;` in the
// emitted C, the instance Box[T] of a declaration Wrap: Box[T]
// (adt-patterns-records F5).

import (
	"fmt"
	"sort"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
)

// maxInstanceNesting bounds the instances of one template that are being
// instantiated one inside another. A template that applies itself to a
// larger argument behind a view (Grow[T] = More: []Grow[Box[T]] | Done, or
// the same in a record's field) has no last instance; the checker stops and
// says so.
const maxInstanceNesting = maxRecursiveTypeCheckDepth

type sumInstances struct {
	// templates are the generic sum declarations, by name.
	templates map[string]*ast.ADTType
	// payloads holds, by instance symbol and variant name, the payload
	// types of the recorded instances.
	payloads map[string]map[string]Type
	// parameters are the type parameters in scope while a declaration's
	// payloads are resolved, and while a payload is substituted under
	// arguments that are not all concrete. An application that mentions
	// one of them is not an instance.
	parameters map[string]bool
	// parameterNames are the identifiers that stand for one of those
	// parameters: the ones the declaration's own payloads write
	// (templateParameter).
	parameterNames map[*ast.Identifier]bool
	// declaring is set while the program's type declarations are checked.
	// An instance recorded then may precede its own declaration (a cycle
	// between declarations falls back to source order) and waits in
	// pending until they all are.
	declaring bool
	pending   []pendingSumInstance
	// nesting counts, by template, the instances being instantiated one
	// inside another, of generic sums and of generic records alike.
	nesting map[string]int
	// unbounded are the templates already reported as having no last
	// instance.
	unbounded map[string]bool
}

type pendingSumInstance struct {
	inst   Instantiation
	symbol string
	args   []Type
}

// declareSumTemplate records a generic sum declaration as a template.
func (tc *TypeChecker) declareSumTemplate(stmt *ast.ADTType) {
	if len(stmt.TypeParams) == 0 || stmt.Name == nil {
		return
	}
	if tc.sums.templates == nil {
		tc.sums.templates = make(map[string]*ast.ADTType)
	}
	tc.sums.templates[stmt.Name.Value] = stmt
}

// sumParameters is the set of a generic sum's type parameters.
func sumParameters(template *ast.ADTType) map[string]bool {
	if template == nil || len(template.TypeParams) == 0 {
		return nil
	}
	parameters := make(map[string]bool, len(template.TypeParams))
	for _, parameter := range template.TypeParams {
		if parameter != nil && parameter.Name != nil {
			parameters[parameter.Name.Value] = true
		}
	}
	return parameters
}

// withTemplateParameters resolves a type with parameters in scope.
func (tc *TypeChecker) withTemplateParameters(parameters map[string]bool, resolve func() Type) Type {
	outer := tc.sums.parameters
	tc.sums.parameters = parameters
	defer func() { tc.sums.parameters = outer }()
	return resolve()
}

// templateParameter is what a name written in a type position stands for
// when it is a parameter of the sum type whose declaration is being
// resolved, and nil for any other name. A parameter stands for itself in
// the payloads the declaration records (declaredPayloadType): a nominal
// type of the parameter's name, under which every judgment that reads a
// recorded payload finds the argument of an instance (the borrow storage
// and paths, the walks of a zero value, the substitution of an open
// application).
//
// Inside its declaration the name is the parameter whatever else is
// spelled that way, so this is asked before the builtin types and before
// the declared ones. Asked after them, a parameter spelled `u8`, or like a
// struct or a refinement of the program, was that type in the recorded
// payload, and no argument was looked at: a view in such a payload held no
// borrow and left the function that owned what it was of, storage declared
// without a value held a refinement outside its predicate, and a function
// that is no function was called (docs/spec/20-types.md section 11.0b,
// docs/spec/50-borrowing.md section 8b).
// An instance resolves its payloads from the declaration's syntax with
// the parameters replaced (SubstituteTypeAST, which asks the parameter's
// name first), as a generic record and a generic function do, and was
// right.
//
// The answer is given for the identifiers the declaration wrote
// (markParameterNames) and not for a spelling: while a payload is
// resolved, a record template it applies resolves its own fields, and a
// field written `u8` there is the byte.
//
// A generic function's parameters are type variables of its signature's
// environment, and of its body's where the body is checked against a
// constraint (bindConstrainedTypeVars). The variable is the name's
// meaning there before a builtin type is: read as the builtin type, a
// record applied to such a parameter in a signature, `Box[int]` in
// `wrap[int]: (x: int): Box[int]`, was an instance at the machine word,
// which has no layout, and the function was refused where the same text
// with another name is accepted.
func (tc *TypeChecker) templateParameter(name *ast.Identifier) Type {
	if name == nil {
		return nil
	}
	if tc.sums.parameterNames[name] {
		return &ADTType{Name: name.Value}
	}
	if tc.env != nil {
		if bound, exists := tc.env.GetType(name.Value); exists {
			if variable, isVariable := bound.(*TypeVar); isVariable {
				return variable
			}
		}
	}
	return nil
}

// markParameterNames marks the identifiers of the type expression expr
// that are spelled like one of parameters as standing for it, and returns
// what takes the marks away again. The shapes are those a parameter is
// substituted in (SubstituteTypeAST).
func (tc *TypeChecker) markParameterNames(expr ast.Expression, parameters map[string]bool) func() {
	var marked []*ast.Identifier
	var walk func(ast.Expression)
	walk = func(expr ast.Expression) {
		switch t := expr.(type) {
		case *ast.Identifier:
			if t != nil && parameters[t.Value] && !tc.sums.parameterNames[t] {
				if tc.sums.parameterNames == nil {
					tc.sums.parameterNames = make(map[*ast.Identifier]bool)
				}
				tc.sums.parameterNames[t] = true
				marked = append(marked, t)
			}
		case *ast.IndexExpression:
			if t != nil {
				walk(t.Left)
				walk(t.Index)
			}
		case *ast.FunctionTypeExpression:
			if t != nil {
				for _, parameter := range t.Parameters {
					walk(parameter)
				}
				walk(t.Return)
			}
		case *ast.InfixExpression:
			if t != nil {
				walk(t.Left)
				walk(t.Right)
			}
		case *ast.RecordLiteral:
			if t != nil {
				for _, field := range t.FieldOrder {
					walk(field.Value)
				}
			}
		}
	}
	if len(parameters) != 0 {
		walk(expr)
	}
	return func() {
		for _, name := range marked {
			delete(tc.sums.parameterNames, name)
		}
	}
}

// builtinTypeSpellings are the names parseTypeExpression reads as a type
// of the language without a declaration.
var builtinTypeSpellings = map[string]bool{
	"i8": true, "i16": true, "i32": true, "i64": true,
	"u8": true, "u16": true, "u32": true, "u64": true, "u128": true,
	"f32": true, "f64": true, "f16": true, "bf16": true, "f8e4m3": true, "f8e5m2": true,
	"int": true, "uint": true, "ptr": true, "uptr": true,
	"byte": true, "rune": true, "string": true, "Bool": true, "never": true, "any": true,
}

// refuseRecordOfAmbiguousParameter refuses the application of the record
// template name to args, written at application in a payload of the sum
// type whose declaration is being resolved, where an argument mentions a
// parameter of that sum type which is spelled like a type in scope
// (docs/spec/20-types.md section 11.0b).
//
// A record instance is named by the spelling of its arguments, and its
// fields are resolved from that spelling: `Box[u8]` over a parameter
// spelled `u8` and `Box[u8]` over the byte are one instance, the byte's.
// So the payload `Hold: Box[u8]` of `Plain[u8, B]` cannot be given the
// parameter's meaning, and read as the byte's record it held no borrow,
// no refinement and no function whatever the instance's argument was: a
// function returned `Plain[[]u16, u32]` with a view of its own local in
// the record. The declaration is refused where it stands, on the side
// that fails closed; under another name for the parameter it is the
// declaration it reads as. A generic sum applied to a parameter is no
// instance until it has its arguments, and an array, a view, a span and a
// function type have no name: those are the parameter's.
func (tc *TypeChecker) refuseRecordOfAmbiguousParameter(application ast.Expression, name string, args []Type) {
	if len(tc.sums.parameters) == 0 || len(tc.sums.parameterNames) == 0 {
		return
	}
	parameters := make([]string, 0, len(tc.sums.parameters))
	for parameter := range tc.sums.parameters {
		parameters = append(parameters, parameter)
	}
	sort.Strings(parameters)
	for _, parameter := range parameters {
		what := ""
		switch {
		case builtinTypeSpellings[parameter]:
			what = "the builtin type " + parameter
		case tc.declaresTypeNamed(parameter), tc.declaresGivenUpTypeNamed(application, parameter):
			what = "the type " + parameter + " that the program declares"
		default:
			continue
		}
		outer := tc.sums.parameters
		tc.sums.parameters = map[string]bool{parameter: true}
		mentioned := tc.mentionsTemplateParameter(args...)
		tc.sums.parameters = outer
		if !mentioned {
			continue
		}
		d := tc.addTypeDiagnostic(application, CodeRedeclared, fmt.Sprintf("type parameter %s cannot be told from %s where the record %s is applied to it: a record's instance is named by the spelling of its arguments", parameter, what, name))
		d.AddNote(fmt.Sprintf("%s over the parameter and over %s would be one instance, the one at %s, and this payload would hold what that holds whatever the argument of an instance is. The parameter alone, an array, a view, a span, a function type and a generic sum type over it are the parameter's under this name (docs/spec/20-types.md section 11.0b)", application.String(), what, what))
		d.AddHelp(fmt.Sprintf("give the parameter %s a name that no type in scope has", parameter))
		return
	}
}

// declaresGivenUpTypeNamed reports whether the package the application
// stands in declares a type under name that stands under an internal
// spelling because the name is one the language means (gaveUp): the
// root's. A parameter of the name keeps the spelling the program wrote
// inside its declaration (compiler/builtin_shadow.go), and an instance of
// a record is named by the name the program wrote for its argument
// (Instantiation.MangledName), so `Box[len]` over a parameter `len` and
// over the root's type `len` are told apart no better than they were
// when the type stood under its name.
func (tc *TypeChecker) declaresGivenUpTypeNamed(application ast.Expression, name string) bool {
	node, isApplication := application.(*ast.IndexExpression)
	if !isApplication {
		return false
	}
	head := typeApplicationHead(node)
	if head == nil {
		return false
	}
	site := tc.packageOf(head.Token)
	if _, elaborated := tc.packageRenames[tc.rootPackage]; site == "" && elaborated {
		// Syntax that carries no package in a program of packages is the
		// root's (uniformCallee).
		site = tc.rootPackage
	}
	internal, givenUp := tc.gaveUp(site, name)
	return givenUp && tc.declaresTypeNamed(internal)
}

// declaredPayloadType resolves a payload as the declaration stmt writes
// it. In a generic sum the parameters stand for themselves.
func (tc *TypeChecker) declaredPayloadType(stmt *ast.ADTType, payload ast.Expression) Type {
	if len(stmt.TypeParams) == 0 {
		return tc.parseTypeExpression(payload)
	}
	parameters := sumParameters(stmt)
	defer tc.markParameterNames(payload, parameters)()
	return tc.withTemplateParameters(parameters, func() Type {
		return tc.parseTypeExpression(payload)
	})
}

// mentionsTemplateParameter reports a type that names a type parameter in
// scope: the argument of an application that is not an instance.
func (tc *TypeChecker) mentionsTemplateParameter(types ...Type) bool {
	if len(tc.sums.parameters) == 0 {
		return false
	}
	var mentions func(typ Type) bool
	anyOf := func(types []Type) bool {
		for _, typ := range types {
			if mentions(typ) {
				return true
			}
		}
		return false
	}
	mentions = func(typ Type) bool {
		switch t := typ.(type) {
		case *ADTType:
			if t == nil {
				return false
			}
			if tc.sums.parameters[t.Name] {
				return true
			}
			// A reference by name to a record instance, held by that
			// instance's own field (recordInstanceReference), mentions
			// what the instance's arguments do.
			instance, isInstance := tc.recordInstantiationArgs[t.Name]
			return isInstance && anyOf(instance.Args)
		case *GenericType:
			return t != nil && (tc.sums.parameters[t.Name] || anyOf(t.TypeArgs))
		case *NarrowedADTVariantType:
			return t != nil && anyOf(t.TypeArgs)
		case *ArrayType:
			return t != nil && mentions(t.ElementType)
		case *FunctionType:
			return t != nil && (anyOf(t.Parameters) || mentions(t.ReturnType))
		case *RecordType:
			if t == nil {
				return false
			}
			// An instance is its template at its arguments; any other
			// named record was declared without the parameters.
			if instance, isInstance := tc.recordInstantiationArgs[t.Name]; isInstance && t.Name != "" {
				return anyOf(instance.Args)
			}
			if t.Name != "" {
				return false
			}
			for _, field := range t.Fields {
				if mentions(field) {
					return true
				}
			}
		case *UnionType:
			return t != nil && anyOf(t.Types)
		case *IntersectionType:
			return t != nil && anyOf(t.Types)
		case *BufferType:
			return t != nil && mentions(t.Element)
		case *AtomicType:
			return t != nil && mentions(t.Element)
		}
		return false
	}
	return anyOf(types)
}

// mentionsParameterOf reports a type that names a parameter of template.
func (tc *TypeChecker) mentionsParameterOf(template *ast.ADTType, types ...Type) bool {
	outer := tc.sums.parameters
	tc.sums.parameters = sumParameters(template)
	defer func() { tc.sums.parameters = outer }()
	return tc.mentionsTemplateParameter(types...)
}

// variantPayloadSyntax is the payload type expression a generic sum's
// declaration gives a variant.
func variantPayloadSyntax(template *ast.ADTType, variant string) ast.Expression {
	for _, declared := range template.Variants {
		if declared != nil && declared.Name != nil && declared.Name.Value == variant {
			return declared.Payload
		}
	}
	return nil
}

// sumArgumentSpellings spells the arguments of one instance of template
// for substitution. It reports false for arguments that are not all
// concrete: a type variable, a type with no spelling, and a type whose
// spelling does not read back as the type (Str[Utf16] is spelled
// `string`), which the substitution would replace by another. The
// alignment fact of a view or a span is no part of an instance, and the
// spelling reads back without it (structural_atoms.go).
func (tc *TypeChecker) sumArgumentSpellings(template *ast.ADTType, args []Type) (map[string]ast.Expression, bool) {
	if len(args) != len(template.TypeParams) {
		return nil, false
	}
	spellings := make(map[string]ast.Expression, len(args))
	for i, parameter := range template.TypeParams {
		if parameter == nil || parameter.Name == nil || args[i] == nil {
			return nil, false
		}
		spelling, ok := tc.argumentSpelling(args[i])
		if !ok || !latticeAtomIdentical(tc.resolveInPackageScope(spelling), alignmentFree(args[i])) {
			return nil, false
		}
		spellings[parameter.Name.Value] = spelling
	}
	return spellings, true
}

// resolveInPackageScope resolves a type expression that an instance
// substituted, with no template parameter and no local of the code that
// names the instance in scope: a template is declared at top level.
func (tc *TypeChecker) resolveInPackageScope(expr ast.Expression) Type {
	env := tc.env
	if tc.globalEnv != nil {
		tc.env = tc.globalEnv
	}
	defer func() { tc.env = env }()
	return tc.withTemplateParameters(nil, func() Type {
		return tc.parseTypeExpression(expr)
	})
}

// instancePayload is the payload type of variant in the instance of the
// generic sum adtName at bindings. concrete is false when bindings do not
// name an instance, and the caller substitutes the declaration's payload
// type instead; when it is true the payload is the answer, nil included
// (the instance's payload does not resolve, and that was reported).
func (tc *TypeChecker) instancePayload(adtName string, variant *object.ADTVariantDef, bindings map[string]Type) (payload Type, concrete bool) {
	template := tc.sums.templates[adtName]
	if template == nil {
		return nil, false
	}
	args := make([]Type, 0, len(template.TypeParams))
	for _, parameter := range template.TypeParams {
		if parameter == nil || parameter.Name == nil {
			return nil, false
		}
		bound, isBound := bindings[parameter.Name.Value]
		if !isBound || bound == nil {
			return nil, false
		}
		args = append(args, bound)
	}
	// A binding that names one of the sum's own parameters is the
	// declaration's payload under no arguments, not an instance.
	if tc.mentionsParameterOf(template, args...) {
		return nil, false
	}
	// The instance keeps no alignment fact, and these arguments carry one:
	// the payload of this use is the declaration's under its own
	// arguments (structural_atoms.go).
	if carriesAlignmentFact(args...) {
		return nil, false
	}
	symbol, recorded := tc.ADTInstantiationName(adtName, args)
	if recorded {
		if cached, hit := tc.sums.payloads[symbol][variant.Name]; hit {
			return cached, true
		}
	}
	spellings, ok := tc.sumArgumentSpellings(template, args)
	if !ok {
		return nil, false
	}
	syntax := variantPayloadSyntax(template, variant.Name)
	if syntax == nil {
		return nil, false
	}
	payload = tc.resolveInstancePayload(syntax, spellings)
	if recorded {
		tc.cacheInstancePayload(symbol, variant.Name, payload)
	}
	return payload, true
}

func (tc *TypeChecker) cacheInstancePayload(symbol, variant string, payload Type) {
	// A payload resolved while a record instance is being built may hold a
	// reference to that instance by name (recordInstanceReference). It is
	// resolved again when it is next asked for, and kept then.
	if len(tc.recordsInstantiating) != 0 {
		return
	}
	if tc.sums.payloads == nil {
		tc.sums.payloads = make(map[string]map[string]Type)
	}
	if tc.sums.payloads[symbol] == nil {
		tc.sums.payloads[symbol] = make(map[string]Type)
	}
	tc.sums.payloads[symbol][variant] = payload
}

// resolveInstancePayload substitutes an instance's arguments into a payload
// type expression and resolves the result.
func (tc *TypeChecker) resolveInstancePayload(syntax ast.Expression, spellings map[string]ast.Expression) Type {
	substituted, ok := SubstituteTypeAST(syntax, spellings)
	if !ok {
		tc.addError(syntax, "cannot instantiate this payload type with these arguments")
		return nil
	}
	return tc.resolveInPackageScope(substituted)
}

// instantiateSumPayloads instantiates every payload of a newly recorded
// instance of a generic sum, so each template instance a payload names is
// recorded with it, whether or not the program constructs or matches that
// variant: the backends lay the instance out with all its payloads.
func (tc *TypeChecker) instantiateSumPayloads(inst Instantiation, symbol string, args []Type) {
	if _, isRecord := tc.recordTemplates[inst.ADT]; isRecord {
		return // instantiateRecordTemplate resolves a record's fields
	}
	template := tc.sums.templates[inst.ADT]
	if template == nil {
		// Not a declared generic sum, or not yet.
		if tc.sums.declaring {
			tc.sums.pending = append(tc.sums.pending, pendingSumInstance{inst: inst, symbol: symbol, args: args})
		}
		return
	}
	// The payload of a variant whose result names a parameter at another
	// place takes the instance's arguments in that order
	// (payload_arguments.go), and which variants the instance has is a
	// question of the results too: both wait until every type a result
	// names is declared.
	if tc.sums.declaring && tc.indexed.declarations[inst.ADT] {
		tc.sums.pending = append(tc.sums.pending, pendingSumInstance{inst: inst, symbol: symbol, args: args})
		return
	}
	spellings, ok := tc.sumArgumentSpellings(template, args)
	if !ok {
		return
	}
	if !tc.enterInstance(template, "payloads") {
		return
	}
	defer tc.leaveInstance(template)
	declaration := tc.adtTypes[inst.ADT]
	for _, variant := range template.Variants {
		if variant == nil || variant.Name == nil || variant.Payload == nil {
			continue
		}
		// The instances a payload names are recorded as the instance is
		// laid out: under the arguments in the order this variant takes
		// them. What is kept under the instance's symbol is the payload
		// under its arguments in the declaration's order, which is what
		// instancePayload looks up by, so a payload in another order is
		// resolved and not kept there.
		if candidate, found := tc.findADTVariant(inst.ADT, variant.Name.Value); found && declaration != nil {
			if moved, isMoved := tc.payloadArguments(declaration, candidate, args); isMoved {
				if movedSpellings, ok := tc.sumArgumentSpellings(template, moved); ok {
					tc.resolveInstancePayload(variant.Payload, movedSpellings)
				}
				continue
			}
		}
		if _, done := tc.sums.payloads[symbol][variant.Name.Value]; done {
			continue
		}
		tc.cacheInstancePayload(symbol, variant.Name.Value, tc.resolveInstancePayload(variant.Payload, spellings))
	}
}

// hasNoLastInstance reports a template that already has
// maxInstanceNesting instances being instantiated one inside another, and
// says so the first time. parts names what an instance holds (payloads,
// fields).
func (tc *TypeChecker) hasNoLastInstance(template *ast.ADTType, parts string) bool {
	name := template.Name.Value
	if tc.sums.nesting[name] < maxInstanceNesting {
		return false
	}
	if !tc.sums.unbounded[name] {
		if tc.sums.unbounded == nil {
			tc.sums.unbounded = make(map[string]bool)
		}
		tc.sums.unbounded[name] = true
		tc.addError(template.Name, "cannot instantiate %s: an instance's %s name a larger instance of it, %d deep, so there is no last one to lay out (docs/spec/20-types.md §11.2)", name, parts, maxInstanceNesting)
	}
	return true
}

// enterInstance counts one more instance of template being instantiated
// inside another instance of it. It reports false for a template with no
// last instance (hasNoLastInstance).
func (tc *TypeChecker) enterInstance(template *ast.ADTType, parts string) bool {
	if tc.hasNoLastInstance(template, parts) {
		return false
	}
	if tc.sums.nesting == nil {
		tc.sums.nesting = make(map[string]int)
	}
	tc.sums.nesting[template.Name.Value]++
	return true
}

// leaveInstance ends what enterInstance began.
func (tc *TypeChecker) leaveInstance(template *ast.ADTType) {
	tc.sums.nesting[template.Name.Value]--
}

// instantiatePendingSums ends the checking of type declarations: it
// completes the instances that were recorded before their declaration was
// checked.
func (tc *TypeChecker) instantiatePendingSums() {
	pending := tc.sums.pending
	tc.sums.pending, tc.sums.declaring = nil, false
	for _, instance := range pending {
		if tc.sums.templates[instance.inst.ADT] != nil {
			tc.instantiateSumPayloads(instance.inst, instance.symbol, instance.args)
		}
	}
}
