package typechecker

import (
	"fmt"
	"reflect"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// Generic refinements (docs/spec/20-types.md section 12.1):
//
//	IrqId[N: u32]: type = u16 where value < N
//
// A refinement whose type parameters are integer constants is a template
// over the predicate. It is specialized before checking, the way region
// parameters are erased (typechecker/regions.go) and generic functions are
// monomorphized (typechecker/genericfn.go): every application `IrqId[4]`
// in the program — a parameter type, a binding's type, a construction
// `IrqId[4](v)` — is rewritten to the mangled name `IrqId_4`, and the
// template statement is replaced by one ordinary refinement declaration
// per distinct instantiation, its predicate with the literal substituted
// (`value < 4`). The checker, the extent facts and their discharge, the C
// backend's guard, the Lean projection, the interpreter, and the prover
// then see only plain refinements; nothing downstream knows templates
// exist. The arguments are literals: the const parameter of an enclosing
// template is not yet a valid argument.

// refinementTemplateSet is the state of one specialization pass.
type refinementTemplateSet struct {
	templates map[string]*ast.ADTType   // name -> template (nil when the declaration was rejected)
	instances map[string][]*ast.ADTType // template name -> specializations, in first-use order
	seen      map[string]bool           // mangled names already specialized
	// refused holds the shorter applications inside an argument list of
	// the wrong length (`IrqId[4]` inside `IrqId[4, 4]`): the list was
	// reported whole and no part of it is specialized.
	refused map[*ast.IndexExpression]bool
	// live marks the set after the initial pass: an application found
	// later — a record template's substituted field, a generic
	// function's specialized clone — is specialized on demand, registered
	// at once, and its declaration appended to the program at the end of
	// checking (late).
	live bool
	late []ast.Statement
	// handedOn marks the set of a check that reads a program another
	// check has changed (checked_program.go): the instances it knows are
	// declared by statements of that program.
	handedOn bool
	// declarations holds, by name, the declaration of each instance
	// whose statement stands in the program: the ones the initial pass
	// found, put where the generic refinement stood, and the ones a check
	// was handed. named are those of them the check has declared where
	// an application named them, before it reached their statements
	// (declareWhereNamed).
	declarations map[string]*ast.ADTType
	named        map[string]bool
}

// refinementTemplateOf is the generic refinement that an application
// spelled with name is an application of, under the name the set holds
// it by, and whether there is one: the declaration under the spelling of
// the application, or, where there is none and the name is a
// reinterpreting cast's or a layout query's, the declaration that the
// package the application stands in gave that name up for (gaveUp).
//
// The root holds a type it declares under `view_as`, `span_as`,
// `size_of`, `align_of` or `offset_of` under an internal spelling
// (ast.GivenUpName), and its own text keeps the language's spelling for
// the callee of the cast and of the query, `view_as[U](v)` and
// `size_of[T]()` (compiler/builtin_shadow.go). Which of the two a called
// `view_as[...]`
// is depends on its bracket, and this pass is what reads the bracket:
// with integer literals it is the refinement's and is given its
// instance, with a name it is left to the checker, which reads the cast,
// and with any other expression it is diagnosed and left
// (refinementApplication). So the pass finds the template under the name
// the program wrote, as it did when the declaration stood under it, and
// the three outcomes stay this pass's own.
//
// The second look-up is made only where the first misses, and the two
// cannot both hit: a package declares one thing under a name, which
// stands under the name or under the spelling it was given up for.
// ast.GivenUpName spells any name, so the look-up asks what the package
// of the application's head gave up, and for a name its package did not
// give up it finds nothing. It is asked for those five names and no other:
// the pass reads the whole program by spelling and takes `[4]u8` for an
// application of `u8`, so a look-up for every name would hand the array
// types of the library and of every package to a generic refinement the
// root declares under `u8`. Under any other name it gave up, the root's
// own text names the declaration by the internal spelling wherever it
// applies it, and the first look-up hits.
func (tc *TypeChecker) refinementTemplateOf(set *refinementTemplateSet, node *ast.IndexExpression, name string) (string, *ast.ADTType, bool) {
	if template, isTemplate := set.templates[name]; isTemplate {
		return name, template, true
	}
	head := typeApplicationHead(node)
	if head == nil || !(ReinterpretingCastName(name) || LayoutQueryName(name)) {
		return name, nil, false
	}
	site := tc.packageOf(head.Token)
	if _, elaborated := tc.packageRenames[tc.rootPackage]; site == "" && elaborated {
		// Syntax that carries no package in a program of packages is the
		// root's (uniformCallee).
		site = tc.rootPackage
	}
	internal, givenUp := tc.gaveUp(site, name)
	if !givenUp {
		return name, nil, false
	}
	template, isTemplate := set.templates[internal]
	return internal, template, isTemplate
}

// specializeRefinementTemplates rewrites every application of a generic
// refinement in the program and replaces the templates by their
// instantiations.
func (tc *TypeChecker) specializeRefinementTemplates(program *ast.Program) {
	// A check of a program another check has changed starts from the
	// generic refinements that check took out of it (checked_program.go).
	set := tc.refinementTemplateSet
	if set == nil {
		set = &refinementTemplateSet{
			templates:    map[string]*ast.ADTType{},
			instances:    map[string][]*ast.ADTType{},
			seen:         map[string]bool{},
			declarations: map[string]*ast.ADTType{},
			named:        map[string]bool{},
		}
	}
	declared := 0
	for _, stmt := range program.Statements {
		adt, isADT := stmt.(*ast.ADTType)
		if isADT && set.handedOn && adt.Refinement != nil && len(adt.TypeParams) == 0 && adt.Name != nil && set.seen[adt.Name.Value] {
			// An instance the other check made: its declaration stands
			// in the program, wherever that check put it.
			set.declarations[adt.Name.Value] = adt
		}
		if !isADT || adt.Refinement == nil || len(adt.TypeParams) == 0 || adt.Name == nil {
			continue
		}
		declared++
		set.templates[adt.Name.Value] = adt
		for _, param := range adt.TypeParams {
			if param == nil || param.Name == nil || !isConstParameter(param) {
				tc.addTypeDiagnostic(adt.Name, CodeRefinementShape,
					fmt.Sprintf("refinement %s: a generic refinement's parameters are integer constants (N: u32), not types", adt.Name.Value))
				set.templates[adt.Name.Value] = nil
				break
			}
		}
		if len(adt.Variants) != 1 || adt.Variants[0].Payload == nil {
			tc.addTypeDiagnostic(adt.Name, CodeRefinementShape,
				fmt.Sprintf("refinement %s: a refinement names one base type", adt.Name.Value))
			set.templates[adt.Name.Value] = nil
		}
	}
	if declared == 0 {
		// The program declares none: there is nothing to replace, and
		// what the check was handed stays as it was handed.
		return
	}
	tc.refinementTemplateSet = set
	set.live = false
	tc.rewriteRefinementApplications(reflect.ValueOf(program), set)
	kept := make([]ast.Statement, 0, len(program.Statements))
	for _, stmt := range program.Statements {
		if adt, isADT := stmt.(*ast.ADTType); isADT && adt.Name != nil {
			if _, isTemplate := set.templates[adt.Name.Value]; isTemplate {
				for _, instance := range set.instances[adt.Name.Value] {
					kept = append(kept, instance)
				}
				continue
			}
		}
		kept = append(kept, stmt)
	}
	program.Statements = kept
	set.live = true
	tc.noteRefinementInstances(set)
}

// noteRefinementInstances records every specialization for `oak vet`,
// each generic refinement under the name the program gave it: one the
// root declares under a name it gives up stands in the set under an
// internal spelling (ast.GivenUpName), which no line of a command says.
func (tc *TypeChecker) noteRefinementInstances(set *refinementTemplateSet) {
	tc.refinementTemplates = map[string][]string{}
	for name, instances := range set.instances {
		written := WrittenTypeName(name)
		for _, instance := range instances {
			tc.refinementTemplates[written] = append(tc.refinementTemplates[written], instance.Name.Value)
		}
	}
}

// appendLateRefinementInstances adds the specializations created after
// the initial pass to the program, so the backends and the interpreter
// see their declarations.
func (tc *TypeChecker) appendLateRefinementInstances(program *ast.Program) {
	set := tc.refinementTemplateSet
	if set == nil || len(set.late) == 0 {
		return
	}
	program.Statements = append(program.Statements, set.late...)
	set.late = nil
	tc.noteRefinementInstances(set)
}

// refinementTemplateApplication resolves a type expression that applies a
// generic refinement to literal arguments, specializing on demand; nil
// when the expression is anything else.
func (tc *TypeChecker) refinementTemplateApplication(expr ast.Expression) *ast.Identifier {
	set := tc.refinementTemplateSet
	index, isIndex := expr.(*ast.IndexExpression)
	if set == nil || !isIndex || index.Dot {
		return nil
	}
	if replacement, isIdent := tc.refinementApplication(index, set).(*ast.Identifier); isIdent {
		return replacement
	}
	return nil
}

// RefinementApplicationName reports the specialization an application of
// a generic refinement to literal arguments names, when it exists; a
// lookup for the backends, which never creates one.
func (tc *TypeChecker) RefinementApplicationName(expr ast.Expression) (string, bool) {
	set := tc.refinementTemplateSet
	index, isIndex := expr.(*ast.IndexExpression)
	if set == nil || !isIndex || index.Dot {
		return "", false
	}
	name, args, ok := lenientFlattenApplication(index)
	if !ok || len(args) == 0 {
		return "", false
	}
	// Two look-ups, as refinementApplication makes them.
	written := name
	name, template, isTemplate := tc.refinementTemplateOf(set, index, written)
	if !isTemplate {
		name, template, isTemplate = tc.templateOfKeptCallee(index, written, set)
	}
	if !isTemplate || template == nil || len(args) != len(template.TypeParams) {
		return "", false
	}
	atoms := make([]string, 0, len(args))
	for _, arg := range args {
		literal, isLiteral := arg.(*ast.IntegerLiteral)
		if !isLiteral {
			return "", false
		}
		atoms = append(atoms, ValueArgumentAtom(literal))
	}
	mangled, cached := tc.specializationName(Instantiation{ADT: name, Args: atoms})
	return mangled, cached && set.seen[mangled]
}

// rewriteRefinementApplications walks every node reachable from value and
// replaces each template application in a settable position by the
// identifier of its specialization. Record literals keep their field map
// and field order in step.
func (tc *TypeChecker) rewriteRefinementApplications(value reflect.Value, set *refinementTemplateSet) {
	switch value.Kind() {
	case reflect.Ptr, reflect.Interface:
		if value.IsNil() {
			return
		}
		if value.CanInterface() {
			switch node := value.Interface().(type) {
			case *ast.IndexExpression:
				if replacement := tc.refinementApplication(node, set); replacement != nil {
					if value.CanSet() && reflect.TypeOf(replacement).AssignableTo(value.Type()) {
						value.Set(reflect.ValueOf(replacement))
					}
					return
				}
			case *ast.RecordLiteral:
				for i := range node.FieldOrder {
					application, isIndex := node.FieldOrder[i].Value.(*ast.IndexExpression)
					if !isIndex {
						continue
					}
					if replacement := tc.refinementApplication(application, set); replacement != nil {
						node.FieldOrder[i].Value = replacement
						node.Fields[node.FieldOrder[i].Name] = replacement
					}
				}
			}
		}
		tc.rewriteRefinementApplications(value.Elem(), set)
	case reflect.Struct:
		if value.Type() == reflect.TypeOf(token.Token{}) {
			return
		}
		for i := 0; i < value.NumField(); i++ {
			field := value.Field(i)
			if field.CanSet() || field.Kind() == reflect.Ptr || field.Kind() == reflect.Interface || field.Kind() == reflect.Slice {
				tc.rewriteRefinementApplications(field, set)
			}
		}
	case reflect.Slice:
		for i := 0; i < value.Len(); i++ {
			tc.rewriteRefinementApplications(value.Index(i), set)
		}
	case reflect.Map:
		for _, key := range value.MapKeys() {
			tc.rewriteRefinementApplications(value.MapIndex(key), set)
		}
	}
}

// templateOfKeptCallee is the generic refinement that name, the spelling
// at the head of node, means where the head stands, under the
// declaration's own name: asked where no template is declared under the
// spelling itself, of the callee of a layout query and of a reinterpreting
// cast.
//
// A package's declarations stand in the flat program under internal
// names, and the elaborator gives the identifiers of the package's text
// that mean one of them that name (compiler/modules.go). The callee of
// `size_of[...](...)` beside the package's own
// `size_of[N: u32]: type = ...` it cannot name: with a type in the bracket
// the call is the layout query, with an integer literal it constructs an
// instance of the refinement, and the bracket is read here and nowhere
// else, with three outcomes (refinementApplication): an instance; a
// refusal in this pass's words, after which the checker reads the call;
// and no word, the call left to the checker. So the elaborator leaves
// such a callee the spelling the program wrote, which is the language's
// (compiler/builtin_shadow.go, ownReading), and this pass asks what that
// spelling means in the package of the callee's token
// (SetPackageRenames): a declaration of the package or one it imports by
// name. The root's own declaration, which gave the name up, is found
// before this is asked (refinementTemplateOf), and the root's table
// answers here too where a callee of the root's text names what the root
// imports by name. One file compiled alone reads the same text by the
// spelling, which the declaration keeps there, and a package reads what
// one file reads (docs/spec/83-modules.md section 7).
//
// Under any other name the elaborator says what a head means before this
// pass runs: it gives the head the declaration's name or leaves it the
// language's, and nothing is asked here.
func (tc *TypeChecker) templateOfKeptCallee(node *ast.IndexExpression, name string, set *refinementTemplateSet) (string, *ast.ADTType, bool) {
	if !LayoutQueryName(name) && !ReinterpretingCastName(name) {
		return name, nil, false
	}
	head := typeApplicationHead(node)
	if head == nil {
		return name, nil, false
	}
	site := tc.packageOf(head.Token)
	if site == "" {
		site = tc.rootPackage
	}
	internal, renamed := tc.packageRenames[site][name]
	if !renamed {
		return name, nil, false
	}
	template, isTemplate := set.templates[internal]
	if !isTemplate {
		return name, nil, false
	}
	return internal, template, true
}

// refinementApplication specializes one application `Name[k...]` of a
// generic refinement and returns the identifier that replaces it; nil when
// the node is not an application of a template (array syntax, another
// name) or when the arguments are not acceptable constants (diagnosed).
func (tc *TypeChecker) refinementApplication(node *ast.IndexExpression, set *refinementTemplateSet) ast.Expression {
	name, args, ok := lenientFlattenApplication(node)
	if !ok || len(args) == 0 {
		return nil
	}
	// Two look-ups, the second where the first misses, and each asked
	// with the spelling the program wrote. The first finds the
	// declaration under that spelling, and for the root the declaration
	// that gave the name up (refinementTemplateOf). The second finds what
	// the callee of a query or of a cast means in a package that is not
	// the root: the package's own declaration, a nested module's, or one
	// imported by name or opened (templateOfKeptCallee).
	written := name
	name, template, isTemplate := tc.refinementTemplateOf(set, node, written)
	if !isTemplate {
		name, template, isTemplate = tc.templateOfKeptCallee(node, written, set)
	}
	if !isTemplate {
		return nil
	}
	if template == nil {
		return nil // the declaration was rejected; one diagnostic is enough
	}
	if set.refused[node] {
		return nil // part of an argument list already reported whole
	}
	if len(args) > len(template.TypeParams) {
		// `[4]IrqId[4]` flattens to two arguments: the array (or arrays)
		// of an application. The application sits at the depth of the
		// extra indices; it is rewritten in place and the outer nodes stay
		// array syntax. Written as an argument list, `IrqId[4, 4]`, the
		// extra indices are arguments and the count is wrong: this is not
		// the array `[4]IrqId[4]` (docs/spec/20-types.md section 12.1).
		extra := len(args) - len(template.TypeParams)
		for level, outer := 0, node; level < extra && outer != nil; level++ {
			if outer.TypeForm == ast.IndexGenericType {
				if set.refused == nil {
					set.refused = map[*ast.IndexExpression]bool{}
				}
				for inner, isIndex := node.Left.(*ast.IndexExpression); isIndex; inner, isIndex = inner.Left.(*ast.IndexExpression) {
					set.refused[inner] = true
				}
				tc.reportTypeArguments(typeApplicationHead(node), node, CodeRefinementShape,
					"refinement %s takes %d constant argument(s), got %d", name, len(template.TypeParams), len(args))
				return nil
			}
			outer, _ = outer.Left.(*ast.IndexExpression)
		}
		parent := node
		for depth := extra; depth > 1; depth-- {
			next, isIndex := parent.Left.(*ast.IndexExpression)
			if !isIndex {
				return nil
			}
			parent = next
		}
		if application, isIndex := parent.Left.(*ast.IndexExpression); isIndex {
			if replacement := tc.refinementApplication(application, set); replacement != nil {
				parent.Left = replacement
			}
		}
		return nil
	}
	if len(args) < len(template.TypeParams) {
		tc.reportTypeArguments(typeApplicationHead(node), node, CodeRefinementShape,
			"refinement %s takes %d constant argument(s), got %d", name, len(template.TypeParams), len(args))
		return nil
	}
	bindings := make(map[string]ast.Expression, len(args))
	atoms := make([]string, 0, len(args))
	for i, arg := range args {
		param := template.TypeParams[i]
		literal, isLiteral := arg.(*ast.IntegerLiteral)
		if !isLiteral {
			if _, isIdent := arg.(*ast.Identifier); isIdent {
				// A name in argument position: possibly a const parameter
				// of an enclosing template, which this pass does not yet
				// resolve. Left to the checker.
				return nil
			}
			tc.reportTypeArguments(typeApplicationHead(node), node, CodeRefinementShape,
				"refinement %s: argument %s for %s must be an integer literal", name, arg.String(), param.Name.Value)
			return nil
		}
		// The judgment is the one every value argument has
		// (valueArgumentFits, value_arguments.go): the constant is the
		// number the program wrote, and `u64` holds 2^64-1. The report is
		// the refinement's own (docs/spec/20-types.md section 12.1).
		kind := constParameterKind(param)
		constant := valueArgumentOf(literal)
		if (!constant.Wide && constant.Value < 0) || !tc.valueArgumentFits(constant, kind) {
			written := literal.String()
			if written == "" {
				written = constant.String()
			}
			tc.addTypeDiagnostic(node, CodeRefinementShape,
				fmt.Sprintf("refinement %s: literal %s does not fit in type %s (const parameter %s)", name, written, kind, param.Name.Value))
			return nil
		}
		atoms = append(atoms, constant.String())
		bindings[param.Name.Value] = constant.Literal()
	}
	inst := Instantiation{ADT: name, Args: atoms}
	mangled, allocated := tc.specializationName(inst)
	if mangled == "" {
		tc.addTypeDiagnostic(node, CodeRefinementShape, "refinement specialization name is already in use")
		return nil
	}
	if !set.seen[mangled] {
		predicate, okSubst := substituteExpr(template.Refinement, bindings)
		if !okSubst {
			tc.addTypeDiagnostic(template.Refinement, CodeRefinementShape,
				fmt.Sprintf("refinement %s: the predicate is outside the shape a generic refinement can specialize", name))
			return nil
		}
		base := template.Variants[0]
		specialized := &ast.ADTType{
			Token:    template.Token,
			EndToken: template.EndToken,
			Name:     &ast.Identifier{Token: template.Name.Token, Value: mangled},
			Variants: []*ast.ADTVariant{{
				Token:   base.Token,
				Name:    &ast.Identifier{Token: template.Name.Token, Value: mangled},
				Payload: base.Payload,
			}},
			Refinement: predicate,
			Exported:   template.Exported,
			Opaque:     template.Opaque,
		}
		if !allocated {
			tc.registerSpecialization(mangled, inst)
		}
		set.seen[mangled] = true
		set.instances[name] = append(set.instances[name], specialized)
		if !set.live {
			// Found by the initial pass: its statement stands in the
			// program where the generic refinement stood, and is checked
			// there, or where an application names it first
			// (declareWhereNamed).
			set.declarations[mangled] = specialized
		}
		if set.live {
			// Found after the initial pass: register the declaration now,
			// under the global scope, and append it to the program later.
			outer := tc.env
			if tc.globalEnv != nil {
				tc.env = tc.globalEnv
			}
			tc.checkRefinementType(specialized)
			tc.env = outer
			set.late = append(set.late, specialized)
		}
	}
	tc.declareWhereNamed(mangled, set)
	return &ast.Identifier{Token: node.Token, Value: mangled}
}

// declareWhereNamed checks the declaration of an instance where an
// application names it, when the check has not reached that declaration.
//
// The order of a package's declarations is free
// (docs/spec/83-modules.md section 2), and an instance is declared by a
// statement that stands somewhere in the program: where the generic
// refinement stood, for an instance the initial pass found, and at the
// end, for one a check made after it and a later check was handed
// (checked_program.go). Type declarations are checked in the order of the
// declared names they write (orderTypeDeclarations), and the field of a
// generic record, `slot: Under[M]`, writes none: nothing puts the
// statement of `Under_41` before a declaration that stores `Table[41]`.
// A record or a sum whose field, payload or element is such an instance,
// `Holder: type = struct { inner: Table[41] }`, instantiates the record
// where it is checked, and reads `Under[41]` there.
//
// Read by its name alone there, the instance was a type that nothing had
// declared yet, and stayed one in the field for the rest of the check: a
// name kept that way is resolved later for a record alone
// (forward_records.go). Every use of the field was then refused, in a
// program that is accepted with the refinement declared first, and a
// package was accepted or refused by the names of its files. An instance
// the check makes itself after the initial pass it declares at once
// (refinementApplication); this is the same step for an instance whose
// statement it has not reached.
func (tc *TypeChecker) declareWhereNamed(mangled string, set *refinementTemplateSet) {
	if !set.live || set.named[mangled] || tc.refinements[mangled] != nil {
		return
	}
	declaration := set.declarations[mangled]
	if declaration == nil {
		return
	}
	set.named[mangled] = true
	outer := tc.env
	if tc.globalEnv != nil {
		tc.env = tc.globalEnv
	}
	tc.checkRefinementType(declaration)
	tc.env = outer
}

// RefinementTemplates reports each generic refinement with the names of
// its specializations, in first-use order (for `oak vet`).
func (tc *TypeChecker) RefinementTemplates() map[string][]string {
	return tc.refinementTemplates
}
