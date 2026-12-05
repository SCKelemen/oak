package typechecker

import (
	"fmt"
	"reflect"
	"strconv"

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
}

// specializeRefinementTemplates rewrites every application of a generic
// refinement in the program and replaces the templates by their
// instantiations.
func (tc *TypeChecker) specializeRefinementTemplates(program *ast.Program) {
	set := &refinementTemplateSet{
		templates: map[string]*ast.ADTType{},
		instances: map[string][]*ast.ADTType{},
		seen:      map[string]bool{},
	}
	for _, stmt := range program.Statements {
		adt, isADT := stmt.(*ast.ADTType)
		if !isADT || adt.Refinement == nil || len(adt.TypeParams) == 0 || adt.Name == nil {
			continue
		}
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
	if len(set.templates) == 0 {
		return
	}
	tc.refinementTemplateSet = set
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

// noteRefinementInstances records every specialization for `oak vet`.
func (tc *TypeChecker) noteRefinementInstances(set *refinementTemplateSet) {
	tc.refinementTemplates = map[string][]string{}
	for name, instances := range set.instances {
		for _, instance := range instances {
			tc.refinementTemplates[name] = append(tc.refinementTemplates[name], instance.Name.Value)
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
	template, isTemplate := set.templates[name]
	if !isTemplate {
		name, template, isTemplate = tc.templateOfKeptCallee(index, name, set)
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
		atoms = append(atoms, strconv.FormatInt(literal.Value, 10))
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
// name, and of the root the declaration it gave the name up for. One file
// compiled alone reads the same text by the spelling, which the
// declaration keeps there, and a package reads what one file reads
// (docs/spec/83-modules.md section 7).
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
	template, isTemplate := set.templates[name]
	if !isTemplate {
		name, template, isTemplate = tc.templateOfKeptCallee(node, name, set)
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
		kind := constParameterKind(param)
		if literal.Wide || literal.Value < 0 || !tc.literalFitsInType(literal.Value, kind) {
			tc.addTypeDiagnostic(node, CodeRefinementShape,
				fmt.Sprintf("refinement %s: literal %s does not fit in type %s (const parameter %s)", name, literal.String(), kind, param.Name.Value))
			return nil
		}
		digits := strconv.FormatInt(literal.Value, 10)
		atoms = append(atoms, digits)
		bindings[param.Name.Value] = &ast.IntegerLiteral{Token: token.Token{TokenKind: token.INT, Literal: digits}, Value: literal.Value}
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
	return &ast.Identifier{Token: node.Token, Value: mangled}
}

// RefinementTemplates reports each generic refinement with the names of
// its specializations, in first-use order (for `oak vet`).
func (tc *TypeChecker) RefinementTemplates() map[string][]string {
	return tc.refinementTemplates
}
