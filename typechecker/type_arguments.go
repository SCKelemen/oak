package typechecker

// Type applications (docs/spec/20-types.md section 11.0a, OAK-T1004). A type
// is used with exactly the arguments its declaration lists: `Option[u32]`
// for `Option[T]`, `Ring[u8, 8]` for `Ring[T, N: u32]`, and no arguments
// for a type that declares no parameters. The resolver used to take any
// name and any argument list: `x: Option[u32, u32]` and `x: Option` became
// types that no declaration has, reported only where an initializer
// happened to disagree with them and otherwise left to the C compiler.
//
// checkTypeArguments is the one check. Both resolvers call it on entry
// (parseTypeExpression, and parseTypeExpressionNonIntersection for the
// members of an intersection), so it sees every type expression of every
// position: a binding with or without an initializer, a parameter, a
// result, a field, an element type, a payload, an argument of another
// application, the type of a size_of query, an explicit type argument of a
// call, a cast target and the target of an alias. It reads the syntax as
// it was written (ast.IndexExpression.TypeForm), before the resolver's
// lookups, which tell an application from an array by the declaration they
// find and so read `Ring[u8, 8, 8]` as `[8]Ring[u8, 8]`.
//
// The declared parameters come from the program's declarations, collected
// before any type is resolved (collectDeclaredTypeParameters), so the
// check does not depend on the order of the declarations.

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/token"
)

// typeArgumentState is what the check of type applications keeps.
type typeArgumentState struct {
	// declared maps each type the program declares to its parameters once
	// regions are erased (regions.go): empty for a type that takes none.
	declared map[string][]*ast.TypeParameter
	// parameterNames are the type and const parameters any declaration of
	// the program binds. A sum type's payloads, and a template's signature
	// read for a resource contract, are resolved with the parameters
	// unbound, so there the name is all that tells a parameter from a
	// type: an applied parameter (`Wrap: T[u8]`) is recognized by it, and
	// a name that is also a parameter is never held to a type declaration
	// of the same spelling.
	parameterNames map[string]bool
	// reported holds the sites already diagnosed: the checker resolves one
	// type expression several times (the signature pass, the declaration,
	// each specialization of a template) and reports it once.
	reported map[typeArgumentSite]bool
	// applied marks the nodes of an application that passed and has a
	// constant argument. The resolver reads an application it cannot
	// instantiate that ends in a constant (`Slot[8]` of a sum type) as an
	// array of its head, and resolves the head alone; that reading is not a
	// second use of the name.
	applied map[ast.Expression]bool
}

// typeArgumentSite identifies where an application is written.
type typeArgumentSite struct {
	pkg, file    string
	line, column int
}

// builtinTypeNames are the types the resolver knows without a declaration.
// None takes an argument. (Atomic, Buffer, Str, View and Span do, and the
// library-qualified c.Fn; checkTypeApplication names them.)
var builtinTypeNames = map[string]bool{
	"i8": true, "i16": true, "i32": true, "i64": true,
	"u8": true, "u16": true, "u32": true, "u64": true, "u128": true,
	"f32": true, "f64": true, "f16": true, "bf16": true, "f8e4m3": true, "f8e5m2": true,
	"int": true, "uint": true, "ptr": true, "uptr": true,
	"byte": true, "rune": true, "string": true, "Bool": true,
	"()": true, "never": true, "any": true,
}

// collectDeclaredTypeParameters records the parameters of every type the
// program declares. It runs after region erasure and after generic
// refinements are specialized, so a region-carrying record is recorded with
// the parameters an application still supplies, and a generic refinement,
// which left the program for its specializations, is recorded from the
// template.
func (tc *TypeChecker) collectDeclaredTypeParameters(program *ast.Program) {
	declared := map[string][]*ast.TypeParameter{}
	parameterNames := map[string]bool{}
	bind := func(params []*ast.TypeParameter) {
		for _, param := range params {
			if param != nil && param.Name != nil {
				parameterNames[param.Name.Value] = true
			}
		}
	}
	declare := func(name *ast.Identifier, params []*ast.TypeParameter) {
		bind(params)
		if name == nil || name.Value == "" {
			return
		}
		if _, exists := declared[name.Value]; !exists {
			declared[name.Value] = params // a second declaration of the name is reported as one
		}
	}
	if program != nil {
		for _, stmt := range program.Statements {
			switch d := stmt.(type) {
			case *ast.ADTType:
				if d != nil {
					declare(d.Name, d.TypeParams)
				}
			case *ast.InterfaceType:
				if d != nil {
					declare(d.Name, d.TypeParams)
				}
			case *ast.FunctionStatement:
				if d != nil {
					bind(d.TypeParams)
				}
			case *ast.PackageStatement:
				if d != nil {
					bind(d.TypeParams)
				}
			}
		}
	}
	if set := tc.refinementTemplateSet; set != nil {
		for _, template := range set.templates {
			if template != nil {
				declare(template.Name, template.TypeParams)
			}
		}
	}
	tc.typeArguments.declared = declared
	tc.typeArguments.parameterNames = parameterNames
}

// declaredTypeParameters reports how many arguments the type called name
// takes. params is nil when only the count is known.
func (tc *TypeChecker) declaredTypeParameters(name string) (count int, params []*ast.TypeParameter, declared bool) {
	if params, ok := tc.typeArguments.declared[name]; ok {
		return len(params), params, true
	}
	// A declaration checked outside CheckProgram's first pass: a record
	// template or a sum type a block declares, and the abstract type of a
	// sealed import, which shares its underlying sum type's definition
	// (modules.go).
	if template, ok := tc.recordTemplates[name]; ok && template != nil {
		return len(template.TypeParams), template.TypeParams, true
	}
	if def, ok := tc.adtTypes[name]; ok && def != nil {
		return len(def.TypeParams), nil, true
	}
	return 0, nil, false
}

// checkTypeArguments holds one written type to the declarations it names
// (docs/spec/20-types.md section 11.0a) and reports whether the resolver may
// read it. An expression that fails was reported, once, where it is
// written; the resolver then answers nil, as for any type it cannot read.
func (tc *TypeChecker) checkTypeArguments(expr ast.Expression) bool {
	switch e := expr.(type) {
	case *ast.Identifier:
		return tc.checkUnappliedTypeName(e)
	case *ast.IndexExpression:
		if e.Dot || tc.typeArguments.applied[e] {
			return true
		}
		head, args, application := tc.typeApplicationSyntax(e)
		if !application {
			// [N]T, []T and [*]T. The element is held here, not left to
			// the resolver's own descent: the record-template lookup reads
			// across the brackets, so `[4]Pair[u8]` would be `Pair[u8, 4]`.
			if e.Left == nil {
				return true
			}
			return tc.checkTypeArguments(e.Left)
		}
		if head == nil {
			return true
		}
		return tc.checkTypeApplication(e, head, args)
	}
	return true
}

// typeApplicationSyntax decodes `Name[A, B]` into its head and arguments.
// application is false for array, view and span syntax. A node the type
// parser built says which it is. A node built elsewhere (an argument parsed
// as a value, `size_of[Box[u8]]()`, or one a compiler pass assembled) does
// not, and is read as the resolver reads it: the view and span markers are
// array syntax, and `Name[4]` is an application when a declaration of Name
// takes that many arguments and the array `[4]Name` otherwise.
func (tc *TypeChecker) typeApplicationSyntax(e *ast.IndexExpression) (head *ast.Identifier, args []ast.Expression, application bool) {
	if e.TypeForm == ast.IndexArrayType || e.Index == nil {
		return nil, nil, false
	}
	written := e.TypeForm == ast.IndexGenericType
	if marker, isName := e.Index.(*ast.Identifier); !written && isName && (marker.Value == "" || marker.Value == "*") {
		return nil, nil, false
	}
	var current ast.Expression = e
	for head == nil {
		switch node := current.(type) {
		case *ast.Identifier:
			if node.Value == "" {
				return nil, nil, true
			}
			head = node
		case *ast.IndexExpression:
			if node.Dot || node.TypeForm == ast.IndexArrayType || node.Index == nil {
				return nil, nil, true // not a named type applied: nothing to hold it to
			}
			if marker, isName := node.Index.(*ast.Identifier); node.TypeForm != ast.IndexGenericType && isName && (marker.Value == "" || marker.Value == "*") {
				return nil, nil, true
			}
			args = append(args, node.Index)
			current = node.Left
		default:
			return nil, nil, true
		}
	}
	for i, j := 0, len(args)-1; i < j; i, j = i+1, j-1 {
		args[i], args[j] = args[j], args[i]
	}
	if _, length := e.Index.(*ast.IntegerLiteral); length && !written {
		if count, _, declared := tc.declaredTypeParameters(head.Value); !declared || count != len(args) {
			return nil, nil, false
		}
	}
	return head, args, true
}

// checkUnappliedTypeName rejects the name of a generic type written without
// arguments: `Option` alone is not a type.
func (tc *TypeChecker) checkUnappliedTypeName(name *ast.Identifier) bool {
	if name.Value == "" || tc.typeArguments.applied[name] {
		return true
	}
	if name.Token.Line <= 0 {
		// Spelled by the compiler from a type it inferred (the substituted
		// argument of a specialization), not written: no annotation is
		// there to report, and what the resolver makes of the name is
		// unchanged.
		return true
	}
	count, params, declared := tc.declaredTypeParameters(name.Value)
	if !declared || count == 0 {
		return true
	}
	if _, bound := tc.env.GetType(name.Value); bound || tc.typeArguments.parameterNames[name.Value] {
		// A binding of this name is in scope, a function's own type
		// parameter most often, and it is what the resolver reads; where
		// parameters are unbound, a parameter of this spelling may be meant.
		return true
	}
	if tc.isRefinementTemplate(name.Value) {
		return tc.reportTypeArguments(name, name, CodeRefinementShape, "refinement %s takes %d constant argument(s), got 0", name.Value, count)
	}
	return tc.reportTypeArguments(name, name, CodeTypeArguments, "%s takes %s%s, got none", name.Value, typeArgumentCount(count), declaredSpelling(name.Value, count, params))
}

// checkTypeApplication holds the application head[args...] to the
// declaration of head: one argument for each parameter, a type for a type
// parameter and an integer constant for a const parameter.
func (tc *TypeChecker) checkTypeApplication(node *ast.IndexExpression, head *ast.Identifier, args []ast.Expression) bool {
	name := head.Value
	count, params, declared := tc.declaredTypeParameters(name)
	what, detail, note := name, "", ""
	if declared {
		detail = declaredSpelling(name, count, params)
		if record, carriesRegion := tc.env.RegionRecord(name); carriesRegion && len(record.Regions) > 0 {
			// Region arguments were erased where the enclosing function
			// declares the region (regions.go); one that reaches this point
			// names no such region.
			note = fmt.Sprintf("; its region parameter %s is given only where the enclosing function declares that region (docs/spec/50-borrowing.md section 8c)", strings.Join(record.Regions, ", "))
		}
	} else {
		switch bound, isBound := tc.env.GetType(name); {
		case name == "Atomic" || name == "Buffer" || strings.Contains(name, "."):
			// Forms the resolver checks itself (gadt.go, ffi.go), and
			// library-qualified names such as c.Fn.
			return true
		case name == "Str":
			count, detail = 1, ", an encoding tag (Str[Utf8])"
		case name == "View" || name == "Span":
			count, detail = 2, fmt.Sprintf(", an element type and a region (%s[T, R])", name)
		case isBound:
			if _, isParameter := bound.(*TypeVar); isParameter {
				what = "type parameter " + name
			}
		case builtinTypeNames[name]:
		case tc.namesAType(name):
			return true // a type the checker knows without its parameters
		case tc.typeArguments.parameterNames[name]:
			what = "type parameter " + name
		default:
			// The head names no type: reported with the other unknown
			// names once the whole program is checked (unknown_types.go).
			tc.noteUnresolvedTypeName(head)
			return true
		}
	}
	refinement := declared && tc.isRefinementTemplate(name)
	if len(args) != count {
		if refinement {
			return tc.reportTypeArguments(head, node, CodeRefinementShape, "refinement %s takes %d constant argument(s), got %d", name, count, len(args))
		}
		if length, isLength := args[0].(*ast.IntegerLiteral); isLength && count == 0 && len(args) == 1 && note == "" {
			// `u8[4]` used to be read as the array it resembles.
			note = fmt.Sprintf("; an array of %d is written [%d]%s", length.Value, length.Value, name)
		}
		return tc.reportTypeArguments(head, node, CodeTypeArguments, "%s takes %s%s, got %d%s", what, typeArgumentCount(count), detail, len(args), note)
	}
	constant := false
	for i, arg := range args {
		kind := tc.typeArgumentKind(arg)
		constant = constant || kind == constantArgument
		if i >= len(params) || params[i] == nil || params[i].Name == nil {
			continue
		}
		param := params[i]
		switch {
		case isConstParameter(param) && kind == typeArgument && refinement:
			return tc.reportTypeArguments(head, node, CodeRefinementShape, "refinement %s: argument %s for %s must be an integer literal", name, arg.String(), param.Name.Value)
		case isConstParameter(param) && kind == typeArgument:
			return tc.reportTypeArguments(head, node, CodeTypeArguments, "%s: const parameter %s takes an integer constant of kind %s, got type %s", name, param.Name.Value, constParameterKind(param), arg.String())
		case !isConstParameter(param) && kind == constantArgument:
			return tc.reportTypeArguments(head, node, CodeTypeArguments, "%s: type parameter %s takes a type, got constant %s", name, param.Name.Value, arg.String())
		}
	}
	if constant {
		if tc.typeArguments.applied == nil {
			tc.typeArguments.applied = map[ast.Expression]bool{}
		}
		var current ast.Expression = node
		for current != nil {
			tc.typeArguments.applied[current] = true
			inner, isIndex := current.(*ast.IndexExpression)
			if !isIndex {
				break
			}
			current = inner.Left
		}
	}
	return true
}

const (
	unknownArgument  = iota // a name that may be a parameter of the enclosing declaration
	typeArgument            // syntax or a name that can only be a type
	constantArgument        // an integer literal
)

// typeArgumentKind classifies one argument of an application. A name is a
// type only when a type declaration or the language gives it and no
// declaration binds it as a parameter: the const parameter of an enclosing
// generic function is a name too, bound like its type parameters while a
// signature is read and unbound where a template is read for a contract.
func (tc *TypeChecker) typeArgumentKind(arg ast.Expression) int {
	switch a := arg.(type) {
	case *ast.IntegerLiteral:
		return constantArgument
	case *ast.Identifier:
		if bound, isBound := tc.env.GetType(a.Value); isBound {
			if _, isParameter := bound.(*TypeVar); isParameter {
				return unknownArgument
			}
		}
		if tc.typeArguments.parameterNames[a.Value] {
			return unknownArgument
		}
		if builtinTypeNames[a.Value] {
			return typeArgument
		}
		if _, _, declared := tc.declaredTypeParameters(a.Value); declared {
			return typeArgument
		}
		if _, isRecord := tc.recordDecls[a.Value]; isRecord {
			return typeArgument
		}
		if _, isRefinement := tc.refinements[a.Value]; isRefinement {
			return typeArgument
		}
	case *ast.IndexExpression:
		if !a.Dot {
			return typeArgument
		}
	case *ast.FunctionTypeExpression, *ast.RecordLiteral:
		return typeArgument
	}
	return unknownArgument
}

// isRefinementTemplate reports a generic refinement, whose applications the
// specification refuses as OAK-T0602 (docs/spec/20-types.md section 12.1).
func (tc *TypeChecker) isRefinementTemplate(name string) bool {
	set := tc.refinementTemplateSet
	return set != nil && set.templates[name] != nil
}

// reportTypeArguments reports one ill-formed application and answers false:
// the expression is not a type. The report is at the head, the name the
// arguments are held to, or at the application when the head is a
// substituted name without a position; a site is reported once, however
// often the checker resolves it. The specialization of generic refinements
// reports through here too, for types and constructions alike
// (refinement_templates.go), so the two agree on what was said.
func (tc *TypeChecker) reportTypeArguments(head *ast.Identifier, node ast.Node, code, format string, args ...interface{}) bool {
	at := node
	if head != nil && head.Token.Line > 0 {
		at = head
	}
	if site, written := typeArgumentSiteOf(at); written {
		// The tokens of a specialization in a single-source build carry
		// its name where a package would stand (token.Token.Origin), and
		// every specialization of one template is the same site.
		if !tc.packagePaths[site.pkg] {
			site.pkg = ""
		}
		if tc.typeArguments.reported[site] {
			return false
		}
		if tc.typeArguments.reported == nil {
			tc.typeArguments.reported = map[typeArgumentSite]bool{}
		}
		tc.typeArguments.reported[site] = true
	}
	if code == CodeRefinementShape {
		tc.addTypeDiagnostic(at, code, fmt.Sprintf(format, args...))
	} else {
		tc.addCodedError(at, code, format, args...)
	}
	return false
}

// typeArgumentSiteOf is the key a diagnosed application is remembered
// under; written is false for syntax no source position names.
func typeArgumentSiteOf(at ast.Node) (site typeArgumentSite, written bool) {
	var position token.Token
	switch node := at.(type) {
	case *ast.Identifier:
		position = node.Token
	case *ast.IndexExpression:
		position = node.Token
	}
	if position.Line <= 0 {
		return typeArgumentSite{}, false
	}
	pkg, file := diagnostic.NodeOrigin(at)
	return typeArgumentSite{pkg: pkg, file: file, line: position.Line, column: position.Column}, true
}

// typeApplicationHead is the name an application applies: Name in
// Name[A][B], nil when the innermost operand is not a name.
func typeApplicationHead(node *ast.IndexExpression) *ast.Identifier {
	var current ast.Expression = node
	for {
		inner, isIndex := current.(*ast.IndexExpression)
		if !isIndex {
			break
		}
		current = inner.Left
	}
	head, _ := current.(*ast.Identifier)
	return head
}

// typeArgumentCount spells how many arguments a declaration takes.
func typeArgumentCount(count int) string {
	switch count {
	case 0:
		return "no type arguments"
	case 1:
		return "1 type argument"
	}
	return fmt.Sprintf("%d type arguments", count)
}

// declaredSpelling renders a generic declaration's head, ` (Ring[T, N:
// u32])`, for the message; empty for a type that takes no arguments and
// for one whose parameters are known by count alone.
func declaredSpelling(name string, count int, params []*ast.TypeParameter) string {
	if count == 0 || len(params) != count {
		return ""
	}
	spelled := make([]string, 0, len(params))
	for _, param := range params {
		if param == nil || param.Name == nil {
			return ""
		}
		spelled = append(spelled, param.String())
	}
	return fmt.Sprintf(" (%s[%s])", name, strings.Join(spelled, ", "))
}
