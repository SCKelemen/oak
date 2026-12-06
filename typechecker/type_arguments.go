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
	// instantiate that ends in a constant as an array of its head, and
	// resolves the head alone; that reading is not a second use of the
	// name.
	applied map[ast.Expression]bool
	// templateRegions marks the applications of View and Span, in the
	// types a generic declaration writes, whose second argument is one of
	// that declaration's own parameters (`f[T]: (v: View[T, T])`, the
	// payload `Data: View[u8, R]` of `Msg[R]`). Such an application is not
	// an instance: the one it becomes is judged when the declaration is
	// instantiated (checkRegionArgument).
	templateRegions map[*ast.IndexExpression]bool
	// templateRegionSites are where those applications are written. The
	// instance of a template is written by the template, at the same
	// place, and holds an argument of the instantiation where the
	// template holds its parameter.
	templateRegionSites map[typeArgumentSite]bool
	// constParameterSums maps each sum type declared with a const parameter
	// to the first one (`Slot[N: u32]: type = | Full: [N]u8 | Empty`). No
	// lane makes an instance of such a sum, so no application of it is a
	// type (checkTypeApplication).
	constParameterSums map[string]*ast.TypeParameter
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

// builtinTypeConstructors are the type constructors the resolver knows
// without a declaration. Each makes a type of its arguments and is no type
// alone; checkTypeApplication says what each takes.
var builtinTypeConstructors = map[string]bool{
	"Atomic": true, "Buffer": true, "Str": true, "View": true, "Span": true,
}

// namesWithoutDeclaration is every name the resolver gives a meaning in a
// type without a declaration of it: the builtin types, the builtin type
// constructors and the encoding tags Str takes
// (docs/spec/70-strings.md section 3). The resolver reads these names
// where it meets them; TestBuiltinTypeNamesAreWhatTheResolverKnows asks it
// about every name its sources spell and holds this table to the answers,
// both ways. A custody state of Buffer is not among them: any name may be
// one, so it is told by its place (BufferCustodyState).
var namesWithoutDeclaration = func() map[string]bool {
	names := map[string]bool{}
	for _, table := range []map[string]bool{builtinTypeNames, builtinTypeConstructors, stringEncodings} {
		for name := range table {
			names[name] = true
		}
	}
	return names
}()

// BuiltinTypeName reports whether the resolver gives name a meaning in a
// type without a declaration of it. A pass that reads the names of a type
// before the checker runs asks here, so that it keeps no list of its own
// to fall behind this one (compiler/unqualified.go).
func BuiltinTypeName(name string) bool {
	return namesWithoutDeclaration[name]
}

// BuiltinType reports whether name, written alone where a type stands, is
// a builtin type: one of the names the resolver asks before it asks the
// declarations of the program (parseTypeExpression). A program may declare
// a type under such a name, and the name written as a type is the builtin
// all the same (docs/spec/20-types.md section 11.0c; whether a declaration
// may take such a name is not settled). A stage that places or spells a
// type by the name it is written with asks here before it looks for a
// declaration of the name, so that it reads what the checker read: the
// layout model (compiler/layout_queries.go) and the C backend's placement
// of a field and of a payload (codegen/records.go).
func BuiltinType(name string) bool {
	return builtinTypeNames[name]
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
	constParameterSums := map[string]*ast.TypeParameter{}
	templates := templateRegionMarks{nodes: map[*ast.IndexExpression]bool{}, sites: map[typeArgumentSite]bool{}}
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
					if param := constParameterOfSum(d); param != nil && d.Name != nil {
						if _, exists := constParameterSums[d.Name.Value]; !exists {
							constParameterSums[d.Name.Value] = param
						}
					}
					templates.mark(d.TypeParams, declaredTypesOf(d)...)
				}
			case *ast.InterfaceType:
				if d != nil {
					declare(d.Name, d.TypeParams)
					templates.mark(d.TypeParams, methodTypesOf(d)...)
				}
			case *ast.FunctionStatement:
				if d != nil {
					bind(d.TypeParams)
					templates.mark(d.TypeParams, signatureTypesOf(d)...)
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
	tc.typeArguments.constParameterSums = constParameterSums
	tc.typeArguments.templateRegions = templates.nodes
	tc.typeArguments.templateRegionSites = templates.sites
}

// noteTemplateRegions marks the template applications of a type
// declaration that collectDeclaredTypeParameters did not see: one that a
// block declares.
func (tc *TypeChecker) noteTemplateRegions(decl *ast.ADTType) {
	if decl == nil || len(decl.TypeParams) == 0 {
		return
	}
	if tc.typeArguments.templateRegions == nil {
		tc.typeArguments.templateRegions = map[*ast.IndexExpression]bool{}
	}
	if tc.typeArguments.templateRegionSites == nil {
		tc.typeArguments.templateRegionSites = map[typeArgumentSite]bool{}
	}
	templateRegionMarks{nodes: tc.typeArguments.templateRegions, sites: tc.typeArguments.templateRegionSites}.mark(decl.TypeParams, declaredTypesOf(decl)...)
}

// signatureTypesOf lists the types a function's signature writes.
func signatureTypesOf(fn *ast.FunctionStatement) []ast.Expression {
	types := make([]ast.Expression, 0, len(fn.Parameters)+2)
	if fn.Receiver != nil {
		types = append(types, fn.Receiver.Type)
	}
	for _, parameter := range fn.Parameters {
		if parameter != nil {
			types = append(types, parameter.Type)
		}
	}
	return append(types, fn.ReturnType)
}

// methodTypesOf lists the types an interface's method signatures write.
func methodTypesOf(decl *ast.InterfaceType) []ast.Expression {
	var types []ast.Expression
	for _, method := range decl.Methods {
		if method == nil {
			continue
		}
		types = append(types, method.ReceiverType)
		for _, parameter := range method.Parameters {
			if parameter != nil {
				types = append(types, parameter.Type)
			}
		}
		types = append(types, method.ReturnType)
	}
	return types
}

// declaredTypesOf lists the types a type declaration writes: the payloads
// of a sum type and the fields of a record.
func declaredTypesOf(decl *ast.ADTType) []ast.Expression {
	var types []ast.Expression
	for _, variant := range decl.Variants {
		if variant == nil {
			continue
		}
		types = append(types, variant.Payload)
		if record, isRecord := variant.Literal.(*ast.RecordLiteral); isRecord {
			types = append(types, record)
		}
	}
	return types
}

// templateSite is the key a template application's place is remembered
// under: the file and the position. The clone that a specialization checks
// keeps the template's positions, and in the root package its tokens name
// the specialization where the template's name no package
// (genericfn.go, stampSemanticContext), so the package is left out.
func templateSite(site typeArgumentSite) typeArgumentSite {
	site.pkg = ""
	return site
}

// templateRegionMarks are the two tables of template applications: the
// nodes, and where they are written.
type templateRegionMarks struct {
	nodes map[*ast.IndexExpression]bool
	sites map[typeArgumentSite]bool
}

// mark records, among the applications of View and Span that the given
// types write at any depth, those whose second argument names one of
// params: an application to the parameters of the generic declaration that
// writes it.
func (marks templateRegionMarks) mark(params []*ast.TypeParameter, types ...ast.Expression) {
	own := map[string]bool{}
	for _, param := range params {
		if param != nil && param.Name != nil {
			own[param.Name.Value] = true
		}
	}
	if len(own) == 0 {
		return
	}
	var walk func(expr ast.Expression)
	walk = func(expr ast.Expression) {
		switch e := expr.(type) {
		case *ast.IndexExpression:
			if e == nil {
				return
			}
			if head, args, application := lenientFlattenApplication(e); application && (head == "View" || head == "Span") && len(args) == 2 {
				if region, isName := args[1].(*ast.Identifier); isName && own[region.Value] {
					marks.nodes[e] = true
					if site, written := typeArgumentSiteOf(typeApplicationHead(e)); written {
						marks.sites[templateSite(site)] = true
					}
				}
			}
			walk(e.Left)
			if !e.Dot {
				walk(e.Index)
			}
		case *ast.FunctionTypeExpression:
			if e == nil {
				return
			}
			for _, parameter := range e.Parameters {
				walk(parameter)
			}
			walk(e.Return)
		case *ast.RecordLiteral:
			if e == nil {
				return
			}
			for _, field := range e.FieldOrder {
				walk(field.Value)
			}
		case *ast.InfixExpression:
			if e == nil {
				return
			}
			walk(e.Left)
			walk(e.Right)
		}
	}
	for _, typ := range types {
		walk(typ)
	}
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
	takesRegion := false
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
			takesRegion = true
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
	if takesRegion && !tc.checkRegionArgument(node, head, args) {
		return false
	}
	constant, instance := false, false
	for i, arg := range args {
		kind := tc.typeArgumentKind(arg)
		constant = constant || kind == constantArgument
		if i >= len(params) || params[i] == nil || params[i].Name == nil {
			// Parameters known by count alone: a constant is taken to be
			// for a const parameter.
			instance = instance || kind == constantArgument
			continue
		}
		param := params[i]
		instance = instance || (isConstParameter(param) && kind == constantArgument)
		switch {
		case isConstParameter(param) && kind == typeArgument && refinement:
			return tc.reportTypeArguments(head, node, CodeRefinementShape, "refinement %s: argument %s for %s must be an integer literal", name, arg.String(), param.Name.Value)
		case isConstParameter(param) && kind == typeArgument:
			return tc.reportTypeArguments(head, node, CodeTypeArguments, "%s: const parameter %s takes an integer constant of kind %s, got type %s", name, param.Name.Value, constParameterKind(param), arg.String())
		case !isConstParameter(param) && kind == constantArgument:
			return tc.reportTypeArguments(head, node, CodeTypeArguments, "%s: type parameter %s takes a type, got constant %s", name, param.Name.Value, arg.String())
		}
	}
	if param := tc.typeArguments.constParameterSums[name]; declared && instance && param != nil && param.Name != nil {
		// The arguments match the declaration, the declaration is a sum
		// type with a const parameter, and the application gives that
		// parameter a constant: it names an instance. The specification
		// gives a record's const parameter an instance (docs/spec/20-types.md
		// section 11.0) and says nothing of a sum's, and no lane makes one:
		// the resolver read `Slot[8]` as the array `[8]Slot`. Until that is
		// settled the application is not a type, for any command. An
		// application to the parameters of an enclosing template, `Slot[N]`,
		// is not an instance (docs/spec/30-adts-patterns.md section 1a) and
		// is read as before; the instance it becomes is judged here when
		// the template is instantiated.
		return tc.reportTypeArguments(head, node, CodeConstParameterNotTaken,
			"%s: const parameter %s of the sum type %s takes no argument: whether a sum type has const parameters is not settled, and no instance of one is made (docs/spec/20-types.md section 11.0); a record takes one, %s: type = struct { ... }",
			writtenType(node), param.Name.Value, name, declarationHead(name, params))
	}
	// A constant is within the kind of the value parameter that takes it
	// (docs/spec/20-types.md section 11.0), here as at a call: this is
	// where a type application gives the argument, in every position a
	// type is written in. A generic refinement holds its own
	// (refinementApplication, OAK-T0602).
	if !refinement {
		for i, arg := range args {
			literal, isLiteral := arg.(*ast.IntegerLiteral)
			if !isLiteral || i >= len(params) || params[i] == nil || params[i].Name == nil || !isConstParameter(params[i]) {
				continue
			}
			if !tc.holdApplicationArgument(node, head, literal, params[i]) {
				return false
			}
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

// holdApplicationArgument holds the constant an application gives a value
// parameter to the parameter's kind (holdValueArgument) and reports whether
// it fits. An argument outside the kind is reported where it is given: at
// the literal the application writes, or, where the application hands on
// a parameter of the generic declaration around it (the literal of an
// instance has no place), at the application in that declaration. The
// checker resolves one type expression several times, and every
// specialization of a template is the same site, so a site is reported
// once (reportTypeArguments).
func (tc *TypeChecker) holdApplicationArgument(node *ast.IndexExpression, head *ast.Identifier, literal *ast.IntegerLiteral, param *ast.TypeParameter) bool {
	constant := valueArgumentOf(literal)
	if tc.valueArgumentFits(constant, constParameterKind(param)) {
		return true
	}
	var at ast.Node = node
	switch {
	case literal.Token.Line > 0:
		at = literal
	case head.Token.Line > 0:
		at = head
	}
	if tc.claimTypeArgumentSite(at) {
		tc.holdValueArgument(at, head.Value, param, constant)
	}
	return false
}

// checkRegionArgument holds the second argument of View[T, R] and Span[T, R]
// to a region (docs/spec/50-borrowing.md section 8c). Regions are erased
// before any type is resolved (regions.go): where the enclosing function or
// record declares R and uses it only as a region, View[T, R] is []T by the
// time a type is read. An application that reaches the resolver therefore
// has something else in the region's place. A type or a constant there, or
// a parameter of some other declaration, names no type: it used to resolve
// to a generic type called View that nothing declares, and reached the C
// compiler as oak_View_u8_u32.
//
// A parameter of the generic declaration that writes the application is
// not judged here. `f[T]: (v: View[T, T])` and the payload `Data: View[u8,
// R]` of `Msg[R]` are templates, read as they were before this check: no
// lane emits one. The instance a template makes has a type or a constant
// in the region's place. The interpreter never builds that payload, and
// `m: Msg[u8] = .End` is a value it evaluates, so the instance is a
// restriction of the compiled lanes (docs/spec/90-backend.md section 5b):
// a compilation held to the code generator refuses it where the template
// writes it, and the type is read as before. Whether a sum type may carry a
// region is not settled, and this decides nothing about it.
//
// View and Span are the only types the language gives a region parameter. A
// record that carries a region takes one where its declaration lists it,
// and what stands in that place is held to the record's remaining
// parameters (checkTypeApplication).
func (tc *TypeChecker) checkRegionArgument(node *ast.IndexExpression, head *ast.Identifier, args []ast.Expression) bool {
	if tc.typeArguments.templateRegions[node] {
		return true
	}
	name, element, region := head.Value, args[0], args[1]
	plain := "[]"
	if name == "Span" {
		plain = "[*]"
	}
	var what string
	switch tc.typeArgumentKind(region) {
	case constantArgument:
		what = "is a constant"
	case typeArgument:
		what = "is a type"
	default:
		given, isName := region.(*ast.Identifier)
		if !isName {
			what = "is not a region"
			break
		}
		bound, isBound := tc.env.GetType(given.Value)
		_, isParameter := bound.(*TypeVar)
		switch {
		case isBound && isParameter:
			// A parameter in scope: a template is being read.
			return true
		case isBound:
			what = "is a type"
		case tc.typeArguments.parameterNames[given.Value]:
			// A parameter of some other declaration, which the report
			// of unknown names passes over (unknown_types.go).
			what = "is a type parameter of another declaration and no region where this type is written"
		default:
			// A name that nothing declares is reported with the other
			// unknown names once the program is checked.
			return true
		}
	}
	const format = "%s[%s, %s]: %s %s; the second argument of %s[T, R] is a region, a type parameter that the enclosing function or record declares and uses only as a region (docs/spec/50-borrowing.md section 8c); without a region the type is written %s%s"
	spelled := []interface{}{name, writtenType(element), writtenType(region), writtenType(region), what, name, plain, writtenType(element)}
	site, written := typeArgumentSiteOf(head)
	if !written || !tc.typeArguments.templateRegionSites[templateSite(site)] {
		return tc.reportTypeArguments(head, node, CodeTypeArguments, format, spelled...)
	}
	// The instance of a template.
	if !tc.CompiledLaneChecks() || tc.typeArguments.reported[site] {
		return true
	}
	if tc.typeArguments.reported == nil {
		tc.typeArguments.reported = map[typeArgumentSite]bool{}
	}
	tc.typeArguments.reported[site] = true
	d := diagnostic.NewDiagnosticFromNodeWithCode(head, "typechecker", CodeTypeArguments,
		fmt.Sprintf("[type error] "+format+"; this is the instance that a generic declaration's own parameter makes here, which no compiled lane represents (docs/spec/90-backend.md section 5b)", spelled...))
	tc.noteCompiledLaneRefusal(d)
	tc.diagnostics.AddDiagnostic(d)
	return true
}

// writtenType spells a type expression as source writes it. An application
// that the expression parser built, the argument of `size_of[Slot[8]]()`,
// prints with parentheses around it, which no type has.
func writtenType(expr ast.Expression) string {
	if expr == nil {
		return ""
	}
	if application, isIndex := expr.(*ast.IndexExpression); isIndex && !application.Dot && application.TypeForm != ast.IndexArrayType {
		// lenientFlattenApplication refuses the view and span markers.
		if head, args, ok := lenientFlattenApplication(application); ok && len(args) > 0 {
			spelled := make([]string, len(args))
			for i, arg := range args {
				spelled[i] = writtenType(arg)
			}
			return head + "[" + strings.Join(spelled, ", ") + "]"
		}
	}
	return expr.String()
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
	if !tc.claimTypeArgumentSite(at) {
		return false
	}
	if code == CodeRefinementShape {
		tc.addTypeDiagnostic(at, code, fmt.Sprintf(format, args...))
	} else {
		tc.addCodedError(at, code, format, args...)
	}
	return false
}

// claimTypeArgumentSite reports whether nothing was reported yet where at
// is written, and remembers that something is now. Syntax no source
// position names is no site, and is always reported.
func (tc *TypeChecker) claimTypeArgumentSite(at ast.Node) bool {
	site, written := typeArgumentSiteOf(at)
	if !written {
		return true
	}
	// The tokens of a specialization in a single-source build carry its
	// name where a package would stand (token.Token.Origin), and every
	// specialization of one template is the same site.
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
	return true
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
	case *ast.IntegerLiteral:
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

// checkConstParameterOfSum judges the declaration of a sum type with a const
// parameter (`Slot[N: u32]: type = | Full: [N]u8 | Empty`).
//
// The specification gives const parameters to "a generic type" and then
// describes a record's instance alone (docs/spec/20-types.md section
// 11.0); the chapter on sum types speaks of type parameters only
// (docs/spec/30-adts-patterns.md sections 1a and 9). So whether a sum type
// has const parameters is not settled, and this does not settle it. What
// the lanes do today decides what is refused where:
//
//   - No lane makes an instance. `Slot[8]` was read as the array
//     `[8]Slot`, which checkTypeApplication now refuses for every command.
//   - The interpreter holds declarations and builds `Slot.Empty` as a value
//     of the declaration, so `oak prove` decides theorems that use it and
//     the REPL evaluates it. A check that generates nothing keeps the
//     declaration.
//   - The C backend emits a tagged union for each instantiation and has
//     none to emit here, so a compilation held to the code generator
//     refuses the declaration, where the parameter is written
//     (docs/spec/90-backend.md section 5b).
func (tc *TypeChecker) checkConstParameterOfSum(decl *ast.ADTType) {
	param := constParameterOfSum(decl)
	if param == nil || param.Name == nil || decl.Name == nil {
		return
	}
	// A sum type that a block declares is not in the table that
	// collectDeclaredTypeParameters built from the program's statements.
	if tc.typeArguments.constParameterSums == nil {
		tc.typeArguments.constParameterSums = map[string]*ast.TypeParameter{}
	}
	if _, known := tc.typeArguments.constParameterSums[decl.Name.Value]; !known {
		tc.typeArguments.constParameterSums[decl.Name.Value] = param
	}
	if !tc.CompiledLaneChecks() {
		return
	}
	title := fmt.Sprintf("sum type %s: const parameter %s: no compiled lane makes an instance of a sum type with a const parameter, and whether a sum type has one is not settled (docs/spec/20-types.md section 11.0, docs/spec/90-backend.md section 5b)",
		decl.Name.Value, param.Name.Value)
	d := diagnostic.NewDiagnosticFromNodeWithCode(param.Name, "typechecker", CodeConstParameterNotTaken, title)
	for _, earlier := range tc.Diagnostics() {
		if earlier.Code == CodeConstParameterNotTaken && earlier.Range == d.Range && earlier.Title == d.Title {
			return
		}
	}
	d.AddHelp(fmt.Sprintf("a record takes const parameters, `%s: type = struct { ... }`; a sum type takes type parameters, and a payload of a fixed length states it, `[8]u8`",
		declarationHead(decl.Name.Value, decl.TypeParams)))
	tc.noteCompiledLaneRefusal(d)
	tc.diagnostics.AddDiagnostic(d)
}

// declarationHead spells the head of a generic declaration, `Slot[N: u32]`.
func declarationHead(name string, params []*ast.TypeParameter) string {
	spelled := strings.TrimSuffix(strings.TrimPrefix(declaredSpelling(name, len(params), params), " ("), ")")
	if spelled == "" {
		return name
	}
	return spelled
}

// constParameterOfSum returns the first const parameter of a sum type's
// declaration, and nil for every other declaration: a record takes const
// parameters (docs/spec/20-types.md section 11.0), a refinement takes them
// (section 12.1), and a composition is a record. What remains is what
// checkADTType registers as a sum type, an alias among them.
func constParameterOfSum(decl *ast.ADTType) *ast.TypeParameter {
	if decl == nil || decl.Refinement != nil {
		return nil
	}
	if len(decl.Variants) == 1 && decl.Variants[0] != nil {
		switch literal := decl.Variants[0].Literal.(type) {
		case *ast.RecordLiteral:
			return nil
		case *ast.InfixExpression:
			if literal.Operator == "&" {
				return nil
			}
		}
	}
	for _, param := range decl.TypeParams {
		if isConstParameter(param) {
			return param
		}
	}
	return nil
}
