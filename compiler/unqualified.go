package compiler

import (
	"fmt"
	"reflect"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/typechecker"
)

// CodeUnqualifiedMember rejects an unqualified use of a name that is in scope
// only as a member of an imported package. A qualified import binds its alias
// and nothing else (docs/spec/83-modules.md sections 1 and 3.2), so the
// member is written `alias.member`; the diagnostic names the package and the
// spelling.
const CodeUnqualifiedMember = "OAK-M0117"

// A qualified import never widens the importer's unqualified namespace, so a
// bare `range_fits` in a program that imports bytes names nothing. Two
// passes turn that into a located diagnostic that says what to write:
//
//   - unqualifiedTypeDiagnostics, before type checking, covers type
//     positions. The checker reads an unknown name in a signature as a
//     nominal type to be declared elsewhere and reports nothing, so the
//     position is decided here, from the declarations of the whole program.
//   - explainUnqualifiedNames, after type checking, covers every other
//     position: the checker has already found the name unbound, with the
//     compiler's builtins and the prelude accounted for, and its diagnostic
//     is restated with the package and the qualified spelling.
//
// Neither pass resolves anything. A name the program declares, binds, or
// takes as a type parameter is never reported, whatever a package exports.

// memberSuggestion is one way to spell a member that is not in scope.
type memberSuggestion struct {
	// Spelling is `alias.member`.
	Spelling string
	// Package is the import path as written.
	Package string
}

// importedSpellings lists the qualified spellings of name through the
// qualified imports of the using package, in alias order. kinds restricts the
// member kinds considered (nil admits every kind).
func importedSpellings(info *ModuleInfo, using, name string, kinds map[modules.MemberKind]bool) []memberSuggestion {
	if info == nil {
		return nil
	}
	if using == "" {
		using = info.RootPackage
	}
	var found []memberSuggestion
	for _, qualifier := range info.Qualifiers[using] {
		member, declared := info.Exports[qualifier.Package][name]
		if !declared || !member.Exported || (kinds != nil && !kinds[member.Kind]) {
			continue
		}
		if qualifier.Sealed != nil && !qualifier.Sealed[name] {
			continue
		}
		found = append(found, memberSuggestion{Spelling: qualifier.Alias + "." + name, Package: qualifier.Display})
	}
	return found
}

// importableSpellings lists the standard library packages that export name
// and that the using package does not import, as the import to add and the
// spelling it gives.
func importableSpellings(info *ModuleInfo, using, name string, kinds map[modules.MemberKind]bool) []memberSuggestion {
	imported := map[string]bool{}
	if info != nil {
		if using == "" {
			using = info.RootPackage
		}
		for _, qualifier := range info.Qualifiers[using] {
			imported[qualifier.Package] = true
		}
	}
	var found []memberSuggestion
	for _, export := range stdlibExporters(name) {
		if imported[export.Package] || (kinds != nil && !kinds[export.Kind]) {
			continue
		}
		found = append(found, memberSuggestion{Spelling: modules.LastSegment(export.Package) + "." + name, Package: export.Package})
	}
	return found
}

// joinAlternatives renders "a", "a or b", "a, b or c".
func joinAlternatives(items []string, conjunction string) string {
	switch len(items) {
	case 0:
		return ""
	case 1:
		return items[0]
	}
	return strings.Join(items[:len(items)-1], ", ") + " " + conjunction + " " + items[len(items)-1]
}

// suggestionLists splits suggestions into package names and spellings,
// keeping at most three so a common name stays readable.
func suggestionLists(suggestions []memberSuggestion) (packages, spellings []string) {
	const limit = 3
	for i, suggestion := range suggestions {
		if i == limit {
			break
		}
		packages = append(packages, suggestion.Package)
		spellings = append(spellings, suggestion.Spelling)
	}
	return packages, spellings
}

// unqualifiedMemberDiagnostic builds OAK-M0117 for a name that the using
// package's imports export.
func unqualifiedMemberDiagnostic(id *ast.Identifier, suggestions []memberSuggestion) *diagnostic.Diagnostic {
	packages, spellings := suggestionLists(suggestions)
	verb, noun := "exports", "package"
	if len(packages) > 1 {
		verb, noun = "export", "packages"
	}
	title := fmt.Sprintf("%s is not in scope: the imported %s %s %s it; write %s", id.Value, noun, joinAlternatives(packages, "and"), verb, joinAlternatives(spellings, "or"))
	d := locatedModuleDiagnostic(id, title)
	d.AddNote("a qualified import binds the package name only; its members are written alias.member (docs/spec/83-modules.md section 3.4)")
	if len(suggestions) == 1 {
		d.AddHelp(fmt.Sprintf("to use the name unqualified, import it by name: { %s } := import(%q)", id.Value, suggestions[0].Package))
	}
	return d
}

// importableMemberDiagnostic builds OAK-M0117 for an undeclared type name
// that standard library packages the program does not import export.
func importableMemberDiagnostic(id *ast.Identifier, suggestions []memberSuggestion) *diagnostic.Diagnostic {
	d := locatedModuleDiagnostic(id, fmt.Sprintf("%s is not declared: %s", id.Value, importableAdvice(id.Value, suggestions)))
	d.AddNote("standard library members are never in scope unqualified; a package is imported by path and its members are written alias.member (docs/spec/83-modules.md section 9)")
	return d
}

// importableAdvice names the import to add and the spelling it gives.
func importableAdvice(name string, suggestions []memberSuggestion) string {
	packages, spellings := suggestionLists(suggestions)
	imports := make([]string, len(packages))
	for i, path := range packages {
		imports[i] = fmt.Sprintf("import(%q)", path)
	}
	noun, verb := "package", "exports"
	if len(packages) > 1 {
		noun, verb = "packages", "export"
	}
	return fmt.Sprintf("the standard library %s %s %s %s; add %s and write %s", noun, joinAlternatives(packages, "and"), verb, name, joinAlternatives(imports, "or"), joinAlternatives(spellings, "or"))
}

// locatedModuleDiagnostic is a module-family diagnostic at an identifier. The
// identifier's token carries its package and file (section 7), so the
// diagnostic is located without the file in its title.
func locatedModuleDiagnostic(id *ast.Identifier, title string) *diagnostic.Diagnostic {
	return diagnostic.NewDiagnosticFromNodeWithCode(id, "compiler", CodeUnqualifiedMember, title)
}

// builtinTypeName reports a name that a type holds without a declaration
// of it; a package member of the same name never makes it an unqualified
// reference to that member. The names are the checker's own
// (typechecker.BuiltinTypeName): its builtin types, the constructors
// View, Span, Buffer, Str and Atomic, and the encodings of Str. This file
// once listed them itself and had the types alone, so a package that
// exported a type named View made `View[u8, R]` an error in every package
// that imported it. Two more names are not the checker's: `type`, the
// kind of a type member in a sealed signature
// (docs/spec/83-modules.md section 6.3), and `Self`, which that list held
// and no chapter defines.
func builtinTypeName(name string) bool {
	return name == "type" || name == "Self" || typechecker.BuiltinTypeName(name)
}

// custodyStates collects the identifiers that stand as the custody state
// of an owned buffer, the `S` of `Buffer[T, S]`. A state is a bare marker
// name and never a type (docs/spec/92-ffi.md section 2.8.5), `Host` or any
// name the program chooses, so no list can hold them: they are told by
// their place, as the checker reads it (typechecker.BufferCustodyState).
func custodyStates(program *ast.Program) map[*ast.Identifier]bool {
	states := map[*ast.Identifier]bool{}
	(&syntaxVisitor{expr: func(slot reflect.Value) {
		if expr, isExpression := slot.Interface().(ast.Expression); isExpression {
			if state := typechecker.BufferCustodyState(expr); state != nil {
				states[state] = true
			}
		}
	}}).walk(reflect.ValueOf(program), false)
	return states
}

var (
	adtTypeType         = reflect.TypeOf(ast.ADTType{})
	typeParameterType   = reflect.TypeOf(ast.TypeParameter{})
	functionLiteralType = reflect.TypeOf(ast.FunctionLiteral{})
	typeMemberKinds     = map[modules.MemberKind]bool{modules.KindType: true, modules.KindInterface: true}
)

// typeSlots calls visit on every type expression in declaration position: a
// parameter's, a variable's, a function's or literal's result, an interface
// method's, and the payloads and fields of a type declaration.
func typeSlots(v reflect.Value, visit func(reflect.Value)) {
	switch v.Kind() {
	case reflect.Interface, reflect.Pointer:
		if !v.IsNil() {
			typeSlots(v.Elem(), visit)
		}
	case reflect.Struct:
		t := v.Type()
		if t == tokenType {
			return
		}
		slot := func(name string) {
			if field := v.FieldByName(name); field.IsValid() {
				visit(field)
			}
		}
		switch t {
		case functionParamType, variableDeclType:
			slot("Type")
		case functionStmtType, functionLiteralType:
			slot("ReturnType")
		case interfaceMethodType:
			slot("ReceiverType")
			slot("ReturnType")
		case adtTypeType:
			// Every identifier of a type declaration's variants names a
			// type (or a constant argument): payloads, record field types.
			slot("Variants")
			return
		}
		for _, i := range syntaxFields(t) {
			typeSlots(v.Field(i), visit)
		}
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			typeSlots(v.Index(i), visit)
		}
	case reflect.Map:
		if v.Len() == 0 {
			return
		}
		iter := v.MapRange()
		for iter.Next() {
			typeSlots(iter.Value(), visit)
		}
	}
}

var (
	arrayLiteralType       = reflect.TypeOf(ast.ArrayLiteral{})
	functionTypeType       = reflect.TypeOf(ast.FunctionTypeExpression{})
	protocolDeclType       = reflect.TypeOf(ast.ProtocolDeclaration{})
	returnFieldContextType = reflect.TypeOf(ast.ReturnFieldContext{})
	tagDeclarationType     = reflect.TypeOf(ast.TagDeclaration{})
)

// typePlaces lists the fields of the syntax tree that hold a type, by the
// kind of node: the expressions the checker hands its resolver of types
// (typechecker, parseTypeExpression). A name written in one stands where
// a type stands. The other fields that can hold an expression hold a
// value, or a type by the form of their node (the element of an array
// type, the arguments of a type application, the fields of a record type
// written in place), which builtinTypesWrittenAlone reads.
// TestEveryFieldThatCanHoldATypeIsClassified holds every such field of
// the tree against this list, so that a field added to the tree is
// classified before a package reads it another way than one file does.
var typePlaces = map[reflect.Type][]string{
	functionParamType:      {"Type"},
	variableDeclType:       {"Type"},
	functionStmtType:       {"ReturnType"},
	functionLiteralType:    {"ReturnType"},
	interfaceMethodType:    {"ReceiverType", "ReturnType"},
	adtVariantType:         {"Payload", "Result"},
	bindingPatternType:     {"Ascribed"},
	returnFieldContextType: {"Annotation"},
	importStmtType:         {"Signature"},
	arrayLiteralType:       {"Type"},
	functionTypeType:       {"Parameters", "Return"},
	protocolDeclType:       {"Data"},
	tagDeclarationType:     {"Schema"},
}

// syntaxStructs calls visit on every node of the syntax under v, a node
// before what it holds.
func syntaxStructs(v reflect.Value, visit func(reflect.Value)) {
	switch v.Kind() {
	case reflect.Interface, reflect.Pointer:
		if !v.IsNil() {
			syntaxStructs(v.Elem(), visit)
		}
	case reflect.Struct:
		t := v.Type()
		if t == tokenType {
			return
		}
		visit(v)
		for _, i := range syntaxFields(t) {
			syntaxStructs(v.Field(i), visit)
		}
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			syntaxStructs(v.Index(i), visit)
		}
	case reflect.Map:
		if v.Len() == 0 {
			return
		}
		iter := v.MapRange()
		for iter.Next() {
			syntaxStructs(iter.Value(), visit)
		}
	}
}

// builtinTypesWrittenAlone collects the identifiers of a file that spell a
// builtin type and stand alone where a type stands. Such a name is the
// builtin type, whatever the program declares under it
// (docs/spec/20-types.md section 11.0c): the checker asks its builtin
// types before the declarations in scope. In a package that is not the
// root, and in a file that imports a name or opens a package, the names
// of declarations are rewritten before the checker reads them
// (elaborate), and the walk that rewrites them is handed an identifier
// without its place. It took a field written `u8` beside the package's
// `u8: type = u16 where value > 5` for the declaration, so that the field
// held 300 where the same declarations in one file are refused (requests
// note, D85). The walk asks this set first and leaves its identifiers as
// they are written.
//
// A type stands, by the node's place and without the checker, in the
// fields of the syntax tree that hold one (typePlaces): the type of a
// parameter and of a variable, the result of a function and of a function
// literal, an interface method's types, the payloads, results and field
// types of a type declaration, the type a `try` binding was declared
// with, the signature an import is sealed to, the fields of a protocol's
// data and of a tag's schema, and the parameters and the result of a
// function type, wherever one is written; wherever the parser read an
// array type or a type application (`[2]u8{ ... }`, `same[u8](x)`,
// `size_of[u8]()`), which it records on the node
// (ast.IndexExpression.TypeForm); and after the colon of a type
// parameter, where the name is the integer kind of a value parameter
// (`[N: u32]`): the checker asks those kinds by their spelling and takes
// any other name there for a requirement the program declares.
//
// A type written there is read through the forms the checker's resolver
// takes (typechecker, parseTypeExpression): a name; an array type, whose
// element stands alone; a type application, whose arguments do; a record
// type written in place (`{ row | held: u8 }`, a signature), whose field
// types do; and an intersection of such. The base of an application does
// not stand alone: beside `u8[T]: type = struct { v: T }`, `u8[u16]` is
// the declared record to the checker. The length of an array type is a
// constant and no type. A name that is called (`u8(x)`), the name of a
// record literal (`u8 { a: 1 }`) and the left of a member access
// (`u8.Second(3)`) are the declaration's own constructors, and are not in
// the set. The first form of this function read a name, an array type
// and an application and no other form, so that `(u8) -> u8`, `[N: u8]`
// and `{ row | held: u8 }` in a package were still the declaration's.
//
// One place the parser cannot tell: a single bracket after an expression
// is a subscript and a type argument alike (`a[i]`, `same[u8](x)`,
// `size_of[u8]()`). The second set holds an identifier that spells a
// builtin type and is the whole of such a bracket. The bracket of a
// layout query and of a reinterpreting cast holds a type by its form, and
// the builtin is meant there. Any other takes the spelling of the
// declaration in scope, as a subscript reads it, and the checker, which
// tells a generic function from a value that has elements, gives the
// builtin's spelling back where the bracket holds a type argument
// (typechecker, writtenWhereATypeStands).
//
// The third set holds an identifier that spells a builtin type and is
// called (`u8(x)`). A call of a refinement's name is the refinement's
// construction in every scope (section 12 of that chapter); beside any
// other declaration of the name the checker takes the builtin's
// conversion, where the type has one, and looks the name up where it has
// none.
//
// What an identifier of the second and the third set means beside a
// declaration of the package, or beside one it imports by name, is the
// reading's to say, which the root and every other package ask alike
// (compiler/builtin_shadow.go, ownReading).
func builtinTypesWrittenAlone(program *ast.Program) (alone, bracketed, called map[*ast.Identifier]bool) {
	alone, bracketed, called = map[*ast.Identifier]bool{}, map[*ast.Identifier]bool{}, map[*ast.Identifier]bool{}
	var mark func(expr ast.Expression)
	mark = func(expr ast.Expression) {
		switch e := expr.(type) {
		case *ast.Identifier:
			if e != nil && typechecker.BuiltinType(e.Value) {
				alone[e] = true
			}
		case *ast.IndexExpression:
			if e == nil || e.Dot {
				return
			}
			switch e.TypeForm {
			case ast.IndexArrayType:
				mark(e.Left)
			case ast.IndexGenericType:
				// `F[A][B]` is the parser's spelling of `F[A, B]`: the
				// inner node holds the base and the first argument.
				if inner, nested := e.Left.(*ast.IndexExpression); nested {
					mark(inner)
				}
				mark(e.Index)
			}
		case *ast.RecordLiteral:
			// A record type written in place: every field holds a type,
			// and a signature's shared member its definition
			// (docs/spec/83-modules.md section 6.3).
			if e == nil {
				return
			}
			for _, field := range e.FieldOrder {
				mark(field.Value)
				mark(field.Manifest)
			}
			for _, field := range e.Fields {
				mark(field)
			}
		case *ast.InfixExpression:
			if e != nil && e.Operator == "&" {
				mark(e.Left)
				mark(e.Right)
			}
		}
	}
	var place func(field reflect.Value)
	place = func(field reflect.Value) {
		if !field.IsValid() || !field.CanInterface() {
			return
		}
		if field.Kind() == reflect.Slice {
			for i := 0; i < field.Len(); i++ {
				place(field.Index(i))
			}
			return
		}
		if written, isExpression := field.Interface().(ast.Expression); isExpression {
			mark(written)
		}
	}
	syntaxStructs(reflect.ValueOf(program), func(node reflect.Value) {
		for _, name := range typePlaces[node.Type()] {
			place(node.FieldByName(name))
		}
		switch node.Type() {
		case adtVariantType:
			// A variant's literal is a tag's value (`Ok: 200`), or the
			// shape of a struct declaration and an intersection of
			// shapes, whose fields hold types.
			switch literal := node.FieldByName("Literal").Interface().(type) {
			case *ast.RecordLiteral:
				mark(literal)
			case *ast.InfixExpression:
				mark(literal)
			}
		case typeParameterType:
			// After the colon of a type parameter the checker asks the
			// integer kinds of a value parameter by their spelling
			// (`[N: u32]`), and takes any other name for a requirement
			// the program declares (typechecker.ConstParameterKind).
			if kind, isName := node.FieldByName("Constraint").Interface().(*ast.Identifier); isName && kind != nil && typechecker.ConstParameterKind(kind.Value) {
				alone[kind] = true
			}
		}
	})
	(&syntaxVisitor{expr: func(slot reflect.Value) {
		if call, isCall := slot.Interface().(*ast.InvocationExpression); isCall && call != nil {
			if callee, isName := call.Function.(*ast.Identifier); isName && callee != nil && typechecker.BuiltinType(callee.Value) {
				called[callee] = true
			}
			return
		}
		written, isIndex := slot.Interface().(*ast.IndexExpression)
		if !isIndex || written == nil || written.Dot {
			return
		}
		if written.TypeForm != ast.IndexValue {
			mark(written)
			return
		}
		if argument, isName := written.Index.(*ast.Identifier); isName && argument != nil && typechecker.BuiltinType(argument.Value) {
			bracketed[argument] = true
		}
	}}).walk(reflect.ValueOf(program), false)
	return alone, bracketed, called
}

// typeParameterNames collects every type and constant parameter name of the
// program: inside its declaration such a name is a binding, not a reference.
func typeParameterNames(program *ast.Program) map[string]bool {
	names := map[string]bool{}
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface, reflect.Pointer:
			if !v.IsNil() {
				walk(v.Elem())
			}
		case reflect.Struct:
			t := v.Type()
			if t == tokenType {
				return
			}
			if t == typeParameterType {
				if name, ok := v.FieldByName("Name").Interface().(*ast.Identifier); ok && name != nil {
					names[name.Value] = true
				}
			}
			for _, i := range syntaxFields(t) {
				walk(v.Field(i))
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		case reflect.Map:
			if v.Len() == 0 {
				return
			}
			iter := v.MapRange()
			for iter.Next() {
				walk(iter.Value())
			}
		}
	}
	walk(reflect.ValueOf(program))
	return names
}

// unqualifiedTypeDiagnostics reports type positions that name a type only an
// imported package declares (OAK-M0117). The name must be declared nowhere in
// the program — not by the using package, the prelude, a type parameter, or a
// local binding — so the position cannot denote anything; the diagnostic then
// names the qualified spelling. With library packages loaded, an undeclared
// type that only an unimported standard library package exports is reported
// the same way, naming the import to add. A name the checker knows without
// a declaration (builtinTypeName) and the custody state of a buffer
// (custodyStates) are never such positions: an export cannot change what
// they mean (docs/spec/83-modules.md section 3.4).
func unqualifiedTypeDiagnostics(tree *SyntaxTree) []*diagnostic.Diagnostic {
	info := tree.Modules
	if info == nil {
		return nil
	}
	declared := map[string]bool{}
	for _, stmt := range tree.Root.Statements {
		if name, _, _, _, _ := declarationMember(stmt); name != "" {
			declared[name] = true
		}
		if name := declarationName(stmt); name != "" {
			declared[name] = true
		}
	}
	var parameters, bound map[string]bool
	var custody map[*ast.Identifier]bool
	type site struct {
		pkg, file string
		rng       lsp.Range
		name      string
	}
	seen := map[site]bool{}
	var diags []*diagnostic.Diagnostic
	visitor := &syntaxVisitor{ident: func(id *ast.Identifier, label bool) {
		name := id.Value
		// A name of a package that is spelled like a member of the root
		// carries an internal spelling (compiler/modules.go, elaborate),
		// which nothing declares: the root's declaration is no declaration
		// of it, and what an import exports is looked up, and named, under
		// the spelling the source has.
		written := id
		if source, internal := ast.BuiltinShadowed(name); internal && !declared[name] {
			spelled := *id
			spelled.Value = source
			written, name = &spelled, source
		} else if declared[name] {
			return
		}
		if label || id.Token.Synthetic || builtinTypeName(name) || modules.Reserved(name) || strings.Contains(name, ".") {
			return
		}
		pkg, file := diagnostic.NodeOrigin(id)
		suggestions := importedSpellings(info, pkg, name, typeMemberKinds)
		build := unqualifiedMemberDiagnostic
		if len(suggestions) == 0 && info.PreludeCore {
			suggestions = importableSpellings(info, pkg, name, typeMemberKinds)
			build = importableMemberDiagnostic
		}
		if len(suggestions) == 0 {
			return
		}
		if parameters == nil {
			parameters = typeParameterNames(tree.Root)
			bound = boundNames(tree.Root)
			custody = custodyStates(tree.Root)
		}
		// A binder is renamed with its uses, so the spelling the tree
		// has is the one a parameter or a local of the name carries.
		if parameters[id.Value] || bound[id.Value] || custody[id] {
			return
		}
		key := site{pkg: pkg, file: file, rng: diagnostic.NodeToRange(id), name: name}
		if seen[key] {
			return
		}
		seen[key] = true
		diags = append(diags, build(written, suggestions))
	}}
	typeSlots(reflect.ValueOf(tree.Root), func(slot reflect.Value) { visitor.walk(slot, false) })
	sort.SliceStable(diags, func(i, j int) bool {
		if diags[i].File != diags[j].File {
			return diags[i].File < diags[j].File
		}
		a, b := diags[i].Range.Start, diags[j].Range.Start
		if a.Line != b.Line {
			return a.Line < b.Line
		}
		return a.Character < b.Character
	})
	return diags
}

// explainUnqualifiedNames restates the checker's unbound-name diagnostics
// (OAK-T1001, OAK-T1002) whose name an imported package exports as OAK-M0117
// with the qualified spelling. The checker has already established that the
// name is unbound, so nothing a program may legitimately write is affected.
// A name only unimported standard library packages export keeps the
// checker's diagnostic and gains the import to add as help.
func explainUnqualifiedNames(tree *SyntaxTree, diags []*diagnostic.Diagnostic) {
	type site struct {
		pkg, file string
		rng       lsp.Range
	}
	var index map[site]*ast.Identifier
	for _, d := range diags {
		// A diagnostic is matched to the identifier at its position. One
		// without a position has none, and neither has an identifier a
		// compiler pass built: both have the zero range, and matching on
		// it would restate a diagnostic with the name of an unrelated node.
		if d == nil || !d.HasPosition() || (d.Code != typechecker.CodeUndefinedName && d.Code != typechecker.CodeUnknownType) {
			continue
		}
		if index == nil {
			index = map[site]*ast.Identifier{}
			(&syntaxVisitor{ident: func(id *ast.Identifier, label bool) {
				if label || id.Token.Synthetic || modules.Reserved(id.Value) || strings.Contains(id.Value, ".") {
					return
				}
				pkg, file := diagnostic.NodeOrigin(id)
				key := site{pkg: pkg, file: file, rng: diagnostic.NodeToRange(id)}
				if _, present := index[key]; !present && key.rng != (lsp.Range{}) {
					index[key] = id
				}
			}}).walk(reflect.ValueOf(tree.Root), false)
		}
		id := index[site{pkg: d.Package, file: d.File, rng: d.Range}]
		if id == nil {
			continue
		}
		// An identifier of a package that is spelled like a member of the
		// root carries an internal spelling (compiler/modules.go,
		// elaborate): what an import exports is looked up, and named,
		// under the spelling the source has.
		written := id
		if name, internal := ast.BuiltinShadowed(id.Value); internal {
			source := *id
			source.Value = name
			written = &source
		}
		if suggestions := importedSpellings(tree.Modules, d.Package, written.Value, nil); len(suggestions) != 0 {
			*d = *unqualifiedMemberDiagnostic(written, suggestions)
			continue
		}
		if suggestions := importableSpellings(tree.Modules, d.Package, written.Value, nil); len(suggestions) != 0 {
			d.AddHelp(importableAdvice(written.Value, suggestions))
		}
	}
}
