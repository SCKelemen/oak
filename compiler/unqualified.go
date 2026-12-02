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
