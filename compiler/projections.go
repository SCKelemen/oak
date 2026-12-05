package compiler

// What a protocol and a `literals` declaration project are members of the
// package that declares them (library request D89).
//
// "The declaration projects, in the declaring package, with `pub` when
// the declaration has it" (docs/spec/113-literals.md section 2), and
// "`pub` on the declaration exports every projection"
// (docs/spec/112-protocols.md section 2). The lowerings run after the
// module pass and made the names from the declaration's own, which the
// pass had not renamed, so the projections of every package stood in the
// one flat program under their source spellings: an importer named a
// package's projection with no qualifier and no `pub`; `pub` exported
// nothing a qualifier, a selective import or an open import could reach
// (OAK-M0105, "package … has no member …"); two packages could not each
// declare a protocol of one name (OAK-M0301); and a package named what the
// root projects, which no package does of a member of the root
// (docs/spec/83-modules.md section 7).
//
// The module pass now asks what a declaration projects (projectedMembers)
// where it makes a package's members (collectDeclarations), and enters
// each name as one: it is renamed, exported, bound by an import and kept
// from other packages as any member is. The lowerings write the
// projection as before and, for a package that is not the root, give it
// the package's names (inPackage).

import (
	"reflect"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/typechecker"
)

// recordTemplates are the generic records of a program by the number of
// their type parameters: a protocol's resource is one whose parameters are
// the state and one per `fact` clause (docs/spec/112-protocols.md section
// 5a).
func recordTemplates(statements []ast.Statement) map[string]int {
	templates := map[string]int{}
	for _, stmt := range statements {
		if adt, isADT := stmt.(*ast.ADTType); isADT && adt.Name != nil && len(adt.TypeParams) > 0 && len(adt.Variants) == 1 {
			if _, isRecord := adt.Variants[0].Literal.(*ast.RecordLiteral); isRecord {
				templates[adt.Name.Value] = len(adt.TypeParams)
			}
		}
	}
	return templates
}

// projections is everything an analyzed protocol projects, in the order
// the program holds it: the state machine's types and functions, the
// marker types of a resource that carries the state in its type, the
// machine in a handle's type for a protocol that governs no resource, and
// the helpers of the quantifiers. byState are the marker types that are
// named by a state: a state's name is the declaration's own word, read by
// its analysis and written by a program as the variant, and such a marker
// keeps it in every package.
func (m *protocolMachine) projections(templates map[string]int) (projected []ast.Statement, byState map[ast.Statement]bool, static typechecker.ResourceProtocolDeclaration, hasStatic bool) {
	decl := m.decl
	m.typestate = map[string]bool{}
	for _, r := range decl.Resources {
		// A record template with one type parameter per index — the
		// state, then one per `fact` clause — carries the protocol in
		// its type (section 5a). Any other parameter count (region
		// parameters, ordinary generics) leaves the resource ungoverned
		// by type, as before.
		if r != nil && templates[r.Value] == 1+len(decl.Facts) {
			m.typestate[r.Value] = true
		}
	}
	projected = m.project()
	byState = map[ast.Statement]bool{}
	if len(m.typestate) > 0 {
		for _, marker := range m.stateMarkers() {
			byState[marker] = true
			projected = append(projected, marker)
		}
	}
	// The machine in the handle's type (section 2b), for a protocol that
	// governs no resource: its own handle is the resource.
	if len(decl.Resources) == 0 {
		var staticDecls []ast.Statement
		staticDecls, static = m.staticProjection()
		projected = append(projected, staticDecls...)
		hasStatic = true
	}
	if decl.Data != nil {
		projected = append(projected, m.quantifierHelpers(snakeCase(m.name), m.name+"Data")...)
	}
	return projected, byState, static, hasStatic
}

// projectedMembers are the names a protocol or a `literals` declaration
// gives its package: each with its kind, a type or a value, and exported
// as the projection is declared. statements are the package's, which the
// projection of a protocol reads its records and its resources from. The
// names are those of the projection itself, made from a copy of the
// declaration: there is no second list of them to keep. A declaration
// that its lowering refuses gives none, and is refused there.
func projectedMembers(stmt ast.Statement, statements []ast.Statement) []modules.Member {
	silent := func(string, ast.Node, string, ...interface{}) {}
	var projected []ast.Statement
	tables := false
	switch decl := stmt.(type) {
	case *ast.ProtocolDeclaration:
		clone, cloned := cloneSyntax(reflect.ValueOf(decl)).Interface().(*ast.ProtocolDeclaration)
		if !cloned || clone.Name == nil {
			return nil
		}
		machine, ok := analyzeProtocolDecls(clone, ProtocolDeclarationsOf(&ast.Program{Statements: statements}), silent)
		if !ok {
			return nil
		}
		all, byState, _, _ := machine.projections(recordTemplates(statements))
		for _, one := range all {
			if !byState[one] {
				projected = append(projected, one)
			}
		}
	case *ast.LiteralsDeclaration:
		clone, cloned := cloneSyntax(reflect.ValueOf(decl)).Interface().(*ast.LiteralsDeclaration)
		if !cloned || clone.Name == nil {
			return nil
		}
		projected, _ = projectLiterals(clone, map[string]bool{}, silent)
		// The literals and their tables are projected "with `pub` when
		// the declaration has it" (docs/spec/113-literals.md section 2),
		// and the generated text writes `pub` before the functions and
		// the type alone: the three tables are exported as the
		// declaration is.
		tables = decl.Exported
	default:
		return nil
	}
	var members []modules.Member
	for _, one := range projected {
		if table, isBinding := one.(*ast.VariableDeclaration); isBinding && tables && !strings.Contains(table.Name.Value, "_literal_pairs") {
			members = append(members, modules.Member{Name: table.Name.Value, Kind: modules.KindValue, Exported: true})
			continue
		}
		switch declared := one.(type) {
		case *ast.ADTType:
			members = append(members, modules.Member{Name: declared.Name.Value, Kind: modules.KindType, Exported: declared.Exported})
		case *ast.FunctionStatement:
			if declared.Receiver == nil {
				members = append(members, modules.Member{Name: declared.Name.Value, Kind: modules.KindValue, Exported: declared.Exported})
			}
		case *ast.VariableDeclaration:
			members = append(members, modules.Member{Name: declared.Name.Value, Kind: modules.KindValue, Exported: declared.Exported})
		}
	}
	return members
}

// projectionPackage is the package a declaration's projection is named
// in: the path of a package that is not the root, and "" for the root,
// whose members keep their names, and for a program that has no packages.
func projectionPackage(tree *SyntaxTree, name *ast.Identifier) string {
	if tree == nil || tree.Modules == nil || name == nil {
		return ""
	}
	if path := packageContext(name.Token.SemanticContext); path != tree.Modules.RootPackage {
		return path
	}
	return ""
}

// ownWords gives the states, the steps and the fact markers of a
// protocol of a package the spelling the source gave them. They are the
// declaration's own words, and name no member: but a state may be
// spelled like something the protocol projects (a state `LampStep` of a
// protocol `Lamp`), and the module pass, which reads every identifier of
// a declaration as a name, gave such a word the member's internal name.
func ownWords(decl *ast.ProtocolDeclaration, path string) {
	own := func(words ...*ast.Identifier) {
		for _, word := range words {
			if word == nil {
				continue
			}
			if owner, written, internal := modules.Demangle(word.Value); internal && owner == path {
				word.Value = written
			}
		}
	}
	own(decl.Initial)
	for _, transition := range decl.Transitions {
		if transition != nil {
			own(transition.Name, transition.From, transition.To)
		}
	}
	for _, fairness := range decl.Fairness {
		if fairness != nil {
			own(fairness.Step)
		}
	}
	for _, fact := range decl.Facts {
		if fact != nil {
			own(fact.Name)
			own(fact.Markers...)
		}
	}
	for _, liveness := range decl.Liveness {
		if liveness == nil {
			continue
		}
		for _, side := range []ast.Expression{liveness.From, liveness.Target} {
			if state, isName := side.(*ast.Identifier); isName {
				own(state)
			}
		}
	}
}

// inPackage gives a projection the names of its package: every declaration
// of it but the markers named by a state takes the package's internal
// name for it, and so does every identifier of the projection, and every
// name of the facts handed to the resource checker, that is spelled like
// one. held is the package's member table. It returns the names, source
// spelling to internal.
func inPackage(path string, held modules.Exports, projected []ast.Statement, keep map[ast.Statement]bool, facts *typechecker.ResourceProtocolDeclaration) map[string]string {
	names := map[string]string{}
	for _, stmt := range projected {
		// A name is the package's where the package holds it as a
		// member: the module pass named the package's own text by its
		// table, and a projection it was not given there keeps the name
		// that text reads it by.
		if name := declarationName(stmt); name != "" && !keep[stmt] {
			if _, member := held[name]; member {
				names[name] = modules.Mangle(path, name)
			}
		}
	}
	for _, stmt := range projected {
		renameIdentifiers(reflect.ValueOf(stmt), names)
	}
	if facts != nil {
		renameStrings(reflect.ValueOf(facts).Elem(), names)
	}
	return names
}

// renameIdentifiers gives every identifier of a projected declaration
// that stands where a name is read, and is spelled like a key of names,
// the name it maps to: the declaration's own name, a call of a projected
// function, a projected type in a signature. It is the walk the module
// pass names a package's source with (syntaxVisitor), and it leaves what
// that walk leaves: a label, the name of a field, of a variant or of a
// method, names nothing in scope, and a projection holds labels the
// program wrote, a field of the protocol's data, a state and a step as
// variants. A data field `meter_next` stays that field, which the
// package's own text reads by that name.
func renameIdentifiers(v reflect.Value, names map[string]string) {
	(&syntaxVisitor{ident: func(id *ast.Identifier, label bool) {
		if label {
			return
		}
		if internal, renamed := names[id.Value]; renamed {
			id.Value = internal
			id.Token.Literal = internal
		}
	}}).walk(v, false)
}

// renameStrings gives every string of a value that is a key of names the
// name it maps to: the facts of a protocol name its handle, its markers
// and its callables by their declarations' names.
func renameStrings(v reflect.Value, names map[string]string) {
	switch v.Kind() {
	case reflect.String:
		if internal, renamed := names[v.String()]; renamed && v.CanSet() {
			v.SetString(internal)
		}
	case reflect.Struct:
		for i := 0; i < v.NumField(); i++ {
			renameStrings(v.Field(i), names)
		}
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			renameStrings(v.Index(i), names)
		}
	}
}

// secondNames declares, for a protocol of a package that is not the root,
// each function it projects under its second name (protocolSecondNames),
// as a function that calls the member: a reader that makes a projection's
// name from the protocol's (ProtocolPrefix) finds what it found while the
// name was the same in every package. names are inPackage's.
func secondNames(s *synth, path string, projected []ast.Statement, names map[string]string) []ast.Statement {
	source := map[string]string{}
	for written, internal := range names {
		source[internal] = written
	}
	var out []ast.Statement
	for _, stmt := range projected {
		fn, isFunction := stmt.(*ast.FunctionStatement)
		if !isFunction || fn.Receiver != nil || fn.Name == nil {
			continue
		}
		written, projectedName := source[fn.Name.Value]
		if !projectedName {
			continue
		}
		params := make([]*ast.FunctionParameter, 0, len(fn.Parameters))
		args := make([]ast.Expression, 0, len(fn.Parameters))
		for _, param := range fn.Parameters {
			typ, _ := cloneSyntax(reflect.ValueOf(param.Type)).Interface().(ast.Expression)
			params = append(params, s.param(param.Name.Value, typ))
			args = append(args, s.id(param.Name.Value))
		}
		result, _ := cloneSyntax(reflect.ValueOf(fn.ReturnType)).Interface().(ast.Expression)
		out = append(out, s.fnExpr(protocolSecondNames+modules.Escape(path)+modules.Separator+written, params, result, s.callOfHelper(fn.Name.Value, args...)))
	}
	return out
}
