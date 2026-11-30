package compiler

import (
	"fmt"
	"reflect"
	"sort"
	"sync"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/stdlib"
)

// The spliced bootstrap library is one package, `std`, and its text is
// parsed under one file name that names no file of the library: a position
// in it is mapped to the library file it came from before a diagnostic
// prints it (compiler/diagnostic_names.go, stdlib.Splice).
const (
	splicedLibraryPackage = "std"
	splicedLibraryFile    = "stdlib.oak"
)

// loadStandardLibrary resolves the bootstrap import explicitly. The initial
// module exports unqualified names; aliases and arbitrary packages fail closed.
// Parsing library source separately preserves its tokens and source identity.
func loadStandardLibrary(tree *SyntaxTree) error {
	var user []ast.Statement
	imported := false
	testingImported := false
	for _, stmt := range tree.Root.Statements {
		imp, ok := stmt.(*ast.ImportStatement)
		if !ok {
			user = append(user, stmt)
			continue
		}
		if imp.Path == nil || imp.Alias != nil {
			return fmt.Errorf("import: only unaliased import(std) and import(testing) are supported")
		}
		switch imp.Path.Value {
		case "std":
			imported = true
		case "testing":
			testingImported = true
		default:
			return fmt.Errorf("import: unsupported module %q", imp.Path.Value)
		}
	}
	coreOnly := !imported && tree.Modules != nil && tree.Modules.PreludeCore
	if !imported && !testingImported && !coreOnly {
		return nil
	}
	prelude := stdlib.SpliceNone
	if imported {
		prelude = stdlib.SpliceFull
	} else if coreOnly {
		// Standard library packages build on the core prelude (std.oak)
		// unqualified (docs/spec/83-modules.md section 9).
		prelude = stdlib.SpliceCore
	}
	// The spliced text is parsed as one file, and it knows which library
	// file each of its lines came from: a diagnostic inside it is placed in
	// that file (compiler/diagnostic_names.go).
	tree.library = stdlib.Spliced(prelude, testingImported)
	lib, err := New().WithSource(splicedLibraryFile, tree.library.Text()).Parse().Get()
	if err != nil {
		return fmt.Errorf("standard library: %w", err)
	}
	// The spliced library is its own package for scoping and diagnostics
	// (docs/spec/83-modules.md section 7): every token is stamped
	// `std#stdlib.oak`, so a local in the prelude is checked against the
	// prelude's scope rather than the root's, and a discipline diagnostic
	// inside the prelude names its file and line.
	stampSemanticContext(reflect.ValueOf(lib.Root), splicedLibraryPackage+"#"+splicedLibraryFile)
	if err := transformSyntax(reflect.ValueOf(lib.Root), func(e ast.Expression) (ast.Expression, error) {
		switch n := e.(type) {
		case *ast.InfixExpression:
			n.Token.SemanticContext = "std"
		case *ast.MatchExpression:
			n.Token.SemanticContext = "std"
		case *ast.VariantExpression:
			n.Token.SemanticContext = "std"
		}
		return e, nil
	}); err != nil {
		return err
	}
	exports := map[string]bool{}
	if imported {
		// Codec entry points are contextual syntax: lowerDerivedCodecs
		// leaves ordinary declarations alone. They are not library exports
		// and must not reserve names in an importing package (ml F23).
		exports["text_literal"] = true
	}
	declarations := lib.Root.Statements[:0]
	for _, stmt := range lib.Root.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.ExternSymbol != "" && testingImported {
			fn.Token.SemanticContext = "testing-host"
		}
		if name := declarationName(stmt); name != "" {
			exports[name] = true
		}
		// Keep the established representation and ABI for Option. The
		// prelude's public Optional spelling resolves to that declaration.
		if adt, ok := stmt.(*ast.ADTType); ok && adt.Name.Value == "Optional" {
			continue
		}
		declarations = append(declarations, stmt)
	}
	for _, stmt := range user {
		if name := declarationName(stmt); exports[name] {
			return fmt.Errorf("import: declaration %q conflicts with a standard library export", name)
		}
	}
	tree.Root.Statements = append(declarations, user...)
	if imported || coreOnly {
		templates := make(map[string]bool)
		for _, stmt := range tree.Root.Statements {
			switch decl := stmt.(type) {
			case *ast.FunctionStatement:
				if len(decl.TypeParams) > 0 {
					templates[decl.Name.Value] = true
				}
			case *ast.ADTType:
				if len(decl.TypeParams) > 0 {
					templates[decl.Name.Value] = true
				}
			}
		}
		for _, stmt := range user {
			resolvePreludeOptional(stmt, templates)
		}
	}
	if imported {
		tree.Prelude = "full"
	} else if coreOnly {
		tree.Prelude = "core"
	}
	return nil
}

// Resolve the core type spelling while type annotations, constructor
// qualifiers and value indexing still have their original syntax. Programs
// outside the prelude keep their own nominal declarations.
func resolvePreludeOptional(stmt ast.Statement, templates map[string]bool) {
	rename := func(id *ast.Identifier) {
		if id != nil && id.Value == "Optional" {
			id.Value = "Option"
		}
	}
	var ambiguous []*ast.Identifier
	walkSyntax(reflect.ValueOf(stmt), func(node any) bool {
		switch n := node.(type) {
		case *ast.IndexExpression:
			base, ok := n.Left.(*ast.Identifier)
			if !ok || base.Value != "Optional" {
				break
			}
			if n.TypeForm == ast.IndexGenericType {
				rename(base)
			} else if n.TypeForm == ast.IndexValue {
				// A constructor qualifier or an explicit type argument
				// can occur in expression syntax. Preserve value binders.
				ambiguous = append(ambiguous, base)
			}
		case *ast.VariantExpression:
			rename(n.TypeName)
		case *ast.VariantPattern:
			rename(n.TypeName)
		}
		return true
	})
	if len(ambiguous) != 0 {
		bound := map[string]bool{}
		collectDeclaredNames(reflect.ValueOf(stmt), bound)
		if !bound["Optional"] {
			for _, id := range ambiguous {
				rename(id)
			}
			return
		}
		// A value named Optional can be indexed. In a generic callee's
		// explicit type arguments, the same spelling still names the type.
		walkSyntax(reflect.ValueOf(stmt), func(node any) bool {
			call, ok := node.(*ast.InvocationExpression)
			if !ok {
				return true
			}
			index, ok := call.Function.(*ast.IndexExpression)
			if !ok || index.Dot {
				return true
			}
			name, args, ok := flattenGenericApplication(index)
			if ok && templates[name] && !bound[name] {
				for _, arg := range args {
					walkSyntax(reflect.ValueOf(arg), func(node any) bool {
						if nested, ok := node.(*ast.IndexExpression); ok && !nested.Dot {
							if id, ok := nested.Left.(*ast.Identifier); ok {
								rename(id)
							}
						}
						return true
					})
				}
			}
			return true
		})
	}
}

// lowerLibrarySugar runs the standard library's static sugar — derived JSON
// codecs, typed text literals, fluent builder calls — over the whole program.
// The sugar generates calls to library functions by their flat names; in a
// program that imports library packages by path (docs/spec/83-modules.md
// section 9) those names are resolved to the packages' internal names, and a
// name whose package is not imported fails closed with a diagnostic naming
// the import to add. It runs after module elaboration and derivation, so
// derived bodies may use the same sugar.
//
// Only compiler-generated syntax is resolved this way. A qualified import
// binds its alias and nothing else (section 3.2), so an identifier the
// program wrote is never rewritten to a package member: it means what the
// program's own scope, the core prelude, and the compiler's builtins say.
func lowerLibrarySugar(tree *SyntaxTree) error {
	names := libraryNames{}
	if tree.Modules != nil {
		names.internal = tree.Modules.LibraryNames
		names.packages = tree.Modules.PreludeCore
	}
	if tree.Prelude != "full" && !names.packages {
		// No library in scope: the sugar's entry points are ordinary
		// undefined names for the checker to report.
		return nil
	}
	layouts, err := lowerDerivedCodecs(tree.Root)
	if err != nil {
		return err
	}
	tree.CodecLayouts = layouts
	if err := lowerTextLiterals(tree.Root); err != nil {
		return err
	}
	if err := lowerStdlibFluent(tree.Root, names); err != nil {
		return err
	}
	if !names.packages {
		return nil
	}
	return names.apply(tree.Root)
}

// libraryNames resolves the flat library names of generated sugar to the
// loaded packages' internal names. The table holds exactly the sugar's route
// (ModuleInfo.LibraryNames): the sugar packages' exported members and the
// compatibility spellings. Without library packages (the flat prelude)
// resolution is the identity.
type libraryNames struct {
	internal map[string]string
	packages bool
}

// resolve maps a flat library name. It fails when the name belongs to a
// standard library package the program did not import.
func (n libraryNames) resolve(flat string) (string, error) {
	if !n.packages {
		return flat, nil
	}
	if internal, loaded := n.internal[flat]; loaded {
		return internal, nil
	}
	if owner, isLibrary := sugarOwner(flat); isLibrary {
		return "", fmt.Errorf("%s belongs to the standard library package %q; add import(%q)", flat, owner, owner)
	}
	return flat, nil
}

// apply resolves the flat library names of compiler-generated syntax (derived
// codecs, derived formatting) to internal names. Generated nodes carry
// synthetic tokens (compiler/synth.go); an identifier that came from source
// text is left exactly as written, whatever any loaded package exports.
// Generated code also spells the program's own names — the derived type, its
// field types, generated locals — so a name the program declares or binds is
// never rewritten.
func (n libraryNames) apply(program *ast.Program) error {
	rootDeclared := map[string]bool{}
	for _, stmt := range program.Statements {
		if name := declarationName(stmt); name != "" && !modules.Reserved(name) {
			rootDeclared[name] = true
		}
	}
	bound := boundNames(program)
	var failure error
	(&syntaxVisitor{ident: func(id *ast.Identifier, label bool) {
		if label || !id.Token.Synthetic || rootDeclared[id.Value] || bound[id.Value] || failure != nil {
			return
		}
		if internal, loaded := n.internal[id.Value]; loaded {
			id.Value = internal
			return
		}
		if owner, isLibrary := sugarOwner(id.Value); isLibrary {
			failure = fmt.Errorf("%s belongs to the standard library package %q; add import(%q)", id.Value, owner, owner)
		}
	}}).walk(reflect.ValueOf(program), false)
	return failure
}

var (
	variableDeclType   = reflect.TypeOf(ast.VariableDeclaration{})
	functionParamType  = reflect.TypeOf(ast.FunctionParameter{})
	bindingPatternType = reflect.TypeOf(ast.BindingPattern{})
	stdlibLocalBinders = []reflect.Type{variableDeclType, functionParamType, bindingPatternType}
)

// boundNames collects every name a program binds locally — variable
// declarations, parameters, and pattern bindings, in any package spliced
// into the program. A flat library name that is also a local binder somewhere
// is left alone: a local `left` in a sort routine is not `reduce.left`, and
// generated sugar never spells a library name that doubles as a local.
func boundNames(program *ast.Program) map[string]bool {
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
			for _, binder := range stdlibLocalBinders {
				if t == binder {
					if name, ok := v.FieldByName("Name").Interface().(*ast.Identifier); ok && name != nil {
						names[name.Value] = true
					}
				}
			}
			for i := 0; i < v.NumField(); i++ {
				if t.Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		case reflect.Map:
			for _, key := range v.MapKeys() {
				walk(v.MapIndex(key))
			}
		}
	}
	walk(reflect.ValueOf(program))
	return names
}

// stdlibExport is one exported member of a standard library package.
type stdlibExport struct {
	Package string
	Kind    modules.MemberKind
}

var (
	stdlibExportsOnce sync.Once
	// stdlibExportIndex maps a member name to the packages exporting it,
	// sorted by package path.
	stdlibExportIndex map[string][]stdlibExport
	// sugarOwners maps a flat sugar name to the package it resolves into.
	sugarOwners map[string]string
)

func loadStdlibExports() {
	stdlibExportsOnce.Do(func() {
		stdlibExportIndex = map[string][]stdlibExport{}
		sugarOwners = map[string]string{}
		paths := make([]string, 0, len(stdlib.Packages))
		for path := range stdlib.Packages {
			paths = append(paths, path)
		}
		sort.Strings(paths)
		for _, path := range paths {
			tree, err := New().WithSource(path+".oak", stdlib.Packages[path]).Parse().Get()
			if err != nil {
				continue
			}
			for _, stmt := range tree.Root.Statements {
				name, kind, exported, _, _ := declarationMember(stmt)
				if name == "" || !exported {
					continue
				}
				stdlibExportIndex[name] = append(stdlibExportIndex[name], stdlibExport{Package: path, Kind: kind})
				if sugarPackage(path) {
					sugarOwners[name] = path
				}
			}
			for _, compatibility := range stdlib.CompatibilityNames[path] {
				sugarOwners[compatibility.Name] = path
			}
		}
	})
}

// sugarOwner reports which standard library package a flat name of the
// library sugar resolves into (stdlib.SugarPackages and
// stdlib.CompatibilityNames). No other name is owned: the core prelude's
// names and every other package's members are not flat names.
func sugarOwner(flat string) (string, bool) {
	loadStdlibExports()
	owner, ok := sugarOwners[flat]
	return owner, ok
}

// stdlibExporters lists the standard library packages that export a member
// of the given name, sorted by package path.
func stdlibExporters(name string) []stdlibExport {
	loadStdlibExports()
	return stdlibExportIndex[name]
}

func declarationName(stmt ast.Statement) string {
	switch s := stmt.(type) {
	case *ast.ADTType:
		return s.Name.Value
	case *ast.FunctionStatement:
		return s.Name.Value
	case *ast.VariableDeclaration:
		return s.Name.Value
	case *ast.InterfaceType:
		return s.Name.Value
	case *ast.LiteralsDeclaration:
		return s.Name.Value
	}
	return ""
}
