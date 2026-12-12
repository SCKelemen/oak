package compiler

import (
	"fmt"
	"reflect"
	"sort"
	"strings"
	"sync"
	"unicode/utf8"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/stats"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/stdlib"
	"github.com/SCKelemen/oak/typechecker"
	"github.com/SCKelemen/oak/util"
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
	prelude, spliced := splicedPrelude(imported, testingImported, coreOnly)
	if !spliced {
		return nil
	}
	// The spliced text is parsed as one file, and it knows which library
	// file each of its lines came from: a diagnostic inside it is placed in
	// that file (compiler/diagnostic_names.go). A package the program
	// loads qualified is left out of the flat splice: its declarations are
	// the canonical ones.
	loaded := loadedPackageSet(tree)
	tree.library = stdlib.SplicedPackages(prelude, testingImported, loaded)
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
		// The flat compatibility surface is the same whether or not a
		// package is also loaded qualified: import(std) still provides
		// every legacy spelling, and a root declaration may not shadow one.
		for name := range stdlib.FlatNames() {
			exports[name] = true
		}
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
			return libraryExportConflict(stmt, name)
		}
	}
	// The declarations as spliced are the library's own: a later check may
	// specialize a generic one, but it does not rewrite these. Record their
	// names so the post-specialization passes can leave them alone.
	tree.flatLibraryDeclarations = make(map[string]bool, len(declarations))
	for _, stmt := range declarations {
		if name := declarationName(stmt); name != "" {
			tree.flatLibraryDeclarations[name] = true
		}
	}
	yieldLanguageNames(tree, lib.Root, user)
	if aliases := flatCompatibilityAliases(imported, loaded); len(aliases) != 0 {
		rewriteFlatAliases(lib.Root, aliases)
		rewriteFlatAliases(&ast.Program{Statements: user}, aliases)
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

// loadedPackageSet is the set of import paths the module loader loaded.
// A bare source has no loader and no packages.
func loadedPackageSet(tree *SyntaxTree) map[string]bool {
	if tree.Modules == nil {
		return nil
	}
	loaded := make(map[string]bool, len(tree.Modules.Packages))
	for _, path := range tree.Modules.Packages {
		loaded[path] = true
	}
	return loaded
}

// flatCompatibilityAliases maps the flat spellings of import(std) to the
// internal names of the qualified declarations they alias. It exists only
// for import(std): a qualified import alone binds its alias and nothing
// else. Packages are visited in path order so a spelling two packages
// share resolves deterministically.
func flatCompatibilityAliases(imported bool, loaded map[string]bool) map[string]string {
	if !imported || len(loaded) == 0 {
		return nil
	}
	paths := make([]string, 0, len(loaded))
	for path := range loaded {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	aliases := map[string]string{}
	for _, path := range paths {
		if !stdlib.HasFlatPackage(path) || !stdlib.FlatAliasCompatible(path) {
			continue
		}
		for _, alias := range stdlib.FlatAliases(path) {
			aliases[alias.Flat] = modules.Mangle(path, alias.Member)
		}
	}
	return aliases
}

// rewriteFlatAliases resolves the flat compatibility spellings of
// import(std) to the canonical declarations of the packages the program
// loaded. Only references are rewritten: a name the program declares or
// binds is left as written, and a flat spelling that is also a local
// binder keeps its local meaning, as the library sugar's generated names
// do (libraryNames.apply).
func rewriteFlatAliases(program *ast.Program, aliases map[string]string) {
	if program == nil || len(aliases) == 0 {
		return
	}
	skip := aliasRewriteSkipNames(program)
	(&syntaxVisitor{ident: func(id *ast.Identifier, label bool) {
		if label || id.Token.Synthetic || skip[id.Value] {
			return
		}
		if internal, ok := aliases[id.Value]; ok {
			id.Value = internal
		}
	}}).walk(reflect.ValueOf(program), false)
}

// aliasRewriteSkipNames collects every name the program declares or binds.
// The walk is deliberately broad: a name used as any declaration's name,
// a field label, a parameter, a local, or a type parameter is left alone
// everywhere. That is the same conservative rule the generated library
// sugar applies, and it never rewrites a binding or a declaration.
func aliasRewriteSkipNames(program *ast.Program) map[string]bool {
	names := boundNames(program)
	for name := range typeParameterNames(program) {
		names[name] = true
	}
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
			if field := v.FieldByName("Name"); field.IsValid() && field.CanInterface() {
				if id, ok := field.Interface().(*ast.Identifier); ok && id != nil {
					names[id.Value] = true
				}
			}
			for i := 0; i < v.NumField(); i++ {
				if t.Field(i).IsExported() && !ast.MapRepeatsOrder(v, i) {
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

// splicedPrelude says which prelude a program splices: the flat one where
// a package imports std, else the core one (core.oak) where the program
// loads a library package, which builds on it unqualified
// (docs/spec/83-modules.md section 9), else none; and whether the program
// splices anything, the testing library included. The module loader asks
// the same question before the splice (moduleLoader.splicedLibrary).
func splicedPrelude(imported, testing, core bool) (prelude string, spliced bool) {
	prelude = stdlib.SpliceNone
	if imported {
		prelude = stdlib.SpliceFull
	} else if core {
		prelude = stdlib.SpliceCore
	}
	return prelude, imported || testing || core
}

// yieldLanguageNames gives a function or a binding of the root package
// that is spelled like a float intrinsic or like a compiler-known library
// the root's internal spelling (ast.BuiltinShadowName), in its declaration
// and at every use in the root, where the spliced library calls the
// intrinsic or names a member of the library.
//
// The spliced library is a package of its own for scope
// (docs/spec/83-modules.md section 7), and it stands in the flat program
// beside the root, whose declarations keep the names the program gave
// them. A float intrinsic and a library's name step aside for a binding of
// their spelling at each stage that knows them, by the spelling, so what
// the library wrote for the language's was the program's: under
// `import(testing)` a program's `is_nan[T]: (x: T): Bool = true` was what
// test_ulp_distance_f64 called, which then gave 0 for 1.0 and 2.0, in the
// built program and for both provers; one that did not fit the library's
// call was refused in the library's file, and so was every test file that
// declared a top-level `c`, at the library's `c.UInt32(id)`. The root
// gives the name up, as it does where another package writes it
// (moduleLoader.freeLanguageNames): the declaration is still what the name
// means everywhere in the root, and the library's is the language's
// (section 3.4).
//
// Only what the library takes from the language counts: the callee of a
// call, and the name before a dot. The library's own binders are its own
// (a parameter `max`, a local `c`), and it reads no declaration of the
// program. A program whose name the spliced text does not use keeps it.
//
// The root of a package build has given the name up when its packages
// were elaborated, where the loader keeps the root's renames
// (moduleLoader.freeLanguageNames); this is the same rule for a bare
// source, which is the root of its program and has no loader.
func yieldLanguageNames(tree *SyntaxTree, library *ast.Program, user []ast.Statement) {
	ofRoot := func(node ast.Node) bool {
		if tree.Modules == nil {
			// A bare source is the root package.
			return true
		}
		pkg, _ := diagnostic.NodeOrigin(node)
		return pkg == tree.Modules.RootPackage
	}
	held := map[string]bool{}
	for _, stmt := range user {
		var name *ast.Identifier
		switch decl := stmt.(type) {
		case *ast.FunctionStatement:
			if decl.Receiver == nil {
				name = decl.Name
			}
		case *ast.VariableDeclaration:
			name = decl.Name
		}
		if name != nil && stepsAside(name.Value) && ofRoot(name) {
			held[name.Value] = true
		}
	}
	if len(held) == 0 {
		return
	}
	used := languageNamesUsed(library, func(name string) bool { return held[name] })
	if len(used) == 0 {
		return
	}
	rename := &syntaxVisitor{ident: func(id *ast.Identifier, label bool) {
		if !label && used[id.Value] {
			id.Value = ast.BuiltinShadowName(id.Value)
		}
	}}
	for _, stmt := range user {
		if ofRoot(stmt) {
			rename.walk(reflect.ValueOf(stmt), false)
		}
	}
}

// languageNamesUsed lists the names among held that the syntax takes from
// the language: a float intrinsic it calls, and a compiler-known library
// it names a member of (`c.UInt32(id)`, `c.Fn[...]`).
func languageNamesUsed(syntax *ast.Program, held func(name string) bool) map[string]bool {
	used := map[string]bool{}
	library := func(name string) {
		if typechecker.CompilerKnownLibrary(name) && held(name) {
			used[name] = true
		}
	}
	(&syntaxVisitor{
		expr: func(slot reflect.Value) {
			switch node := slot.Interface().(type) {
			case *ast.InvocationExpression:
				if callee, _ := calleeHead(node); callee != nil && typechecker.FloatIntrinsicName(callee.Value) && held(callee.Value) {
					used[callee.Value] = true
				}
			case *ast.IndexExpression:
				if base, isName := node.Left.(*ast.Identifier); isName && base != nil && node.Dot {
					library(base.Value)
				}
			}
		},
		ident: func(id *ast.Identifier, label bool) {
			if name, _, qualified := splitDotted(id.Value); qualified && !label {
				library(name)
			}
		},
	}).walk(reflect.ValueOf(syntax), false)
	return used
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
	names := libraryNames{flat: tree.Prelude == "full"}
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
// resolution is the identity. Once a loaded library package contributes a
// flat spelling, a name no loaded package owns is not satisfied by the flat
// prelude: that prelude is the compatibility spelling a program writes, not
// a route for generated sugar (docs/spec/83-modules.md section 9).
type libraryNames struct {
	internal map[string]string
	packages bool
	// flat says the full import(std) compatibility prelude is in scope.
	flat bool
}

// flatPrelude reports whether generated sugar may still resolve through the
// flat compatibility prelude. import(std) alone, or beside a library-only
// package such as host, leaves the flat declarations in place: such a package
// contributes no entry to LibraryNames. A loaded package with a flat spelling
// replaces its part of the flat prelude with aliases of its canonical
// declarations, and generated sugar is then routed package-first.
func (n libraryNames) flatPrelude() bool {
	return n.flat && len(n.internal) == 0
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
	if n.flatPrelude() {
		if _, provided := stdlib.FlatNames()[flat]; provided {
			return flat, nil
		}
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
		if n.flatPrelude() {
			if _, provided := stdlib.FlatNames()[id.Value]; provided {
				return
			}
		}
		if owner, isLibrary := sugarOwner(id.Value); isLibrary {
			failure = sugarImportError(id, fmt.Sprintf("%s belongs to the standard library package %q; add import(%q)", id.Value, owner, owner))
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
				if t.Field(i).IsExported() && !ast.MapRepeatsOrder(v, i) {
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

// stdlibMember is an exported member as its package declares it.
type stdlibMember struct {
	Name string
	Kind modules.MemberKind
}

// stdlibExportTable answers which standard library packages export a name.
// Only advice reads it: the import to add for a name nothing declares
// (OAK-M0117, compiler/unqualified.go) and the package a flat sugar name
// belongs to. A compile that gives no such advice must not pay for it, and
// every compile asks: the type parameters of the library's own generics are
// names nothing declares until the pass has looked. Parsing every package to
// answer that none exports `T` was four fifths of building a hello world.
//
// So the table asks the library's text first. An exported declaration is
// the word pub, its modifier if it has one, and the declared name
// (docs/spec/83-modules.md sections 6.1 and 6.2; parser.parsePubDeclaration
// accepts no other form). One pass over the sources, which parses nothing,
// lists for each name the packages that spell it there. A name no package
// spells is exported by none. A name some package spells is settled by
// parsing those packages, each once: what a package exports is still what
// the parser says it is, as it was when every package was parsed before the
// first question.
//
// The table is the process's and is bounded by the library. Nothing a
// program contains enters it, so a language server does not grow it.
type stdlibExportTable struct {
	spellingsOnce sync.Once
	// spelled maps a name to the packages that spell it after pub, sorted
	// by package path.
	spelled map[string][]string
	// sugarSpelled holds the names that may be flat sugar names: the ones
	// a sugar package spells after pub, and the compatibility spellings.
	sugarSpelled map[string]bool

	mu sync.Mutex
	// parsed holds the exported members of each package parsed so far, in
	// declaration order.
	parsed map[string]stdlibPackageMembers

	sugarOnce sync.Once
	// sugarOwners maps a flat sugar name to the package it resolves into.
	sugarOwners map[string]string
}

// stdlibPackageMembers is what one parse of a package found. A package that
// does not parse exports nothing and owns no compatibility spelling.
type stdlibPackageMembers struct {
	members []stdlibMember
	ok      bool
}

// stdlibExports is the table every compilation of the process shares.
var stdlibExports = &stdlibExportTable{}

// stdlibExportParses counts the library packages the table has parsed. The
// count depends on the names asked about and not on the machine, so a test
// holds it at zero for programs that are given no advice
// (TestExportTableParsesNothingForAcceptedPrograms). It is one of the
// process's counters (internal/stats).
var stdlibExportParses = &stats.ExportParses

// stdlibPackagePaths lists the registered library packages in path order.
func stdlibPackagePaths() []string {
	paths := make([]string, 0, len(stdlib.Packages))
	for path := range stdlib.Packages {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	return paths
}

// exportSpellings calls found on every name the text may export: the
// identifier that follows the word pub, after pub's parenthesized modifier
// when it has one. The parser accepts an exported declaration in no other
// form. A comment or a string with the word in it yields a name as well;
// that costs a parse of the package when the name is asked about, and
// changes no answer.
func exportSpellings(text string, found func(name string)) {
	const word = "pub"
	for next := 0; ; {
		at := strings.Index(text[next:], word)
		if at < 0 {
			return
		}
		start := next + at
		next = start + len(word)
		if start > 0 && asciiIdentifierByte(text[start-1]) {
			continue
		}
		if size := identifierPrefix(text[next:]); size != 0 {
			// A longer word: public, publish.
			next += size
			continue
		}
		name := skipSourceSpace(text, next)
		if name < len(text) && text[name] == '(' {
			closing := strings.IndexByte(text[name:], ')')
			if closing < 0 {
				continue
			}
			name = skipSourceSpace(text, name+closing+1)
		}
		if size := identifierPrefix(text[name:]); size != 0 {
			found(text[name : name+size])
		}
	}
}

// asciiIdentifierByte reports whether b is an ASCII letter, digit or '_'.
func asciiIdentifierByte(b byte) bool {
	return b == '_' || ('a' <= b && b <= 'z') || ('A' <= b && b <= 'Z') || ('0' <= b && b <= '9')
}

// identifierPrefix is the length in bytes of the identifier characters text
// begins with, by the scanner's own rule (util.IsIdentifierChar).
func identifierPrefix(text string) int {
	size := 0
	for size < len(text) {
		if b := text[size]; b < utf8.RuneSelf {
			if !asciiIdentifierByte(b) {
				break
			}
			size++
			continue
		}
		r, width := utf8.DecodeRuneInString(text[size:])
		if !util.IsIdentifierChar(r) {
			break
		}
		size += width
	}
	return size
}

// skipSourceSpace returns the first offset at or after at that is not white
// space (util.IsWhitespace).
func skipSourceSpace(text string, at int) int {
	for at < len(text) && (text[at] == ' ' || text[at] == '\t' || text[at] == '\n' || text[at] == '\r') {
		at++
	}
	return at
}

// spellings reads the library's text once.
func (t *stdlibExportTable) spellings() {
	t.spellingsOnce.Do(func() {
		t.spelled = map[string][]string{}
		t.sugarSpelled = map[string]bool{}
		for _, path := range stdlibPackagePaths() {
			sugar := sugarPackage(path)
			exportSpellings(stdlib.Packages[path], func(name string) {
				if packages := t.spelled[name]; len(packages) == 0 || packages[len(packages)-1] != path {
					t.spelled[name] = append(packages, path)
				}
				if sugar {
					t.sugarSpelled[name] = true
				}
			})
			for _, compatibility := range stdlib.CompatibilityNames[path] {
				t.sugarSpelled[compatibility.Name] = true
			}
		}
	})
}

// members parses a library package, the first time it is asked about, and
// returns its exported members in declaration order.
func (t *stdlibExportTable) members(path string) stdlibPackageMembers {
	t.mu.Lock()
	defer t.mu.Unlock()
	if known, done := t.parsed[path]; done {
		return known
	}
	stdlibExportParses.Add(1)
	var found stdlibPackageMembers
	if tree, err := New().WithSource(path+".oak", stdlib.Packages[path]).Parse().Get(); err == nil {
		found.ok = true
		for _, stmt := range tree.Root.Statements {
			name, kind, exported, _, _ := declarationMember(stmt)
			if name == "" || !exported {
				continue
			}
			found.members = append(found.members, stdlibMember{Name: name, Kind: kind})
		}
	}
	if t.parsed == nil {
		t.parsed = map[string]stdlibPackageMembers{}
	}
	t.parsed[path] = found
	return found
}

// sugarOwner reports which standard library package a flat name of the
// library sugar resolves into (stdlib.SugarPackages and
// stdlib.CompatibilityNames). No other name is owned: the core prelude's
// names and every other package's members are not flat names.
func sugarOwner(flat string) (string, bool) {
	t := stdlibExports
	t.spellings()
	if !t.sugarSpelled[flat] {
		return "", false
	}
	t.sugarOnce.Do(func() {
		t.sugarOwners = map[string]string{}
		for _, path := range stdlibPackagePaths() {
			sugar, compatibilities := sugarPackage(path), stdlib.CompatibilityNames[path]
			if !sugar && len(compatibilities) == 0 {
				continue
			}
			found := t.members(path)
			if !found.ok {
				continue
			}
			if sugar {
				for _, member := range found.members {
					t.sugarOwners[member.Name] = path
				}
			}
			for _, compatibility := range compatibilities {
				t.sugarOwners[compatibility.Name] = path
			}
		}
	})
	owner, ok := t.sugarOwners[flat]
	return owner, ok
}

// stdlibExporters lists the standard library packages that export a member
// of the given name, sorted by package path.
func stdlibExporters(name string) []stdlibExport {
	t := stdlibExports
	t.spellings()
	var exporters []stdlibExport
	for _, path := range t.spelled[name] {
		for _, member := range t.members(path).members {
			if member.Name == name {
				exporters = append(exporters, stdlibExport{Package: path, Kind: member.Kind})
			}
		}
	}
	return exporters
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

// unchangedFlatLibraryDeclaration reports whether stmt is one of the
// declarations the flat bootstrap library was spliced with, as the check
// that accepted the program read it (compiler/stdlib.go). A specialization
// of a library template is not one: its name token carries the instance
// after the package and file (Token.SemanticContext).
func (tree *SyntaxTree) unchangedFlatLibraryDeclaration(stmt ast.Statement) bool {
	if tree == nil || len(tree.flatLibraryDeclarations) == 0 {
		return false
	}
	name := declarationName(stmt)
	if name == "" || !tree.flatLibraryDeclarations[name] {
		return false
	}
	switch s := stmt.(type) {
	case *ast.ADTType:
		return s.Name != nil && !strings.Contains(s.Name.Token.SemanticContext, "|")
	case *ast.FunctionStatement:
		return s.Name != nil && !strings.Contains(s.Name.Token.SemanticContext, "|")
	case *ast.VariableDeclaration:
		return s.Name != nil && !strings.Contains(s.Name.Token.SemanticContext, "|")
	case *ast.InterfaceType:
		return s.Name != nil && !strings.Contains(s.Name.Token.SemanticContext, "|")
	case *ast.LiteralsDeclaration:
		return s.Name != nil && !strings.Contains(s.Name.Token.SemanticContext, "|")
	}
	return true
}
