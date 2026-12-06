package compiler

// The arguments of a generic package (docs/spec/83-modules.md section 6.7).
//
// `import("...")[Ow, 3]` makes an instance of the package: a copy in which
// each parameter is replaced by its argument. An argument is written in
// the importer, and means what the importer's scope gives the name: a
// builtin type, a type the importer declares or imports, an integer
// constant. The instance is another package, elaborated on its own and
// read by every later stage as one flat program with the rest (section 7),
// and what its text holds for a parameter has to mean, there, what the
// argument meant where it was written.
//
// The copy was made of spellings. The argument was resolved to a spelling
// twice, when the import was collected and again when the instance was
// made, and written into the instance as if the package's source had
// spelled it. Every pass that read the instance afterwards read it so:
//
//   - the reserved-spelling check refused the internal name of a package's
//     type (OAK-M0108), so no generic package could be imported at a type
//     of a package that is not the root, nor at an imported type;
//   - the substitution walked into what it had written, and a type of the
//     importer under the name of another parameter was replaced again;
//   - the instance's own renaming read a type of the root under the name
//     of one of its members as that member, and a function of the package
//     with a type parameter of that name read it as its own;
//   - the name after a dot was written over like any other, so `r.T` read
//     the field under the argument's spelling;
//   - an argument that applies a generic type had the identity of a type
//     named for the application, and the two imports were one instance.
//
// So an argument is resolved once, in the importer's scope, when the
// importer's imports are all known (resolveGiven), into names of the flat
// program that carry the mark ast.ResolvedIdentifier. The instance is made
// by one substitution of copies of that (substituteParameters), each at
// the place of the parameter it stands for, and no pass of the loader
// that renames or resolves what a package wrote reads a marked name. The
// identity of the instance is made of the same resolution, one atom for
// one argument (modules.InstancePath).
//
// What the package binds itself under a parameter's spelling is its own,
// as it is for any name (section 3.4): a member of the package throughout
// the package; a parameter, a receiver and a type parameter throughout
// their declaration; a local, a pattern's binder, a quantifier's and a
// literal's parameters and a function declared in a body where they are
// in scope (compiler/name_scopes.go). Where a type stands, a name is a
// type, so a value the body binds does not take it. Whether a package may
// bind its parameter's spelling at all is not settled; a generic function
// may not (OAK-T1007, docs/spec/20-types.md section 11.2).

import (
	"fmt"
	"reflect"
	"sort"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/stdlib"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// givenArgument is one argument of a generic package's import, as the
// importer's scope gives it.
type givenArgument struct {
	// written is the argument as the import writes it. A diagnostic about
	// the argument stands there, in the importer's file.
	written ast.Expression
	// resolved is the argument with every name it writes replaced by the
	// name, in the flat program, of what the importer's scope gives it,
	// each marked ast.ResolvedIdentifier. It is the template of what the
	// instance holds where the parameter stood, and is never part of a
	// tree itself.
	resolved ast.Expression
	// atom is the argument's part of the instance's identity.
	atom string
}

// noArgument is the refusal of what section 6.7 does not list.
const noArgument = "instantiation argument %s is not a primitive type, an integer constant, a declared type, or an imported type"

// argumentRefusal is why an argument is none. A refusal without a code is
// the plain one (noArgument, OAK-M0302), reported at the import.
type argumentRefusal struct {
	code, text string
	notes      []string
	help       string
	// at is where the diagnostic stands; nil for the import.
	at ast.Node
}

// resolveGiven resolves the arguments of one import of a generic package
// in the scope of the package that writes it, and gives the path of the
// instance they name. It reports what is no argument, at the import, and
// then gives the path the loader has always given such an import, so that
// the failure is reported once.
//
// It runs when every import of pkg is collected: an alias, a selective
// name and an open import are names of the package, in every file of it
// (section 3.3), and an argument may name one that is written below the
// import, or in another file.
func (l *moduleLoader) resolveGiven(pkg *loadedPackage, file *packageFile, imp *ast.ImportStatement) (path string, given []givenArgument, ok bool) {
	ok = true
	if pkg.imported == nil {
		pkg.imported = importedNamesOf(pkg)
	}
	atoms := make([]string, 0, len(imp.Arguments))
	for _, argument := range imp.Arguments {
		resolved, atom, refusal := l.resolveArgument(pkg, argument)
		if refusal != nil {
			l.reportArgument(file, imp, argument, refusal)
			atom, ok = "?", false
		}
		atoms = append(atoms, atom)
		given = append(given, givenArgument{written: argument, resolved: resolved, atom: atom})
	}
	if !ok {
		given = nil
	}
	return modules.InstancePath(imp.Path.Value, atoms), given, ok
}

// reportArgument reports why an argument is none.
func (l *moduleLoader) reportArgument(file *packageFile, imp *ast.ImportStatement, argument ast.Expression, refusal *argumentRefusal) {
	var d *diagnostic.Diagnostic
	if refusal.code == "" {
		d = l.reportAt(CodeGenericPackageArgument, file.Path, imp, noArgument, argument.String())
	} else {
		var at ast.Node = imp
		if refusal.at != nil {
			at = refusal.at
		}
		d = l.reportAt(refusal.code, file.Path, at, "%s", refusal.text)
	}
	for _, note := range refusal.notes {
		d.AddNote(note)
	}
	if refusal.help != "" {
		d.AddHelp(refusal.help)
	}
}

// resolveArgument resolves one argument, or a part of one, and gives its
// atom. The result shares nothing with the import's own tree.
func (l *moduleLoader) resolveArgument(pkg *loadedPackage, argument ast.Expression) (ast.Expression, string, *argumentRefusal) {
	switch a := argument.(type) {
	case *ast.IntegerLiteral:
		copied := *a
		return &copied, literalAtom(a), nil
	case *ast.Identifier:
		copied := *a
		copied.Cache, copied.NotType = 0, 0
		// The atom is made from the name the program gave the type. A
		// type the root declares under a name the language means stands
		// in the flat program under an internal spelling
		// (ast.GivenUpName), which the argument names; an atom made from
		// it went into the instance's path, and with the path into the
		// internal name and the C symbol of every member of the instance.
		if a.Origin == ast.ResolvedIdentifier {
			// Resolved where it was written, by the importer of the
			// package this import stands in.
			return &copied, typechecker.WrittenTypeName(a.Value), nil
		}
		name, refusal := l.resolveArgumentName(pkg, a)
		if refusal != nil {
			return nil, "", refusal
		}
		copied.Value, copied.Origin = name, ast.ResolvedIdentifier
		return &copied, typechecker.WrittenTypeName(name), nil
	case *ast.IndexExpression:
		if a.Dot {
			return nil, "", &argumentRefusal{}
		}
		if a.TypeForm == ast.IndexArrayType {
			// A view and a span have a marker for a length, and a length
			// may be a name: an array type is an argument where its
			// length is written as a number.
			length, isLiteral := a.Index.(*ast.IntegerLiteral)
			if !isLiteral {
				return nil, "", &argumentRefusal{}
			}
			element, elementAtom, refusal := l.resolveArgument(pkg, a.Left)
			if refusal != nil {
				return nil, "", refusal
			}
			copied, lengthCopy := *a, *length
			copied.Left, copied.Index = element, &lengthCopy
			return &copied, modules.ArrayAtom(literalAtom(length), elementAtom), nil
		}
		// An application of a generic type: its arguments one after
		// another, as the parser nests them (`Two[u8, u16]` is `Two[u8]`
		// applied to u16).
		head, headAtom, argumentAtoms, refusal := l.resolveApplication(pkg, a)
		if refusal != nil {
			return nil, "", refusal
		}
		return head, modules.ApplicationAtom(headAtom, argumentAtoms), nil
	}
	return nil, "", &argumentRefusal{}
}

// literalAtom is the atom of an integer: the number as the program wrote
// it, also above the signed range, where the literal holds its low 64
// bits (ast.IntegerLiteral.Wide).
func literalAtom(literal *ast.IntegerLiteral) string {
	if literal.Wide {
		return strconv.FormatUint(literal.Magnitude(), 10)
	}
	return strconv.FormatInt(literal.Value, 10)
}

// resolveApplication resolves an application of a generic type and gives
// the atoms of the type and of each argument.
func (l *moduleLoader) resolveApplication(pkg *loadedPackage, application *ast.IndexExpression) (ast.Expression, string, []string, *argumentRefusal) {
	var left ast.Expression
	var headAtom string
	var atoms []string
	if inner, nested := application.Left.(*ast.IndexExpression); nested && !inner.Dot && inner.TypeForm != ast.IndexArrayType {
		resolved, atom, inherited, refusal := l.resolveApplication(pkg, inner)
		if refusal != nil {
			return nil, "", nil, refusal
		}
		left, headAtom, atoms = resolved, atom, inherited
	} else {
		resolved, atom, refusal := l.resolveArgument(pkg, application.Left)
		if refusal != nil {
			return nil, "", nil, refusal
		}
		left, headAtom = resolved, atom
	}
	index, indexAtom, refusal := l.resolveArgument(pkg, application.Index)
	if refusal != nil {
		return nil, "", nil, refusal
	}
	copied := *application
	copied.Left, copied.Index = left, index
	return &copied, headAtom, append(atoms, indexAtom), nil
}

// importedName is one import of a package as its statement writes it,
// read before the package's imports are collected: what an argument may
// name through it.
type importedName struct {
	statement *ast.ImportStatement
	file      *packageFile
	// path is the package the import names: the path it writes, and for
	// an import of a generic package the path of the instance, known once
	// the import's own arguments are resolved.
	path string
	// sealed says the import has a signature; generic that it has
	// arguments; open that it binds every export of its package.
	sealed, generic, open bool
	// resolving is set while the arguments of a generic import are being
	// resolved, and resolved when its path is the instance's; given are
	// then its arguments.
	resolving, resolved bool
	given               []givenArgument
	// used says an argument named something through the import.
	used bool
}

// importedNames is what the imports of a package bind, read off every
// file of it: an alias, a selective name and an open import are names of
// the package (section 3.3), so an argument may name one that is written
// below the import that holds it, or in another file.
type importedNames struct {
	aliases   map[string]*importedName
	selective map[string]*importedName
	opened    []*importedName
}

// importedNamesOf reads the imports of pkg. An import that is not well
// formed is left out here and reported where the imports are collected.
func importedNamesOf(pkg *loadedPackage) *importedNames {
	names := &importedNames{aliases: map[string]*importedName{}, selective: map[string]*importedName{}}
	for _, file := range pkg.Files {
		for _, stmt := range declarationsOf(file) {
			imp, isImport := stmt.(*ast.ImportStatement)
			if !isImport || imp.Path == nil || bootstrapImports[imp.Path.Value] || modules.ValidateImportPath(imp.Path.Value) != nil && !imp.Implicit {
				continue
			}
			entry := &importedName{statement: imp, file: file, path: imp.Path.Value, sealed: imp.Signature != nil, generic: len(imp.Arguments) != 0, open: imp.Open}
			switch {
			case imp.Open:
				names.opened = append(names.opened, entry)
			case len(imp.Names) != 0:
				for _, name := range imp.Names {
					if name != nil && names.selective[name.Value] == nil {
						names.selective[name.Value] = entry
					}
				}
			default:
				alias := modules.LastSegment(imp.Path.Value)
				if imp.Alias != nil {
					alias = imp.Alias.Value
				}
				if names.aliases[alias] == nil {
					names.aliases[alias] = entry
				}
			}
		}
	}
	return names
}

// pathOf is the path of the package an import names, with the arguments
// of a generic import resolved first. It reports false for an import
// whose own arguments name it again, or are no arguments.
func (l *moduleLoader) pathOf(pkg *loadedPackage, entry *importedName) (string, bool) {
	if !entry.generic || entry.resolved {
		return entry.path, true
	}
	if entry.resolving {
		return "", false
	}
	entry.resolving = true
	defer func() { entry.resolving = false }()
	atoms := make([]string, 0, len(entry.statement.Arguments))
	given := make([]givenArgument, 0, len(entry.statement.Arguments))
	for _, argument := range entry.statement.Arguments {
		resolved, atom, refusal := l.resolveArgument(pkg, argument)
		if refusal != nil {
			return "", false
		}
		atoms = append(atoms, atom)
		given = append(given, givenArgument{written: argument, resolved: resolved, atom: atom})
	}
	entry.path, entry.given, entry.resolved = modules.InstancePath(entry.statement.Path.Value, atoms), given, true
	return entry.path, true
}

// resolveArgumentName gives the name, in the flat program, of what a name
// written as an argument means in pkg.
func (l *moduleLoader) resolveArgumentName(pkg *loadedPackage, id *ast.Identifier) (string, *argumentRefusal) {
	name := id.Value
	names := pkg.imported
	if alias, member, qualified := splitDotted(name); qualified {
		entry := names.aliases[alias]
		if entry == nil {
			return "", &argumentRefusal{}
		}
		entry.used = true
		if entry.sealed {
			// Through a sealed import a type member is the importer's
			// fresh type (section 6.3), which is opaque for the importer
			// and for no other package. Whether an instance may hold it,
			// and see through it, is not settled.
			return "", &argumentRefusal{
				code:  CodeGenericPackageArgument,
				text:  fmt.Sprintf("instantiation argument %s is named through the sealed import %s, and a member of a sealed import is no argument of a generic package", name, alias),
				notes: []string{"a type member of a sealed import is a fresh type of the importing package (docs/spec/83-modules.md section 6.3); what an instance of another package may do with it is not settled"},
			}
		}
		return l.resolveMemberArgument(pkg, entry, member, id)
	}
	// Written where a type stands, a builtin type's name is the builtin,
	// whatever the importer declares under it (docs/spec/20-types.md
	// section 11.0c): in the root and in every other package.
	if primitiveTypeNames[name] {
		return name, nil
	}
	if typechecker.BuiltinType(name) {
		// `never` and `any`. The loader's list of primitive types does
		// not hold them, and they are arguments only beside a declaration
		// of the importer under the name, which they then do not name.
		// Whether they are primitive types of section 6.7 is not settled;
		// this is what the root has always been told.
		if member, declared := pkg.Exports[name]; declared && member.Kind == modules.KindType {
			return name, nil
		}
		return "", &argumentRefusal{}
	}
	if member, declared := pkg.Exports[name]; declared {
		if member.Kind != modules.KindType {
			return "", &argumentRefusal{}
		}
		if pkg.IsRoot {
			// A type of the root stands in the flat program under the
			// name the program gave it, or under the internal name it
			// took for a builtin's (compiler/builtin_shadow.go).
			if given, up := pkg.Renames[name]; up {
				return given, nil
			}
			return name, nil
		}
		return modules.Mangle(pkg.Path, name), nil
	}
	if entry := names.selective[name]; entry != nil {
		entry.used = true
		return l.resolveMemberArgument(pkg, entry, name, id)
	}
	// A name an open import binds: the exports of an opened package are
	// known when it is loaded.
	for _, entry := range names.opened {
		path, known := l.pathOf(pkg, entry)
		if !known {
			continue
		}
		target := l.importedPackage(entry, path)
		if target == nil {
			continue
		}
		if member, declared := target.Exports[name]; declared && member.Exported {
			entry.used = true
			if member.Kind != modules.KindType {
				return "", &argumentRefusal{}
			}
			return modules.Mangle(path, name), nil
		}
	}
	return "", &argumentRefusal{}
}

// resolveMemberArgument resolves a member of the package behind an import
// as an argument: by the rule of every reference to another package's
// member (sections 3.4 and 6.1), and it is a type.
func (l *moduleLoader) resolveMemberArgument(pkg *loadedPackage, entry *importedName, member string, at ast.Node) (string, *argumentRefusal) {
	path, known := l.pathOf(pkg, entry)
	if !known {
		return "", &argumentRefusal{}
	}
	target := l.importedPackage(entry, path)
	if target == nil {
		// The import itself failed, and says so where it is collected.
		return "", &argumentRefusal{}
	}
	template := entry.statement.Path.Value
	found, outcome := modules.Lookup(target.Exports, nil, member)
	switch outcome {
	case modules.NoSuchMember:
		return "", &argumentRefusal{code: CodeNoSuchMember, at: at, text: fmt.Sprintf("package %s has no member %s", template, member)}
	case modules.NotExported:
		return "", &argumentRefusal{
			code: CodeMemberNotExported, at: at,
			text: fmt.Sprintf("%s is not exported by package %s", member, template),
			help: fmt.Sprintf("mark the declaration pub in package %s to export it", template),
		}
	}
	if found.Kind != modules.KindType {
		return "", &argumentRefusal{}
	}
	return modules.Mangle(path, member), nil
}

// importedPackage is the package an import names, loaded now where the
// loading of its importer has not reached it yet: an argument is resolved
// against the exports of the package that declares it. An import that
// cannot be resolved is left to the place where the imports are loaded,
// which reports it once.
func (l *moduleLoader) importedPackage(entry *importedName, path string) *loadedPackage {
	if _, loaded := l.packages[path]; !loaded {
		binding := &importBinding{Path: path, Template: entry.statement.Path.Value, Statement: entry.statement, File: entry.file.Path, Arguments: entry.statement.Arguments, given: entry.given}
		if l.resolvable(binding) {
			l.loadImport(binding)
		}
	}
	return l.packages[path]
}

// resolvable reports whether the package an import names can be found,
// without reporting where it cannot.
func (l *moduleLoader) resolvable(binding *importBinding) bool {
	if len(binding.Arguments) != 0 {
		_, found := l.resolveImportDir(binding.Template)
		return found
	}
	if _, aliased := l.stdlibReplacement(binding.Path); aliased {
		return true
	}
	if _, isLibrary := stdlib.Packages[binding.Path]; isLibrary {
		return true
	}
	if _, found := l.resolveImportDir(binding.Path); found {
		return true
	}
	return l.loadEnclosingPackage(binding.Path)
}

// loadImport loads the package one import of a package names, where no
// import has loaded it yet: an instance of a generic package for its
// arguments, a standard library package or the realization that stands
// in for it, a nested module by the package that declares it, a package
// of a module by its directory.
func (l *moduleLoader) loadImport(binding *importBinding) {
	if bootstrapImports[binding.Path] {
		return
	}
	if _, loaded := l.packages[binding.Path]; loaded {
		return
	}
	if len(binding.Arguments) != 0 {
		depDir, found := l.resolveImportDir(binding.Template)
		if !found {
			l.reportAt(CodeImportUnresolvable, binding.File, binding.Statement, "cannot resolve import %q", binding.Template)
			return
		}
		l.loadPackageInstance(depDir, binding.Path, binding.Template, binding.Arguments, binding, false)
		return
	}
	if target, aliased := l.stdlibReplacement(binding.Path); aliased {
		// `replace io => iosim`: a standard library realization stands
		// in for the port path (docs/spec/120-io.md section 1), loaded
		// under the requested path so its names qualify as `io.`.
		l.loadStdlibPackage(binding.Path, aliasStdlibSource(stdlib.Packages[target], target, binding.Path))
		if l.realizations == nil {
			l.realizations = map[string]string{}
		}
		l.realizations[binding.Path] = target
		return
	}
	if librarySource, isLibrary := stdlib.Packages[binding.Path]; isLibrary {
		l.loadStdlibPackage(binding.Path, librarySource)
		return
	}
	depDir, found := l.resolveImportDir(binding.Path)
	if !found && l.loadEnclosingPackage(binding.Path) {
		return
	}
	if !found {
		d := l.reportAt(CodeImportUnresolvable, binding.File, binding.Statement, "cannot resolve import %q", binding.Path)
		if modules.IsStandardLibraryPath(binding.Path) {
			d.AddNote(fmt.Sprintf("the standard library has no package %q; a path whose first segment has no dot names a standard library package (docs/spec/83-modules.md section 3.1)", binding.Path))
			d.AddHelp("a port such as io is provided by a realization selected in oak.mod (`replace io => iosim`, docs/spec/120-io.md section 1); otherwise check the spelling")
		} else if l.root == nil {
			d.AddNote("the package is not inside a module: add an oak.mod with a module directive to import packages")
		} else {
			d.AddHelp("require the module providing the package in oak.mod, or check the directory exists under the module root")
		}
		return
	}
	// A package that cannot be read is reported at the import that
	// asks for it (reportPackage).
	asked := l.importing
	l.importing = binding
	l.loadPackage(depDir, binding.Path, false)
	l.importing = asked
}

// markArgumentImports records, on the imports of pkg, that an argument
// named something through them: such an import is used (section 3.3).
func (l *moduleLoader) markArgumentImports(pkg *loadedPackage) {
	if pkg.imported == nil {
		return
	}
	used := map[*ast.ImportStatement]bool{}
	for _, entry := range pkg.imported.aliases {
		used[entry.statement] = used[entry.statement] || entry.used
	}
	for _, entry := range pkg.imported.selective {
		used[entry.statement] = used[entry.statement] || entry.used
	}
	for _, entry := range pkg.imported.opened {
		used[entry.statement] = used[entry.statement] || entry.used
	}
	for _, binding := range pkg.Imports {
		if used[binding.Statement] {
			binding.Used = true
		}
	}
}

// instantiate makes an instance of a generic package: it checks that the
// import supplies what the package's clause declares, holds each argument
// to its parameter's kind or contract, and writes the arguments where the
// parameters stand. A package that is not generic takes no arguments.
func (l *moduleLoader) instantiate(pkg *loadedPackage, arguments []ast.Expression, importer *importBinding) bool {
	var params []*ast.TypeParameter
	var clause *ast.PackageStatement
	for _, file := range pkg.Files {
		if len(file.Root.Statements) == 0 {
			continue
		}
		if c, ok := file.Root.Statements[0].(*ast.PackageStatement); ok && len(c.TypeParams) != 0 {
			if clause != nil && len(c.TypeParams) != len(clause.TypeParams) {
				l.reportAt(CodeGenericPackageArity, file.Path, c, "package parameter lists disagree between files")
				return false
			}
			clause, params = c, c.TypeParams
		}
	}
	if len(params) == 0 && len(arguments) == 0 {
		return true
	}
	if importer == nil {
		l.reportAt(CodeGenericPackageArity, pkg.Files[0].Path, clause, "generic package %s cannot be the root of a build", pkg.TemplatePath)
		return false
	}
	if len(params) != len(arguments) {
		l.reportAt(CodeGenericPackageArity, importer.File, importer.Statement, "package %s takes %d parameters but the import supplies %d arguments", pkg.TemplatePath, len(params), len(arguments))
		return false
	}
	if len(importer.given) != len(arguments) {
		// An argument was no argument, and the import said so.
		return false
	}
	given := map[string]givenArgument{}
	for i, param := range params {
		if param.Name == nil {
			return false
		}
		given[param.Name.Value] = importer.given[i]
	}
	// A parameter's kind and its contract are checked at the import site
	// by the type checker, against the argument as the importer's scope
	// gave it (section 6.7).
	for _, param := range params {
		if param.Constraint == nil {
			continue
		}
		argument := given[param.Name.Value]
		// `N: u32` is a value parameter: its argument is an integer
		// constant of that kind. The kinds are the checker's, and so is
		// the question whether the constant is of the kind, which a call
		// of a generic function asks of a type argument
		// (typechecker.TypeChecker.CheckParameterObligations).
		if kind, isIdent := param.Constraint.(*ast.Identifier); isIdent && typechecker.ConstParameterKind(kind.Value) {
			if _, isLiteral := argument.resolved.(*ast.IntegerLiteral); !isLiteral {
				l.reportAt(CodeGenericPackageArgument, importer.File, importer.Statement, "parameter %s: %s takes an integer constant, got %s", param.Name.Value, kind.Value, argument.written.String())
				return false
			}
			pkg.pendingParams = append(pkg.pendingParams, typechecker.ParameterObligation{
				Package:  pkg.TemplatePath,
				Param:    param.Name.Value,
				Argument: argument.written,
				Node:     importer.Statement,
				Value:    cloneSyntax(reflect.ValueOf(param)).Interface().(*ast.TypeParameter),
			})
			continue
		}
		constraint := cloneSyntax(reflect.ValueOf(param.Constraint)).Interface().(ast.Expression)
		pkg.pendingParams = append(pkg.pendingParams, typechecker.ParameterObligation{
			Package:    pkg.TemplatePath,
			Param:      param.Name.Value,
			Constraint: constraint,
			Argument:   argument.resolved,
			Node:       importer.Statement,
		})
	}
	return l.substituteParameters(pkg, given)
}

// The fields of the syntax tree that hold an identifier by its own type,
// and not as an expression, are names of two kinds. argumentNameFields
// are the ones that name a type or a value in scope, where a parameter of
// a generic package may stand and its argument is written. Every other
// one is a name the text gives something of its own, or a label, and the
// instance leaves it as it is written (TestEveryIdentifierFieldIsANameOrAUse
// holds the two lists to the tree).
var argumentNameFields = map[string]bool{
	"RecordLiteral.TypeName":          true,
	"RecordLiteral.Extension":         true,
	"VariantExpression.TypeName":      true,
	"VariantPattern.TypeName":         true,
	"AssignmentStatement.Name":        true,
	"ProtocolDeclaration.Resources":   true,
	"ProtocolTransition.Callable":     true,
	"ProtocolTransition.CallableType": true,
}

// ownNameFields are the other fields that hold an identifier by its own
// type: what a declaration, a binder, a state or a label is called.
var ownNameFields = map[string]bool{
	"ADTType.Name":                   true,
	"ADTVariant.Name":                true,
	"BindingPattern.Name":            true,
	"ConcurrentDeclaration.Name":     true,
	"FieldAccessorExpression.Field":  true,
	"FunctionLiteral.Arguments":      true,
	"FunctionParameter.Name":         true,
	"FunctionStatement.Name":         true,
	"ImportExpression.Path":          true,
	"ImportStatement.Alias":          true,
	"ImportStatement.Names":          true,
	"ImportStatement.Path":           true,
	"InterfaceMethod.Name":           true,
	"InterfaceType.Name":             true,
	"LiteralsDeclaration.Name":       true,
	"ModuleDeclaration.Name":         true,
	"PackageStatement.Name":          true,
	"ProtocolDeclaration.Initial":    true,
	"ProtocolDeclaration.Name":       true,
	"ProtocolFact.Markers":           true,
	"ProtocolFact.Name":              true,
	"ProtocolFairness.Step":          true,
	"ProtocolParameterMode.Name":     true,
	"ProtocolResultClause.Names":     true,
	"ProtocolTransition.From":        true,
	"ProtocolTransition.Name":        true,
	"ProtocolTransition.To":          true,
	"ReturnFieldContext.Binding":     true,
	"ReturnFieldContext.Constructor": true,
	"TagDeclaration.Name":            true,
	"TypeParameter.Name":             true,
	"VariableDeclaration.Name":       true,
	"VariantExpression.Variant":      true,
	"VariantPattern.Variant":         true,
}

var identifierListType = reflect.TypeOf([]*ast.Identifier(nil))

// parameterUses is what one declaration of a generic package does with
// the spellings of the package's parameters.
type parameterUses struct {
	// own are the identifiers that mean something the declaration binds
	// itself, the binders among them.
	own map[*ast.Identifier]bool
	// named are the identifiers in a field of argumentNameFields.
	named map[*ast.Identifier]bool
	// labels are the names after a dot.
	labels map[*ast.Identifier]bool
	// lost are the uses of a parameter as a type that the copy cannot
	// keep: a callee, or a type argument in brackets after a callee,
	// inside the scope of a value the declaration binds under the name.
	lost []lostUse
}

// lostUse is one such use, and the binder in whose scope it stands.
type lostUse struct {
	use    *ast.Identifier
	binder any
	form   string
}

// typeParametersOf lists the type parameters a node declares.
func typeParametersOf(node any) []*ast.TypeParameter {
	switch n := node.(type) {
	case *ast.FunctionStatement:
		return n.TypeParams
	case *ast.ADTType:
		return n.TypeParams
	case *ast.InterfaceType:
		return n.TypeParams
	}
	return nil
}

// usesOfParameters reads one declaration of a generic package. live are
// the parameters that no member of the package is spelled like.
func usesOfParameters(stmt ast.Statement, live map[string]bool) *parameterUses {
	uses := &parameterUses{own: map[*ast.Identifier]bool{}, named: map[*ast.Identifier]bool{}, labels: map[*ast.Identifier]bool{}}
	// applied are the names in brackets after a callee: `f[T](x)`.
	applied := map[*ast.Identifier]bool{}
	walkSyntax(reflect.ValueOf(stmt), func(node any) bool {
		// A declaration with a type parameter of the spelling means its
		// own parameter by it, wherever it stands inside.
		for _, param := range typeParametersOf(node) {
			if param == nil || param.Name == nil || !live[param.Name.Value] {
				continue
			}
			spelled := param.Name.Value
			walkSyntax(reflect.ValueOf(node), func(inner any) bool {
				if id, isIdentifier := inner.(*ast.Identifier); isIdentifier && id.Value == spelled {
					uses.own[id] = true
				}
				return true
			})
		}
		switch n := node.(type) {
		case *ast.IndexExpression:
			if id, isName := n.Index.(*ast.Identifier); isName && n.Dot {
				uses.labels[id] = true
			}
		case *ast.InvocationExpression:
			for head := n.Function; ; {
				application, isApplication := head.(*ast.IndexExpression)
				if !isApplication || application == nil || application.Dot {
					break
				}
				if id, isName := application.Index.(*ast.Identifier); isName {
					applied[id] = true
				}
				head = application.Left
			}
		}
		// The identifiers a node holds by their own type.
		value := reflect.ValueOf(node)
		if value.Kind() != reflect.Pointer || value.IsNil() || value.Elem().Kind() != reflect.Struct {
			return true
		}
		record := value.Elem()
		for i := 0; i < record.NumField(); i++ {
			field := record.Type().Field(i)
			if !field.IsExported() {
				continue
			}
			key := record.Type().Name() + "." + field.Name
			note := func(id *ast.Identifier) {
				if id == nil || !live[id.Value] {
					return
				}
				if argumentNameFields[key] {
					uses.named[id] = true
				} else {
					uses.own[id] = true
				}
			}
			// By the field's own type: an expression that happens to be
			// a name is no such field.
			switch field.Type {
			case identifierType:
				note(record.Field(i).Interface().(*ast.Identifier))
			case identifierListType:
				for _, id := range record.Field(i).Interface().([]*ast.Identifier) {
					note(id)
				}
			}
		}
		return true
	})
	// The names of a body, as the checker's scopes resolve them
	// (name_scopes.go): one that a binder of the declaration binds is the
	// declaration's own.
	walk := nameWalk{use: func(id *ast.Identifier, scope *nameScope, callee bool) {
		if id == nil || !live[id.Value] {
			return
		}
		entry := scope.entry(id.Value)
		if entry == nil {
			return
		}
		uses.own[id] = true
		if _, isType := entry.binder.(*ast.TypeParameter); isType {
			return
		}
		// A value in scope, and the name stands where the checker reads
		// a type before it asks the scope.
		switch {
		case callee:
			uses.lost = append(uses.lost, lostUse{use: id, binder: entry.binder, form: id.Value + "(...)"})
		case applied[id]:
			uses.lost = append(uses.lost, lostUse{use: id, binder: entry.binder, form: "a type argument " + id.Value})
		}
	}}
	if fn, isFunction := stmt.(*ast.FunctionStatement); isFunction {
		walk.function(fn, nil)
	} else {
		walk.statement(stmt, nil)
	}
	return uses
}

// binderPhrase names a binder of a body for a diagnostic.
func binderPhrase(binder any) string {
	switch b := binder.(type) {
	case *ast.VariableDeclaration:
		return "local"
	case *ast.BindingPattern:
		return "binder"
	case *ast.FunctionStatement:
		return "function"
	case *ast.FunctionParameter, *ast.Identifier:
		_ = b
		return "parameter"
	}
	return "name"
}

// substitution makes the files of an instance of the files of a generic
// package.
type substitution struct {
	l    *moduleLoader
	pkg  *loadedPackage
	file *packageFile
	// arguments maps the name of each parameter to its argument.
	arguments map[string]givenArgument
	ok        bool
}

// substituteParameters writes the arguments of an instance where the
// parameters of the package stand, in every file of pkg. It reports false
// where the copy cannot be made, with the reason reported.
func (l *moduleLoader) substituteParameters(pkg *loadedPackage, arguments map[string]givenArgument) bool {
	ok := true
	for _, file := range pkg.Files {
		for _, stmt := range file.Root.Statements {
			if clause, isClause := stmt.(*ast.PackageStatement); isClause {
				clause.TypeParams = nil
			}
		}
		s := &substitution{l: l, pkg: pkg, file: file, arguments: arguments, ok: true}
		s.statements(file.Root.Statements, nil)
		ok = ok && s.ok
	}
	return ok
}

// memberName is the name a statement declares in the package it stands
// in, or "".
func memberName(stmt ast.Statement) string {
	var name *ast.Identifier
	switch s := stmt.(type) {
	case *ast.FunctionStatement:
		if s.Receiver == nil {
			name = s.Name
		}
	case *ast.VariableDeclaration:
		name = s.Name
	case *ast.ADTType:
		name = s.Name
	case *ast.InterfaceType:
		name = s.Name
	case *ast.TagDeclaration:
		name = s.Name
	case *ast.ProtocolDeclaration:
		name = s.Name
	case *ast.LiteralsDeclaration:
		name = s.Name
	case *ast.ConcurrentDeclaration:
		name = s.Name
	}
	if name == nil {
		return ""
	}
	return name.Value
}

// statements substitutes in the statements of a package: of a file, or of
// a module nested in one, which is a package of its own. hidden are the
// parameters a member of an enclosing package is spelled like.
func (s *substitution) statements(stmts []ast.Statement, hidden map[string]bool) {
	live := map[string]bool{}
	for name := range s.arguments {
		if !hidden[name] {
			live[name] = true
		}
	}
	// A member of the package under a parameter's spelling is what the
	// spelling means in the package.
	for _, stmt := range stmts {
		delete(live, memberName(stmt))
	}
	if len(live) == 0 {
		return
	}
	for _, stmt := range stmts {
		switch decl := stmt.(type) {
		case *ast.PackageStatement:
			continue
		case *ast.ModuleDeclaration:
			if decl.Body != nil {
				inner := map[string]bool{}
				for name := range s.arguments {
					inner[name] = !live[name]
				}
				s.statements(decl.Body.Statements, inner)
			}
			continue
		}
		s.declaration(stmt, live)
	}
}

// declaration substitutes in one declaration of the package.
func (s *substitution) declaration(stmt ast.Statement, live map[string]bool) {
	uses := usesOfParameters(stmt, live)
	for _, lost := range uses.lost {
		s.refuseLost(lost)
	}
	if len(uses.lost) != 0 {
		return
	}
	stands := func(id *ast.Identifier) bool {
		return id != nil && id.Origin != ast.ResolvedIdentifier && live[id.Value] && !uses.own[id] && !uses.labels[id]
	}
	visitor := &syntaxVisitor{
		expr: func(slot reflect.Value) {
			id, isName := slot.Interface().(*ast.Identifier)
			if !isName || !stands(id) {
				return
			}
			slot.Set(reflect.ValueOf(copyAt(s.arguments[id.Value].resolved, id.Token)))
		},
		ident: func(id *ast.Identifier, label bool) {
			// What is left of the spelling here is no expression: a name
			// the text gives something of its own, or one of the fields
			// that name a type or a value by an identifier.
			if label || !stands(id) || !uses.named[id] {
				return
			}
			argument := s.arguments[id.Value]
			name, isName := argument.resolved.(*ast.Identifier)
			if !isName {
				s.ok = false
				s.l.reportAt(CodeGenericPackageArgument, s.file.Path, id, "parameter %s is used where only a type name can appear, but the argument %s is not a name", id.Value, argument.written.String())
				return
			}
			id.Value, id.Origin = name.Value, ast.ResolvedIdentifier
		},
	}
	holder := stmt
	visitor.walk(reflect.ValueOf(&holder).Elem(), false)
}

// refuseLost reports a use of a parameter that the copy cannot keep
// (OAK-T1007, as a generic function is told of its own type parameter;
// docs/spec/20-types.md section 11.2).
func (s *substitution) refuseLost(lost lostUse) {
	s.ok = false
	kind := binderPhrase(lost.binder)
	var at ast.Node = lost.use
	if name := binderName(lost.binder); name != nil {
		at = name
	}
	d := s.l.reportAt(typechecker.CodeNotSpecialized, s.file.Path, at,
		"the generic package %s is not instantiated: the %s %s has the name of its parameter %s, and %s under it would be read as the %s",
		s.pkg.TemplatePath, kind, lost.use.Value, lost.use.Value, lost.form, kind)
	d.AddNote("an instance is a copy of the package with each parameter replaced by its argument (docs/spec/83-modules.md section 6.7); this is a limit of that copy and no rule about the package, which is checked as any other when it is written at the argument")
	d.AddHelp("rename it")
}

// copyAt is a copy of a resolved argument that stands at the token of the
// parameter it replaces: every token of the copy takes that place, so a
// diagnostic about the instance names the file the package is written in
// at the parameter, and the copy has no place that a token of that file
// has.
func copyAt(resolved ast.Expression, at token.Token) ast.Expression {
	copied := cloneSyntax(reflect.ValueOf(&resolved).Elem()).Interface().(ast.Expression)
	placeTokens(reflect.ValueOf(&copied).Elem(), at)
	return copied
}

// placeTokens gives every token under value the place of at.
func placeTokens(value reflect.Value, at token.Token) {
	switch value.Kind() {
	case reflect.Pointer, reflect.Interface:
		if !value.IsNil() {
			placeTokens(value.Elem(), at)
		}
	case reflect.Struct:
		if value.Type() == tokenStructType {
			if value.CanSet() {
				placed := value.Interface().(token.Token)
				placed.SemanticContext = at.SemanticContext
				placed.Line, placed.Column = at.Line, at.Column
				placed.EndLine, placed.EndColumn = at.EndLine, at.EndColumn
				placed.ByteStart, placed.ByteEnd = at.ByteStart, at.ByteEnd
				value.Set(reflect.ValueOf(placed))
			}
			return
		}
		for _, i := range tokenFields(value.Type()) {
			placeTokens(value.Field(i), at)
		}
	case reflect.Slice:
		for i := 0; i < value.Len(); i++ {
			placeTokens(value.Index(i), at)
		}
	case reflect.Map:
		keys := value.MapKeys()
		sort.Slice(keys, func(i, j int) bool { return keys[i].String() < keys[j].String() })
		for _, key := range keys {
			entry := reflect.New(value.Type().Elem()).Elem()
			entry.Set(value.MapIndex(key))
			placeTokens(entry, at)
			value.SetMapIndex(key, entry)
		}
	}
}

// methodOnAnArgument reports the declared type a method's receiver names
// where the receiver is written with a parameter of the package: the
// method is then declared for a type of another package, the importer's
// or one it imports (section 6.5). A builtin type is no package's.
func methodOnAnArgument(fn *ast.FunctionStatement) (*ast.Identifier, bool) {
	if fn == nil || fn.Receiver == nil || fn.Receiver.Type == nil {
		return nil, false
	}
	base := firstIdentifier(fn.Receiver.Type)
	if base == nil || base.Origin != ast.ResolvedIdentifier || typechecker.BuiltinTypeName(base.Value) {
		return nil, false
	}
	return base, true
}

// argumentSpelling writes a resolved name as a message names it.
func argumentSpelling(name string) string {
	return strings.TrimSpace(modules.DemangleText(ast.SourceSpelling(name)))
}
