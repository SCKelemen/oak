package compiler

// Module system loader and elaborator (docs/spec/83-modules.md).
//
// A package build (Compilation.WithPackageDir) locates the module root
// (oak.mod), loads every package the root package transitively imports,
// checks package clauses and import paths, orders the packages
// (modules.Order), and elaborates the whole program into ONE flat syntax tree
// the existing pipeline already understands: every package-level declaration
// of an imported package is renamed to its injective internal name
// (modules.Mangle) throughout that package, and every qualified reference
// `alias.member` in an importing package is resolved — visibility and
// sealing decided by modules.Lookup — to that internal name. The root
// package keeps its source names, so single-file programs are unchanged.
//
// The elaborator is the single resolution authority for package members: the
// type checker, borrow checker, lowering, and backend never see an import.

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync"
	"unicode/utf16"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/stats"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/packageapi"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/source"
	"github.com/SCKelemen/oak/stdlib"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// Diagnostic codes of the module family (docs/spec/83-modules.md section 8).
const (
	// CodeImportPathInvalid rejects an import path outside the grammar of
	// section 3.1; the grammar is what makes the directory mapping
	// containment-safe.
	CodeImportPathInvalid = "OAK-M0101"
	// CodeImportUnresolvable rejects an import path that names no package
	// the build can see: no module provides it, the directory is missing
	// or empty, or the standard library package does not exist.
	CodeImportUnresolvable = "OAK-M0102"
	// CodePackageClause rejects a file without a leading package clause,
	// files of one directory disagreeing on the package name, an invalid
	// package name, or a name differing from the directory's import-path
	// segment.
	CodePackageClause = "OAK-M0103"
	// CodeImportCycle rejects a package graph with an import cycle; the
	// diagnostic names one concrete cycle.
	CodeImportCycle = "OAK-M0104"
	// CodeNoSuchMember rejects `alias.name` when the package declares no
	// such package-level name.
	CodeNoSuchMember = "OAK-M0105"
	// CodeMemberNotExported rejects `alias.name` when the declaration exists
	// but is not marked pub.
	CodeMemberNotExported = "OAK-M0106"
	// CodeImportAlias rejects alias misuse: a bare alias used as a value or
	// redeclared, two imports binding one alias to different paths, an
	// alias colliding with a package-level declaration or a compiler-known
	// library, and an unused import.
	CodeImportAlias = "OAK-M0107"
	// CodeReservedIdentifier rejects identifiers containing `__`, which are
	// reserved for internal names (the capture-freedom rule), and identifiers
	// ending in a native vector-ABI suffix owned by the backend.
	CodeReservedIdentifier = "OAK-M0108"
	// CodeSignatureMismatch rejects a sealed import whose package does not
	// provide a signature member with the demanded kind, and access through
	// a sealed import to a member outside the signature.
	CodeSignatureMismatch = "OAK-M0109"
	// CodeImportPlacement rejects `import(...)` anywhere other than a
	// top-level import statement or a top-level binding initializer, and
	// imports that follow declarations.
	CodeImportPlacement = "OAK-M0111"
	// CodeManifest rejects an unreadable or malformed oak.mod, a dependency
	// module that cannot be located, or a module whose manifest disagrees
	// with the path it was required under.
	CodeManifest = "OAK-M0112"
	// CodeMethodOrphan rejects a method whose receiver type belongs to
	// another package: methods are declared where their type is declared
	// (the orphan rule, section 6.5).
	CodeMethodOrphan = "OAK-M0114"
	// CodeOpenCollision rejects an `open import` whose exported names collide
	// with a declaration, an alias, a selective import, or another open
	// (section 3.2).
	CodeOpenCollision = "OAK-M0115"
	// CodeNestedModule rejects an ill-formed nested module: an invalid or
	// reserved name, a name declared twice in one package, or a name that a
	// subdirectory package also claims (section 3.5).
	CodeNestedModule = "OAK-M0116"
	// CodeGenericPackageArity rejects importing a generic package without
	// arguments, a non-generic package with arguments, or with the wrong
	// number of arguments (section 6.7).
	CodeGenericPackageArity = "OAK-M0305"
	// CodeGenericPackageArgument rejects an instantiation argument the
	// loader cannot resolve to a type or constant.
	CodeGenericPackageArgument = "OAK-M0302"
)

var nativeEntrySuffixes = [...]string{asm.VectorEntrySuffix(asm.ArchArm64), asm.VectorEntrySuffix(asm.ArchRV64)}

// reservedNativeABISuffix reports the backend-owned suffix whose spelling
// would make a source identifier collide with a generated vector entry.
func reservedNativeABISuffix(name string) string {
	for _, suffix := range nativeEntrySuffixes {
		if strings.HasSuffix(name, suffix) {
			return suffix
		}
	}
	return ""
}

// parseWithSourceNameChecks preserves diagnostics for source statements that a return
// may discard. Ordinary files without candidate spellings need no extra walk.
func parseWithSourceNameChecks(p *parser.Parser, text, path string, packageNames bool) (*ast.Program, []*diagnostic.Diagnostic) {
	candidate := packageNames && strings.Contains(text, "__")
	for _, suffix := range nativeEntrySuffixes {
		candidate = candidate || strings.Contains(text, suffix)
	}
	if !candidate {
		return p.ParseProgram(), nil
	}
	var original []*diagnostic.Diagnostic
	root := p.ParseProgramBeforeReturnLowering(func(root *ast.Program) {
		original = reservedIdentifierDiagnostics(root, path, packageNames)
	})
	return root, original
}

func reservedIdentifierDiagnostics(root *ast.Program, path string, packageNames bool) []*diagnostic.Diagnostic {
	var diagnostics []*diagnostic.Diagnostic
	(&syntaxVisitor{ident: func(id *ast.Identifier, label bool) {
		name := id.SourceSpelling()
		if label || name == "" || strings.Contains(name, ".") {
			return
		}
		var title string
		if packageNames && modules.Reserved(name) {
			title = fmt.Sprintf("identifier %q contains the reserved sequence __", name)
		} else if suffix := reservedNativeABISuffix(name); suffix != "" {
			title = fmt.Sprintf("identifier %q ends in reserved native ABI suffix %q", name, suffix)
		} else {
			return
		}
		// The file is the diagnostic's own, not a part of its text
		// (docs/spec/15-diagnostics.md section 10).
		d := diagnostic.NewDiagnosticFromNodeWithCode(id, "compiler", CodeReservedIdentifier, title)
		if path != "" {
			d.File = path
		}
		// The identifier is the program's, as it wrote it.
		d.AsWritten = true
		diagnostics = append(diagnostics, d)
	}}).walk(reflect.ValueOf(root), false)
	return diagnostics
}

// ModuleInfo is what elaboration hands the later phases.
type ModuleInfo struct {
	// NestedModules lists the packages declared as `module name { ... }`
	// blocks (section 3.5), in load order. API snapshots fail closed on them
	// until nested packages are projected separately (82-package-semver.md
	// section 6).
	NestedModules []string
	// NestedDeclarations are each nested module's elaborated declarations
	// (internal names), for API snapshots of nested packages.
	NestedDeclarations map[string][]ast.Statement
	// Public is the root package's own syntax, the surface API tooling
	// projects from.
	Public *ast.Program
	// OpaqueTypes maps an internal type name to its declaring package path
	// for every pub(opaque) declaration.
	OpaqueTypes map[string]string
	// Exports maps every loaded package path to its member table, so the
	// type checker can resolve uniform call syntax against the exported
	// functions of a receiver type's declaring package
	// (docs/spec/10-syntax.md section 13).
	Exports map[string]modules.Exports
	// Renames maps every loaded package path to the internal names
	// elaboration gave unqualified names in it: a member of
	// a package that is not the root, a name a selective or an open import
	// binds, and a callable of the root that is spelled like a builtin. A
	// member label is left as it is written, so uniform call syntax asks
	// here what an identifier of the label's spelling means in the package
	// of the call (docs/spec/10-syntax.md section 13).
	Renames map[string]map[string]string
	// Obligations are the sealed-import member types the type checker must
	// verify after checking the program.
	Obligations []typechecker.SignatureObligation
	// Parameters are the generic package instantiation constraints the
	// type checker must verify.
	Parameters []typechecker.ParameterObligation
	// SealedOpaque maps an internal type name to the packages that sealed
	// it as an abstract type member.
	SealedOpaque map[string]map[string]bool
	// PreludeCore requests the core prelude (std.oak) because a standard
	// library package was imported; `import(std)` requests the full one.
	PreludeCore bool
	// AsmUnits are the asm units of imported standard library packages,
	// their function names already rewritten to the packages' internal
	// names, ready for the stitching pass (docs/spec/94-assembler.md).
	AsmUnits []SourceText
	// LibraryNames maps the flat names of imported standard library
	// packages' exports to their internal names, for the library sugar.
	LibraryNames map[string]string
	// Sealed lists every sealed import of the build with the canonical
	// member contract each signature demands, for offline compatibility
	// checks against a dependency's API snapshot
	// (docs/spec/82-package-semver.md section 8).
	Sealed []SealedImport
	// Abstract maps each fresh abstract type (one per sealed binding and
	// type member) to the internal name of its underlying type.
	Abstract map[string]string
	// Packages lists the loaded package paths in compile order (root last).
	Packages []string
	// ModuleOf maps each loaded package path to the path of the module that
	// contains it. Standard library packages and the spliced prelude have no
	// module and are absent.
	ModuleOf map[string]string
	// ModuleProfiles maps a module path to the discipline profile its
	// manifest declares ("" when it declares none).
	ModuleProfiles map[string]string
	// ModuleAdmits maps a module path to the recorded-assumption codes its
	// manifest admits (`admit <code>`, 85-discipline.md section 7): under
	// the strict profile these stay recorded but do not reject the module's
	// own packages.
	ModuleAdmits map[string]map[string]bool
	// RootModule is the module path of the build root ("" outside a module).
	RootModule string
	// Links lists the native inputs the build links, in link order
	// (docs/spec/83-modules.md section 4.6): the root module's `link` and
	// `framework` lines in declaration order, then every dependency module
	// that contributes a loaded package, by module path. Object paths are
	// absolute, resolved against the declaring module's root and
	// containment-checked; a framework carries its name.
	Links []LinkInput
	// Steady maps the internal name of each steady-state entry point the
	// root manifest names (`steady <package> <fn>`, 85-discipline.md section
	// 4) to its source spelling, for the implicit forbids { Memory.Allocate }.
	Steady map[string]string
	// RootPackage is the import path of the build root package.
	RootPackage string
	// RootFile is the file of a root package that is one file given alone
	// (Compilation.WithFile), as the command named it: the tree's Source is
	// then that file and its text. It is empty for a package directory and
	// for a session, whose Source is a directory.
	RootFile string
	// Imports maps every loaded package to the packages it imports (sorted),
	// the edges of the import graph, for `oak list` and `oak mod why`.
	Imports map[string][]string
	// Qualifiers lists, per loaded package, the qualified imports it binds
	// (alias order), so a diagnostic about an unqualified use of an imported
	// member can name the spelling that is in scope (OAK-M0117).
	Qualifiers map[string][]ImportQualifier
	// StandardLibrary marks the loaded standard library packages, which have
	// no module and are judged under the default profile.
	StandardLibrary map[string]bool
	// SourceFiles lists the absolute paths of every disk file read during
	// loading (.oak, .oakasm, oak.mod), sorted and deduplicated.
	SourceFiles []string
	// SourceDirs lists every package directory scanned for source files during
	// loading, sorted by path.
	SourceDirs []SourceDirInput
	// AbsentFiles lists manifest paths checked and found absent during module
	// lookup (ancestor oak.mod searches and vendor/<mod>/oak.mod overrides).
	AbsentFiles []string
	// NoSourceDirs lists nested-module conflict directories that held no .oak
	// files during loading.
	NoSourceDirs []string
	// CachedModules lists module cache directories verified during loading.
	CachedModules []CachedModuleInput
}

// SourceDirInput is a package directory scanned for source files during module
// loading.
type SourceDirInput struct {
	Path         string
	IncludeAsm   bool
	IncludeTests bool
}

// CachedModuleInput is a dependency directory loaded from $OAKMODCACHE.
type CachedModuleInput struct {
	Dir          string
	PinnedDigest string
}

// BuildInputs describes every file system input observed while loading a
// compilation's sources, manifests, and native link inputs.
type BuildInputs struct {
	// FileDigests holds the SHA-256 of the consumed bytes for each path in Files.
	// It is nil if repeated reads observed different contents or directory entries.
	FileDigests map[string]string
	// DirFiles lists the filenames selected from each scanned package directory.
	DirFiles      map[string][]string
	Files         []string
	Dirs          []SourceDirInput
	AbsentFiles   []string
	NoSourceDirs  []string
	CachedModules []CachedModuleInput
	Links         []LinkInput
	RootPackage   string
	RootModule    string
}

// ImportQualifier is one qualified import of a package: the alias it binds
// and the package behind it. Sealed is the signature's member set when the
// import is sealed (nil otherwise): only those members are visible through
// the alias.
type ImportQualifier struct {
	Alias string
	// Package is the loaded package's identity (an instance path for a
	// generic package); Display is the import path as written.
	Package string
	Display string
	Sealed  map[string]bool
}

// sugarPackage reports whether compiler-generated library sugar names the
// package's exported members by their own spelling (stdlib.SugarPackages).
func sugarPackage(path string) bool {
	for _, sugar := range stdlib.SugarPackages {
		if sugar == path {
			return true
		}
	}
	return false
}

// bootstrapImports are the prelude-style imports the standard-library
// loader splices in unqualified (docs/spec/83-modules.md section 9).
var bootstrapImports = map[string]bool{"std": true, "testing": true}

type packageFile struct {
	Path string
	Text string
	Root *ast.Program
	File *source.File

	// Violations observed before return lowering could erase the occurrence.
	returnSourceDiagnostics []*diagnostic.Diagnostic
}

type importBinding struct {
	Alias     string
	Path      string
	Signature ast.Expression
	Statement *ast.ImportStatement
	File      string
	Used      bool
	// Selective lists the unqualified names of `{ f, g } := import(path)`.
	Selective []*ast.Identifier
	// Open marks `open import(path)`: every exported member is bound
	// unqualified once the package is loaded (elaborate).
	Open bool
	// Arguments instantiate a generic package; Template is the generic
	// package's path when Path names an instance.
	Arguments []ast.Expression
	Template  string
	// resolved signature members (nil when unsealed)
	sig      *modules.Signature
	sigOrder []string
	sigKinds map[string]modules.MemberKind
	shape    *ast.RecordLiteral
	// abstract type members: source name -> fresh internal type name
	abstractNames map[string]string
	// value members whose signature mentions abstract members: coercions
	// to insert at call sites (parameter positions and result)
	coerce map[string]*memberCoercion
}

// memberCoercion records where a sealed value member's signature uses
// abstract type members: params[i] and result name the fresh type or "".
type memberCoercion struct {
	params []string
	result string
	// value is the fresh type of a non-function member of abstract type.
	value string
}

type loadedPackage struct {
	Path    string
	Dir     string
	Name    string
	IsRoot  bool
	Files   []*packageFile
	Imports map[string]*importBinding // by alias
	Edges   []string                  // imported package paths
	Exports modules.Exports
	Renames map[string]string
	// LayoutNamed are the functions of the root with a body that are
	// spelled like a layout query, each with its internal name. They are
	// renamed by a walk of their own, which leaves the queries their
	// spelling (shadowLayoutNamedFunctions), and are not in Renames, which
	// the elaborator applies to every identifier.
	LayoutNamed map[string]string
	// TemplatePath is the generic package's import path when this package
	// is an instantiation (Path carries the arguments after '@').
	TemplatePath string
	// Selective maps unqualified selective-import names to their binding.
	Selective map[string]*importBinding
	// pendingParams are instantiation constraints awaiting the instance's
	// rename table (finishPackage).
	pendingParams []typechecker.ParameterObligation
	// arguments are the names the arguments of a generic package's
	// instantiation are spelled with, once resolved in the importer
	// (instantiate). They stand in the instance where its parameters did,
	// and name what the importer named: when the importer is the root, a
	// declaration of the root (elaborate).
	arguments map[string]bool
	Bootstrap map[string]*ast.ImportStatement
	// statements after elaboration, in source order across files
	Statements []ast.Statement
}

// LinkInput is one native input a manifest declares for the C compiler
// (docs/spec/83-modules.md section 4.6).
type LinkInput struct {
	// Module is the path of the module whose manifest declares the input.
	Module string
	// Kind is "object" for a `link` line (Path is the absolute path of the
	// archive or object), "framework" for a `framework` line (Path is the
	// framework name), or "source" for the C shim a standard library
	// realization links (Path is the file name to write Source under). An
	// "sdk" input is a target archive shipped alongside the Oak executable.
	Kind string
	Path string
	// Source is the C text of a "source" input (stdlib.NativeShims).
	Source string
}

// SealedImport is one sealed import's contract: the dependency package and
// the members the importing package relies on.
type SealedImport struct {
	Importer string
	Alias    string
	Package  string
	Members  []SealedMember
}

// SealedMember is one signature member: a type member (Kind "type") or a
// value member with the canonical type text the signature requires, spelled
// as the dependency's own snapshot spells it.
type SealedMember struct {
	Name string
	Kind string
	Type string
}

type moduleRoot struct {
	Dir      string
	Manifest modules.Manifest
}

type moduleLoader struct {
	// importing is the import whose package is being loaded, where a
	// package directory that cannot be read is reported (reportPackage).
	importing *importBinding
	// realizations maps a library import path replaced by a standard
	// library realization (`replace io => ionative`) to that realization,
	// so the realization's shim links (collectLinks).
	realizations map[string]string
	// nested are the packages declared by nested-module blocks.
	nested []string
	// rootNames are the spellings the members of the root package stand
	// under in the one scope the checker has: the root keeps its source
	// names (merge), so these are the names another package could meet
	// (orderAndElaborate, elaborate).
	rootNames map[string]bool
	// refinements are the names each package declares a refinement
	// under, as its source writes them, by package path.
	refinements map[string]map[string]bool
	comp        Compilation
	cache       string
	root        *moduleRoot
	located     map[string]*moduleRoot
	packages    map[string]*loadedPackage
	diagnostics []*diagnostic.Diagnostic
	nextFileID  source.ID
	opaque      map[string]string
	sealed      map[string]map[string]bool
	abstract    map[string]string
	sealedList  []SealedImport
	preludeCore bool
	asmUnits    []SourceText
	parameters  []typechecker.ParameterObligation
	obligations []typechecker.SignatureObligation
	// statements is set while a session's own sources are parsed, when the
	// compilation admits statements at their top level
	// (compiler/top_level.go). Every other source is a file.
	statements bool
	// File-system inputs consulted during loading, for front-end build caching.
	sourceFiles   map[string]bool
	sourceDirs    map[string]SourceDirInput
	absentFiles   map[string]bool
	noSourceDirs  map[string]bool
	cachedModules map[string]CachedModuleInput
}

// A loader can visit one source more than once, e.g. for generic packages.
// Different observations cannot describe a reusable build.
type buildSourceSnapshot struct {
	dirs    map[string][]string
	files   map[string]string
	changed bool
}

func newBuildSourceSnapshot() *buildSourceSnapshot {
	return &buildSourceSnapshot{files: make(map[string]string), dirs: make(map[string][]string)}
}

func (s *buildSourceSnapshot) record(path, text string) {
	sum := sha256.Sum256([]byte(text))
	digest := hex.EncodeToString(sum[:])
	if old, ok := s.files[path]; ok && old != digest {
		s.changed = true
	}
	s.files[path] = digest
}

func (l *moduleLoader) recordFile(path, text string) {
	if path == "" {
		return
	}
	if abs, err := filepath.Abs(path); err == nil {
		l.sourceFiles[abs] = true
		if snap := l.comp.buildSnapshot; snap != nil {
			snap.record(abs, text)
		}
		if observe := l.comp.inputObserver; observe != nil {
			kind := InputSource
			if filepath.Base(abs) == modules.ManifestFile {
				kind = InputManifest
			}
			observe(kind, abs)
		}
	}
}

func (l *moduleLoader) recordDir(dir string, names []string, includeAsm, includeTests bool) {
	if dir == "" || dir == "<stdlib>" {
		return
	}
	abs, err := filepath.Abs(dir)
	if err != nil {
		return
	}
	prev := l.sourceDirs[abs]
	if snap := l.comp.buildSnapshot; snap != nil {
		files := slices.Clone(names)
		if includeAsm {
			for _, unit := range l.comp.options.AsmUnits {
				path, err := filepath.Abs(unit.Path)
				if err == nil && filepath.Dir(path) == abs {
					files = append(files, filepath.Base(path))
				}
			}
			sort.Strings(files)
		}
		if old, ok := snap.dirs[abs]; ok && !slices.Equal(old, files) {
			snap.changed = true
		}
		snap.dirs[abs] = files
	}
	prev.Path = abs
	prev.IncludeAsm = prev.IncludeAsm || includeAsm
	prev.IncludeTests = prev.IncludeTests || includeTests
	l.sourceDirs[abs] = prev
}

func (l *moduleLoader) recordAbsentFile(path string) {
	if path == "" {
		return
	}
	if abs, err := filepath.Abs(path); err == nil {
		l.absentFiles[abs] = true
	}
}

func (l *moduleLoader) recordNoSourceDir(dir string) {
	if dir == "" {
		return
	}
	if abs, err := filepath.Abs(dir); err == nil {
		l.noSourceDirs[abs] = true
	}
}

func (l *moduleLoader) recordCachedModule(dir, pinnedDigest string) {
	if dir == "" {
		return
	}
	if abs, err := filepath.Abs(dir); err == nil {
		l.cachedModules[abs] = CachedModuleInput{Dir: abs, PinnedDigest: pinnedDigest}
	}
}

// WithPackageDir configures a whole-package build: dir is compiled as the
// root package together with every package it imports, resolved through the
// enclosing module's oak.mod (docs/spec/83-modules.md section 4).
func (comp Compilation) WithPackageDir(dir string) Compilation {
	comp.packageDir = dir
	// Assembler units live beside the root package's sources: every
	// `*.oakasm` in dir joins the build (docs/spec/94-assembler.md §7), its
	// functions pairing with the package's definition-less declarations.
	if entries, err := os.ReadDir(dir); err == nil {
		names := make([]string, 0)
		for _, entry := range entries {
			name := entry.Name()
			if !entry.IsDir() && strings.HasSuffix(name, ".oakasm") && !strings.HasPrefix(name, ".") {
				names = append(names, name)
			}
		}
		sort.Strings(names)
		for _, name := range names {
			path := filepath.Join(dir, name)
			if text, err := os.ReadFile(path); err == nil {
				comp = comp.WithAsmUnit(path, string(text))
			}
		}
	}
	return comp
}

// WithTestFiles includes `*_test.oak` files of the root package in a
// package build (the `oak test` runner's contract).
func (comp Compilation) WithTestFiles(include bool) Compilation {
	comp.includeTests = include
	return comp
}

// WithModuleCache sets the directory where required modules are looked up
// as `<path>@v<version>`; the default is $OAKMODCACHE.
func (comp Compilation) WithModuleCache(dir string) Compilation {
	comp.moduleCache = dir
	return comp
}

// WithOverlay makes the loader read the given files from memory instead of
// disk: keys are absolute paths, values the current contents. The language
// server uses it for open documents; the files on disk are never written.
func (comp Compilation) WithOverlay(files map[string]string) Compilation {
	overlay := map[string]string{}
	for path, text := range comp.overlay {
		overlay[path] = text
	}
	for path, text := range files {
		if abs, err := filepath.Abs(path); err == nil {
			overlay[abs] = text
		}
	}
	comp.overlay = overlay
	return comp
}

// WithReplace lays a `replace path => dir` directive over the root module's
// manifest for this build only; the manifest on disk is never rewritten.
// `oak mod try` uses it to build against a local candidate of a dependency
// (docs/spec/82-package-semver.md section 8).
func (comp Compilation) WithReplace(path, dir string) Compilation {
	replaces := map[string]string{}
	for k, v := range comp.replaces {
		replaces[k] = v
	}
	replaces[path] = dir
	comp.replaces = replaces
	return comp
}

// WithSessionSources configures an in-memory root package: files are named
// sources, and imports resolve through the module enclosing moduleDir (the
// working directory, typically) as if the package lived at
// `<module path>/repl`. Nothing is written to disk. It is the REPL's
// session. A file given alone holds its one source in memory the same way
// and is the package of its directory (WithFile). The sources are held to
// a file's rules like those of a package directory; what a session needs
// beside them it asks for: statements at the top level
// (WithTopLevelStatements) and imports ahead of their use
// (WithImportsBeforeUse).
func (comp Compilation) WithSessionSources(moduleDir string, files map[string]string) Compilation {
	comp.packageDir = moduleDir
	comp.sessionFiles = files
	return comp
}

// WithFile configures the root package of one file: the file at path,
// whose text is text, given to a command by itself. A file given alone is
// the root package of one file (docs/spec/83-modules.md section 2, the
// single-file rule; docs/spec/115-tooling.md section 1), so it is loaded
// as the package of the directory that holds it is loaded, by the loader
// that loads that directory, with this one file for its sources:
//
//   - the package is the directory's: outside a module it is `main`, and
//     in a module it has the directory's import path, under the manifest
//     above it (its profile, its admissions, its steady entries and link
//     inputs, the modules it requires and replaces);
//   - the file is held to every rule of a file of a package, by the code
//     that holds a directory's files to it: its clause, the place and the
//     use of its imports, one declaration of a name, the reserved
//     spellings, its nested modules (section 3.5);
//   - sibling files are not part of it, and neither are the assembler
//     units beside it, which a package directory takes
//     (docs/spec/94-assembler.md section 7), nor `*_test.oak` files.
//
// The file is named as path names it in every diagnostic and in the
// emitted C, and nothing is read from disk for it: text stands for the
// file, which is how a language server gives an open document.
//
// A file used to take one of two other ways. One whose only imports were
// import(std) and import(testing) compiled as a bare source (WithSource),
// which has no loader, so what the loader does for a package and that
// path did not was found one program at a time: a nested module was an
// unknown statement to the checker, a package clause was not read, the
// manifest above the file did not apply. One that imported a package by
// path compiled as the root of a session (WithSessionSources), named
// `<module>/repl`, which no manifest's steady entry names. WithSource
// stays for a text that has no directory: what the compiler writes and
// parses, the joined files of `oak test`, a tool's own input.
func (comp Compilation) WithFile(path, text string) Compilation {
	comp.packageDir = filepath.Dir(path)
	comp.sessionFiles = map[string]string{path: text}
	comp.rootFile = path
	comp.source = SourceText{Path: path, Text: text}
	return comp
}

func (comp Compilation) parsePackageBuild() (*SyntaxTree, error) {
	loader := &moduleLoader{
		comp:          comp,
		cache:         comp.moduleCache,
		located:       map[string]*moduleRoot{},
		packages:      map[string]*loadedPackage{},
		opaque:        map[string]string{},
		sealed:        map[string]map[string]bool{},
		abstract:      map[string]string{},
		sourceFiles:   map[string]bool{},
		sourceDirs:    map[string]SourceDirInput{},
		absentFiles:   map[string]bool{},
		noSourceDirs:  map[string]bool{},
		cachedModules: map[string]CachedModuleInput{},
	}
	if loader.cache == "" {
		loader.cache = os.Getenv("OAKMODCACHE")
	}
	if comp.sessionFiles == nil {
		for _, unit := range comp.options.AsmUnits {
			loader.recordFile(unit.Path, unit.Text)
		}
	}
	if comp.sessionFiles != nil {
		tree, ok := loader.loadSession(comp.packageDir, comp.sessionFiles)
		if !ok || len(loader.diagnostics) != 0 {
			if len(loader.diagnostics) == 0 {
				return nil, fmt.Errorf("modules failed")
			}
			return nil, &DiagnosticError{Phase: loader.failedPhase(), Diagnostics: loader.diagnostics}
		}
		return tree, nil
	}
	tree, ok := loader.load(comp.packageDir)
	if !ok || len(loader.diagnostics) != 0 {
		if len(loader.diagnostics) == 0 {
			return nil, fmt.Errorf("modules failed")
		}
		return nil, &DiagnosticError{Phase: loader.failedPhase(), Diagnostics: loader.diagnostics}
	}
	return tree, nil
}

// failedPhase names the phase of a load the loader rejected: syntax errors
// alone are the syntax phase, as they are for a single source
// (Compilation.Parse), so a file and the directory that holds it report one
// mistake the same way; anything else is the loader's own phase.
func (l *moduleLoader) failedPhase() string {
	for _, d := range l.diagnostics {
		if d.Category != diagnostic.CategoryParser {
			return "modules"
		}
	}
	return syntaxPhase
}

func (l *moduleLoader) report(code string, node ast.Node, format string, args ...interface{}) *diagnostic.Diagnostic {
	title := fmt.Sprintf(format, args...)
	var d *diagnostic.Diagnostic
	if node != nil {
		d = diagnostic.NewDiagnosticFromNodeWithCode(node, "compiler", code, title)
	} else {
		d = diagnostic.NewDiagnosticWithCode(lsp.Range{}, "compiler", code, title)
	}
	// A reserved identifier, alias or module name, and an import path
	// outside the grammar, are quoted as the program wrote them. Such a
	// text may hold the sequence that an internal name is made with, and a
	// renderer that decoded it would print a name the program does not
	// have (docs/spec/15-diagnostics.md section 4).
	d.AsWritten = code == CodeReservedIdentifier || code == CodeImportPathInvalid
	l.diagnostics = append(l.diagnostics, d)
	return d
}

// The loader's diagnostics name a place in one of four ways, and every
// report goes through the helper of its kind
// (docs/spec/15-diagnostics.md section 10):
//
//   - reportIn, and reportAt, which is its older name: a node of a source
//     file. The file is the diagnostic's own, so it is rendered
//     `file:line:column` as a diagnostic of a later phase is.
//   - reportDirective: a directive of an oak.mod, which has no syntax tree:
//     the manifest and the line of the directive.
//   - reportFile: a file as a whole, which could not be read.
//   - reportBuild: the build as a whole, or a directory, where there is no
//     file to name.

func (l *moduleLoader) reportAt(code string, file string, node ast.Node, format string, args ...interface{}) *diagnostic.Diagnostic {
	return l.reportIn(code, file, node, format, args...)
}

// reportIn records a diagnostic at node in file. The file is the
// diagnostic's own, so it is rendered `file:line:column` and carried on
// Diagnostic.File for the language server and other consumers.
func (l *moduleLoader) reportIn(code string, file string, node ast.Node, format string, args ...interface{}) *diagnostic.Diagnostic {
	d := l.report(code, node, format, args...)
	d.File = file
	return d
}

// reportFile records a diagnostic about a file as a whole.
func (l *moduleLoader) reportFile(code string, file string, format string, args ...interface{}) *diagnostic.Diagnostic {
	d := l.report(code, nil, format, args...)
	d.File = file
	return d
}

// reportBuild records a diagnostic about the build as a whole: a
// directory that is not a package, a module that nothing provides.
func (l *moduleLoader) reportBuild(code string, format string, args ...interface{}) *diagnostic.Diagnostic {
	return l.report(code, nil, format, args...)
}

// reportPackage records a diagnostic about a package directory that cannot
// be read: at the import that asks for the package, and about the build as
// a whole for the root package, which the command named.
func (l *moduleLoader) reportPackage(isRoot bool, code string, format string, args ...interface{}) *diagnostic.Diagnostic {
	if isRoot || l.importing == nil || l.importing.Statement == nil {
		return l.reportBuild(code, format, args...)
	}
	return l.reportIn(code, l.importing.File, l.importing.Statement, format, args...)
}

// reportDirective records a diagnostic about a directive of a module's
// manifest, `require path` or `link lib.a`: at its line of that oak.mod
// when the manifest has the directive, and about the manifest otherwise.
func (l *moduleLoader) reportDirective(code string, root *moduleRoot, directive []string, format string, args ...interface{}) *diagnostic.Diagnostic {
	if root == nil {
		return l.reportBuild(code, format, args...)
	}
	d := l.reportFile(code, filepath.Join(root.Dir, modules.ManifestFile), format, args...)
	if len(directive) != 0 {
		if at, found := root.Manifest.Directive(directive[0], directive[1:]...); found {
			d.Range = manifestRange(at)
		}
	}
	return d
}

// manifestErrorLine reads the line out of an error of the manifest parser,
// `oak.mod:3: duplicate module directive`: the message without it, and the
// range of that line's text.
func manifestErrorLine(message, text string) (string, lsp.Range) {
	rest, found := strings.CutPrefix(message, modules.ManifestFile+":")
	if !found {
		return message, lsp.Range{}
	}
	number, title, found := strings.Cut(rest, ": ")
	line, err := strconv.Atoi(number)
	lines := strings.Split(text, "\n")
	if !found || err != nil || line < 1 || line > len(lines) {
		return message, lsp.Range{}
	}
	raw := lines[line-1]
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return message, lsp.Range{}
	}
	start := utf16Length(raw[:strings.Index(raw, trimmed)])
	return title, lsp.Range{
		Start: lsp.Position{Line: line - 1, Character: start},
		End:   lsp.Position{Line: line - 1, Character: start + utf16Length(trimmed)},
	}
}

// byteOffsetRange is the place of one byte of a text: its line, and the
// column after the text that precedes it on that line.
func byteOffsetRange(text string, offset int) lsp.Range {
	if offset < 0 || offset > len(text) {
		return lsp.Range{}
	}
	before := text[:offset]
	line := strings.Count(before, "\n")
	column := utf16Length(before[strings.LastIndexByte(before, '\n')+1:])
	return lsp.Range{
		Start: lsp.Position{Line: line, Character: column},
		End:   lsp.Position{Line: line, Character: column + 1},
	}
}

// utf16Length is the length of a text in UTF-16 code units, the unit of a
// column (docs/spec/15-diagnostics.md section 10).
func utf16Length(text string) int {
	return len(utf16.Encode([]rune(text)))
}

// manifestRange is the range of a directive's line.
func manifestRange(at modules.DirectiveLine) lsp.Range {
	return lsp.Range{
		Start: lsp.Position{Line: at.Line - 1, Character: at.Column - 1},
		End:   lsp.Position{Line: at.Line - 1, Character: at.EndColumn - 1},
	}
}

// requirementDirective is the directive of the root manifest that says
// where a required module comes from: its replace directive when it has
// one, its require directive otherwise.
func (l *moduleLoader) requirementDirective(path string) []string {
	if l.root == nil {
		return nil
	}
	if _, replaced := l.root.Manifest.Replaces[path]; replaced {
		return []string{"replace", path}
	}
	return []string{"require", path}
}

// load drives the build: module root, package graph, order, elaboration.
func (l *moduleLoader) load(dir string) (*SyntaxTree, bool) {
	absDir, err := filepath.Abs(dir)
	if err != nil {
		l.reportBuild(CodeManifest, "package directory %s: %v", dir, err)
		return nil, false
	}
	info, err := os.Stat(absDir)
	if err != nil || !info.IsDir() {
		l.reportBuild(CodeManifest, "package directory %s is not a directory", dir)
		return nil, false
	}
	rootPath := "main"
	if root, found := l.findModuleRoot(absDir); found {
		if !l.locateDependencies() {
			return nil, false
		}
		path, inside := packagePathIn(root, absDir)
		if !inside {
			l.reportBuild(CodeManifest, "package directory %s is outside module root %s", absDir, root.Dir)
			return nil, false
		}
		rootPath = path
	} else if len(l.diagnostics) != 0 {
		return nil, false
	}
	rootPkg := l.loadPackage(absDir, rootPath, true)
	if rootPkg == nil {
		return nil, false
	}
	if len(l.diagnostics) != 0 {
		return nil, false
	}
	return l.orderAndElaborate(rootPkg)
}

// packagePathIn is the import path of the package in directory dir of the
// module at root: the module's path, and below it the directory's place
// in the module (docs/spec/83-modules.md section 4.1).
func packagePathIn(root *moduleRoot, dir string) (string, bool) {
	rel, err := filepath.Rel(root.Dir, dir)
	if err != nil {
		return "", false
	}
	if rel == "." {
		return root.Manifest.Path, true
	}
	return root.Manifest.Path + "/" + filepath.ToSlash(rel), true
}

// orderAndElaborate orders the loaded graph, elaborates every package in
// dependency order, and merges the program.
func (l *moduleLoader) orderAndElaborate(rootPkg *loadedPackage) (*SyntaxTree, bool) {
	// The builtin is_valid_utf8, and str_from_utf8 through it, lower to the
	// standard library's vector validator utf8.valid (docs/spec/70-strings.md
	// section 8; Oak.Utf8Blocks.program_valid is the proof it decides the
	// same Table 3-7 model): a program that reaches either loads `utf8`
	// implicitly, so the backend can call it.
	if l.reachesUtf8Builtin() {
		if existing, loaded := l.packages["utf8"]; loaded && existing.Dir != "<stdlib>" {
			l.reportBuild(CodeImportUnresolvable, "the import path %q is taken by a module package, but is_valid_utf8 lowers to the standard library's utf8 package", "utf8")
			return nil, false
		} else if !loaded {
			if l.loadStdlibPackage("utf8", stdlib.Packages["utf8"]) == nil || len(l.diagnostics) != 0 {
				return nil, false
			}
		}
	}
	// Order the closed graph.
	nodes := make([]string, 0, len(l.packages))
	graph := map[string][]string{}
	for path, pkg := range l.packages {
		nodes = append(nodes, path)
		graph[path] = pkg.Edges
	}
	order, stuck := modules.Order(nodes, graph)
	if len(stuck) != 0 {
		cycle := modules.ImportCycle(stuck, graph)
		var node ast.Node
		var file string
		if first := l.packages[cycle[0]]; first != nil {
			for _, alias := range sortedAliases(first.Imports) {
				binding := first.Imports[alias]
				if len(cycle) > 1 && binding.Path == cycle[1] || len(cycle) == 1 && binding.Path == cycle[0] {
					node = binding.Statement
					file = binding.File
					break
				}
			}
		}
		d := l.reportIn(CodeImportCycle, file, node, "import cycle: %s", strings.Join(append(cycle, cycle[0]), " -> "))
		d.AddNote("packages form a directed acyclic graph; move the shared declarations into a package both sides import")
		return nil, false
	}
	// What the root declares is known before any package is elaborated:
	// no other package names it (elaborate).
	l.rootNames = unqualifiedNamesOf(rootPkg)
	l.freeLanguageNames(rootPkg)
	// Which declarations are refinements is read from every package as
	// its source writes it, before elaboration gives the names their
	// internal spellings: an importer asks it of a package that is
	// elaborated already (meansTheBuiltin).
	l.refinements = map[string]map[string]bool{}
	for _, path := range order {
		pkg := l.packages[path]
		if pkg == nil {
			continue
		}
		names := map[string]bool{}
		for _, file := range pkg.Files {
			for _, stmt := range declarationsOf(file) {
				if adt, isADT := stmt.(*ast.ADTType); isADT && adt.Name != nil && adt.Refinement != nil {
					names[adt.Name.Value] = true
				}
			}
		}
		l.refinements[path] = names
	}
	// Elaborate dependencies first so their exports are known to importers.
	for _, path := range order {
		l.elaborate(l.packages[path])
	}
	if len(l.diagnostics) != 0 {
		return nil, false
	}
	return l.merge(order, rootPkg), true
}

// loadSession builds an in-memory root package (WithSessionSources) inside
// the module enclosing moduleDir, or outside any module when there is none.
func (l *moduleLoader) loadSession(moduleDir string, files map[string]string) (*SyntaxTree, bool) {
	absDir, err := filepath.Abs(moduleDir)
	if err != nil {
		l.reportBuild(CodeManifest, "session directory %s: %v", moduleDir, err)
		return nil, false
	}
	rootPath := "main"
	if root, found := l.findModuleRoot(absDir); found {
		if !l.locateDependencies() {
			return nil, false
		}
		rootPath = root.Manifest.Path + "/repl"
		if l.comp.rootFile != "" {
			// A file given alone is the package of its directory, of one
			// file (WithFile): it has the path load gives that directory,
			// so a nested module of it, a steady entry of the manifest and
			// a diagnostic name the package one way.
			path, inside := packagePathIn(root, absDir)
			if !inside {
				l.reportBuild(CodeManifest, "package directory %s is outside module root %s", absDir, root.Dir)
				return nil, false
			}
			rootPath = path
		}
	} else if len(l.diagnostics) != 0 {
		return nil, false
	}
	pkg := &loadedPackage{
		Path:         rootPath,
		Dir:          absDir,
		IsRoot:       true,
		TemplatePath: rootPath,
		Imports:      map[string]*importBinding{},
		Selective:    map[string]*importBinding{},
		Exports:      modules.Exports{},
		Renames:      map[string]string{},
		Bootstrap:    map[string]*ast.ImportStatement{},
	}
	l.packages[rootPath] = pkg
	names := make([]string, 0, len(files))
	for name := range files {
		names = append(names, name)
	}
	sort.Strings(names)
	l.statements = l.comp.topLevelStatements
	for _, name := range names {
		if info, err := os.Stat(name); err == nil && info.Mode().IsRegular() {
			l.recordFile(name, files[name])
		}
		file, parsed := l.parseFile(name, files[name])
		if !parsed {
			return nil, false
		}
		l.comp.ownSessionValue(name, file.Root)
		pkg.Files = append(pkg.Files, file)
	}
	l.statements = false
	if len(pkg.Files) == 0 {
		l.reportBuild(CodeManifest, "session has no source")
		return nil, false
	}
	if l.finishPackage(pkg, nil, nil) == nil || len(l.diagnostics) != 0 {
		return nil, false
	}
	return l.orderAndElaborate(pkg)
}

// findModuleRoot walks up from dir looking for oak.mod.
func (l *moduleLoader) findModuleRoot(dir string) (*moduleRoot, bool) {
	current := dir
	for {
		candidate := filepath.Join(current, modules.ManifestFile)
		if info, err := os.Stat(candidate); err == nil && !info.IsDir() {
			manifest, ok := l.readManifest(candidate)
			if !ok {
				return nil, false
			}
			if len(l.comp.replaces) != 0 {
				overlaid := map[string]string{}
				for k, v := range manifest.Replaces {
					overlaid[k] = v
				}
				for k, v := range l.comp.replaces {
					overlaid[k] = v
				}
				manifest.Replaces = overlaid
			}
			l.root = &moduleRoot{Dir: current, Manifest: manifest}
			l.located[manifest.Path] = l.root
			return l.root, true
		}
		l.recordAbsentFile(candidate)
		parent := filepath.Dir(current)
		if parent == current {
			return nil, false
		}
		current = parent
	}
}

func (l *moduleLoader) readManifest(path string) (modules.Manifest, bool) {
	info, err := os.Stat(path)
	if err != nil {
		l.reportFile(CodeManifest, path, "%v", err)
		return modules.Manifest{}, false
	}
	if info.Size() > modules.MaxManifestSize {
		l.reportFile(CodeManifest, path, "the manifest exceeds %d bytes", modules.MaxManifestSize)
		return modules.Manifest{}, false
	}
	text, err := os.ReadFile(path)
	if err != nil {
		l.reportFile(CodeManifest, path, "%v", err)
		return modules.Manifest{}, false
	}
	source := string(text)
	l.recordFile(path, source)
	manifest, err := modules.ParseManifest(source)
	if err != nil {
		// The parser names the line of the directive it refused,
		// `oak.mod:3: ...`: the diagnostic is at that line.
		message, at := manifestErrorLine(err.Error(), string(text))
		l.reportFile(CodeManifest, path, "%s", message).Range = at
		return modules.Manifest{}, false
	}
	return manifest, true
}

// locateDependencies performs minimal version selection over every manifest
// reachable from the root and locates each selected module on disk.
func (l *moduleLoader) locateDependencies() bool {
	requirements := append([]modules.Requirement(nil), l.root.Manifest.Requires...)
	versions := map[string]packageapi.Version{}
	digests := map[string]string{}
	for iteration := 0; iteration < 1000; iteration++ {
		selected := modules.Select(requirements)
		stable := true
		for _, path := range modules.SelectedPaths(selected) {
			version := selected[path]
			pinnedDigest := ""
			for _, req := range requirements {
				if req.Path == path && req.Version == version && req.Digest != "" {
					if pinnedDigest != "" && pinnedDigest != req.Digest {
						l.reportDirective(CodeManifest, l.root, []string{"require", path}, "module %s v%s has conflicting pinned digests %s and %s", path, version, pinnedDigest, req.Digest)
						return false
					}
					pinnedDigest = req.Digest
				}
			}
			have, seen := versions[path]
			if seen && have == version && digests[path] == pinnedDigest {
				continue
			}
			stable = false
			versions[path] = version
			digests[path] = pinnedDigest
			root, ok := l.locateModule(path, version, pinnedDigest)
			if !ok {
				return false
			}
			l.located[path] = root
			if !seen || have != version {
				requirements = append(requirements, root.Manifest.Requires...)
			}
		}
		if stable {
			return true
		}
	}
	l.reportDirective(CodeManifest, l.root, nil, "module graph did not stabilize")
	return false
}

func (l *moduleLoader) locateModule(path string, version packageapi.Version, pinnedDigest string) (*moduleRoot, bool) {
	var dir string
	fromCache := false
	if vendored := filepath.Join(l.root.Dir, modules.VendorDir, filepath.FromSlash(path)); directoryHasManifest(vendored) {
		// A vendored copy (oak mod vendor) takes precedence over replace
		// directives and the cache, so a build from a vendored tree needs
		// neither (docs/spec/83-modules.md section 4.3).
		dir = vendored
	} else {
		l.recordAbsentFile(filepath.Join(vendored, modules.ManifestFile))
		if replacement, replaced := l.root.Manifest.Replaces[path]; replaced {
			dir = replacement
			if !filepath.IsAbs(dir) {
				dir = filepath.Join(l.root.Dir, filepath.FromSlash(dir))
			}
		} else {
			if l.cache == "" {
				l.reportDirective(CodeManifest, l.root, l.requirementDirective(path), "module %s v%s is required but no replace directive and no module cache ($OAKMODCACHE) provide it", path, version)
				return nil, false
			}
			dir = filepath.Join(l.cache, filepath.FromSlash(path)+"@v"+version.String())
			fromCache = true
		}
	}
	dir, err := filepath.Abs(dir)
	if err != nil {
		l.reportDirective(CodeManifest, l.root, l.requirementDirective(path), "module %s: %v", path, err)
		return nil, false
	}
	manifestPath := filepath.Join(dir, modules.ManifestFile)
	if _, err := os.Stat(manifestPath); err != nil {
		l.reportDirective(CodeManifest, l.root, l.requirementDirective(path), "module %s v%s: %s has no %s", path, version, dir, modules.ManifestFile)
		return nil, false
	}
	if fromCache {
		_, hasRecord := os.Stat(filepath.Join(dir, modules.RecordFile))
		if pinnedDigest != "" || hasRecord == nil {
			if state, detail := modules.VerifyCachedEntryInCache(l.cache, dir, pinnedDigest); state != "ok" {
				l.reportDirective(CodeManifest, l.root, l.requirementDirective(path), "module %s v%s: cached entry failed verification (%s: %s)", path, version, state, detail)
				return nil, false
			}
		} else if _, err := modules.TreeHash(dir); err != nil {
			l.reportDirective(CodeManifest, l.root, l.requirementDirective(path), "module %s v%s: %v", path, version, err)
			return nil, false
		}
	}
	manifest, ok := l.readManifest(manifestPath)
	if !ok {
		return nil, false
	}
	if manifest.Path != path {
		l.reportDirective(CodeManifest, l.root, l.requirementDirective(path), "module at %s declares path %q but was required as %q", dir, manifest.Path, path)
		return nil, false
	}
	if fromCache {
		l.recordCachedModule(dir, pinnedDigest)
	}
	return &moduleRoot{Dir: dir, Manifest: manifest}, true
}

// resolveImportDir maps an import path to the directory of its package.
// moduleOfPath returns the located module whose path is the longest prefix
// of the import path — the module that contains the package.
func (l *moduleLoader) moduleOfPath(path string) (*moduleRoot, bool) {
	var best *moduleRoot
	bestLen := -1
	for modulePath, root := range l.located {
		if modules.HasPathPrefix(path, modulePath) && len(modulePath) > bestLen {
			best, bestLen = root, len(modulePath)
		}
	}
	return best, best != nil
}

func (l *moduleLoader) resolveImportDir(path string) (string, bool) {
	var candidates []string
	for modulePath := range l.located {
		if modules.HasPathPrefix(path, modulePath) {
			candidates = append(candidates, modulePath)
		}
	}
	if len(candidates) == 0 {
		return "", false
	}
	// The longest module path wins (nested modules are not supported, but
	// the rule is deterministic either way).
	sort.Slice(candidates, func(i, j int) bool { return len(candidates[i]) > len(candidates[j]) })
	root := l.located[candidates[0]]
	rel := strings.TrimPrefix(strings.TrimPrefix(path, candidates[0]), "/")
	dir := root.Dir
	if rel != "" {
		dir = filepath.Join(root.Dir, filepath.FromSlash(rel))
	}
	// Containment: the resolved directory must lie within the module root,
	// through symlinks too.
	rootReal, err := filepath.EvalSymlinks(root.Dir)
	if err != nil {
		return "", false
	}
	dirReal, err := filepath.EvalSymlinks(dir)
	if err != nil {
		return "", false
	}
	relCheck, err := filepath.Rel(rootReal, dirReal)
	if err != nil || relCheck == ".." || strings.HasPrefix(relCheck, ".."+string(filepath.Separator)) {
		return "", false
	}
	return dir, true
}

// parseSource runs the canonical front end on one file with its own source
// id. The loader calls it through parseFile (compiler/phases.go).
func (l *moduleLoader) parseSource(path, text string) (*packageFile, bool) {
	if offset, ok := source.ValidateUTF8(text); !ok {
		// The place is the first byte that is not UTF-8: the line it is
		// on, and the column after the text before it.
		l.reportFile(CodeSourceEncoding, path, "source is not valid UTF-8 at byte offset %d", offset).Range = byteOffsetRange(text, offset)
		return nil, false
	}
	l.nextFileID++
	file := source.NewFile(l.nextFileID, path, text)
	tokens := layout.New(scanner.NewFile(file))
	p := parser.New(tokens)
	root, original := parseWithSourceNameChecks(p, text, path, true)
	if !l.statements {
		p.RejectTopLevelStatements(root)
	}
	if errors := syntaxErrors(p, path); len(errors) != 0 {
		l.diagnostics = append(l.diagnostics, errors...)
		return nil, false
	}
	return &packageFile{Path: path, Text: text, Root: root, File: file, returnSourceDiagnostics: original}, true
}

// readSource reads a source file, preferring an overlay entry for its
// absolute path (WithOverlay).
func (l *moduleLoader) readSource(path string) (string, error) {
	if len(l.comp.overlay) != 0 {
		if abs, err := filepath.Abs(path); err == nil {
			if text, ok := l.comp.overlay[abs]; ok {
				if l.comp.buildSnapshot != nil {
					l.recordFile(path, text)
				}
				return text, nil
			}
		}
	}
	data, err := os.ReadFile(path)
	if err != nil {
		return "", err
	}
	text := string(data)
	l.recordFile(path, text)
	return text, nil
}

// loadPackage reads a package directory, checks its clause and imports, and
// recursively loads what it imports. It returns nil after reporting.
func (l *moduleLoader) loadPackage(dir, path string, isRoot bool) *loadedPackage {
	return l.loadPackageInstance(dir, path, path, nil, nil, isRoot)
}

// loadPackageInstance loads a package directory as the package `path`; when
// arguments are given, `template` is the generic package's path and the
// files are instantiated by substituting its parameters (section 6.7).
func (l *moduleLoader) loadPackageInstance(dir, path, template string, arguments []ast.Expression, importer *importBinding, isRoot bool) *loadedPackage {
	if existing, loaded := l.packages[path]; loaded {
		return existing
	}
	pkg := &loadedPackage{
		Path:         path,
		Dir:          dir,
		IsRoot:       isRoot,
		TemplatePath: template,
		Imports:      map[string]*importBinding{},
		Selective:    map[string]*importBinding{},
		Exports:      modules.Exports{},
		Renames:      map[string]string{},
		Bootstrap:    map[string]*ast.ImportStatement{},
	}
	// Register before recursing so cycles terminate; Order reports them.
	l.packages[path] = pkg
	entries, err := os.ReadDir(dir)
	if err != nil {
		l.reportPackage(isRoot, CodeImportUnresolvable, "package %s: %v", path, err)
		return nil
	}
	var names []string
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".oak") || strings.HasPrefix(name, ".") {
			continue
		}
		if strings.HasSuffix(name, "_test.oak") && !(isRoot && l.comp.includeTests) {
			continue
		}
		names = append(names, name)
	}
	sort.Strings(names)
	l.recordDir(dir, names, isRoot && l.comp.sessionFiles == nil, isRoot && l.comp.includeTests)
	if len(names) == 0 {
		l.reportPackage(isRoot, CodeImportUnresolvable, "package %s: directory %s contains no .oak files", path, dir)
		return nil
	}
	ok := true
	for _, name := range names {
		filePath := filepath.Join(dir, name)
		text, err := l.readSource(filePath)
		if err != nil {
			l.reportFile(CodeImportUnresolvable, filePath, "%v", err)
			return nil
		}
		file, parsed := l.parseFile(filePath, text)
		if !parsed {
			ok = false
			continue
		}
		pkg.Files = append(pkg.Files, file)
	}
	if !ok {
		return nil
	}
	return l.finishPackage(pkg, arguments, importer)
}

// loadStdlibPackage loads an embedded standard library file as a real
// package (docs/spec/83-modules.md section 9): its declarations are renamed
// like any dependency, its own library imports resolve recursively, and the
// core prelude is spliced into the program for the names it uses unqualified.
// stdlibReplacement resolves a replace directive whose target names a
// standard library package (`replace io => iosim`), from the compilation's
// overlay first and the root manifest second.
func (l *moduleLoader) stdlibReplacement(path string) (string, bool) {
	target, found := l.comp.replaces[path]
	if !found && l.root != nil {
		target, found = l.root.Manifest.Replaces[path]
	}
	if !found {
		return "", false
	}
	if _, isLibrary := stdlib.Packages[target]; !isLibrary {
		return "", false
	}
	return target, true
}

// reachesUtf8Builtin reports whether any loaded file names is_valid_utf8 or
// str_from_utf8, the two spellings that lower to utf8.valid.
func (l *moduleLoader) reachesUtf8Builtin() bool {
	found := false
	for _, pkg := range l.packages {
		for _, file := range pkg.Files {
			(&syntaxVisitor{ident: func(id *ast.Identifier, label bool) {
				if !label && (id.Value == "is_valid_utf8" || id.Value == "str_from_utf8") {
					found = true
				}
			}}).walk(reflect.ValueOf(file.Root), false)
		}
	}
	return found
}

// aliasStdlibSource rewrites a library file's package clause from its own
// name to the path it is loaded under, so the clause check passes and the
// importer's qualified names read as the port's.
func aliasStdlibSource(text, from, to string) string {
	return strings.Replace(text, "package "+from, "package "+to, 1)
}

func (l *moduleLoader) loadStdlibPackage(path, text string) *loadedPackage {
	if existing, loaded := l.packages[path]; loaded {
		return existing
	}
	pkg := &loadedPackage{
		Path:         path,
		Dir:          "<stdlib>",
		TemplatePath: path,
		Imports:      map[string]*importBinding{},
		Selective:    map[string]*importBinding{},
		Exports:      modules.Exports{},
		Renames:      map[string]string{},
		Bootstrap:    map[string]*ast.ImportStatement{},
	}
	l.packages[path] = pkg
	l.preludeCore = true
	stats.LibraryPackages.Add(1)
	file, parsed := l.parseFile("<stdlib>/"+path+".oak", text)
	if !parsed {
		return nil
	}
	pkg.Files = []*packageFile{file}
	finished := l.finishPackage(pkg, nil, nil)
	if finished != nil {
		l.attachStdlibAsmUnits(finished, path)
	}
	return finished
}

// attachStdlibAsmUnits queues a library package's embedded asm units for
// the stitching pass, with every unit function header renamed to the
// package's internal name for that declaration (docs/spec/83-modules.md
// section 7 naming), so the pairing rule is the same as for a root
// package's units beside its sources.
func (l *moduleLoader) attachStdlibAsmUnits(pkg *loadedPackage, path string) {
	for _, unit := range stdlib.AsmUnits[path] {
		text := asmUnitHeader.ReplaceAllStringFunc(unit.Text, func(header string) string {
			name := strings.TrimRight(header, ":")
			if internal, renamed := pkg.Renames[name]; renamed {
				return internal + ":"
			}
			return header
		})
		l.asmUnits = append(l.asmUnits, SourceText{Path: unit.Path, Text: text})
	}
}

// asmUnitHeader matches a unit function's name at the start of a line
// (`name: (params) -> ret = {`); directives and instructions are indented.
var asmUnitHeader = regexp.MustCompile(`(?m)^[A-Za-z_][A-Za-z0-9_]*:`)

// finishPackage runs the per-package steps after its files are parsed:
// instantiation, clause check, declaration and import tables, and the
// recursive load of what it imports.
func (l *moduleLoader) finishPackage(pkg *loadedPackage, arguments []ast.Expression, importer *importBinding) *loadedPackage {
	if !l.instantiate(pkg, arguments, importer) {
		return nil
	}
	if !l.extractNestedModules(pkg) {
		return nil
	}
	if !l.checkPackageClause(pkg) {
		return nil
	}
	l.collectDeclarations(pkg)
	// Parameter constraints name the template's own declarations; resolve
	// them to the instance's internal names now that the rename table exists.
	for _, obligation := range pkg.pendingParams {
		(&syntaxVisitor{ident: func(id *ast.Identifier, label bool) {
			if label {
				return
			}
			if internal, renamed := pkg.Renames[id.Value]; renamed {
				id.Value = internal
			}
		}}).walk(reflect.ValueOf(&obligation.Constraint).Elem(), false)
		l.parameters = append(l.parameters, obligation)
	}
	pkg.pendingParams = nil
	if !l.collectImports(pkg) {
		return nil
	}
	for _, alias := range sortedAliases(pkg.Imports) {
		binding := pkg.Imports[alias]
		if bootstrapImports[binding.Path] {
			continue
		}
		if _, loaded := l.packages[binding.Path]; loaded {
			continue
		}
		if len(binding.Arguments) != 0 {
			depDir, found := l.resolveImportDir(binding.Template)
			if !found {
				l.reportAt(CodeImportUnresolvable, binding.File, binding.Statement, "cannot resolve import %q", binding.Template)
				continue
			}
			l.loadPackageInstance(depDir, binding.Path, binding.Template, binding.Arguments, binding, false)
			continue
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
			continue
		}
		if librarySource, isLibrary := stdlib.Packages[binding.Path]; isLibrary {
			l.loadStdlibPackage(binding.Path, librarySource)
			continue
		}
		depDir, found := l.resolveImportDir(binding.Path)
		if !found && l.loadEnclosingPackage(binding.Path) {
			continue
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
			continue
		}
		// A package that cannot be read is reported at the import that
		// asks for it (reportPackage).
		asked := l.importing
		l.importing = binding
		loaded := l.loadPackage(depDir, binding.Path, false)
		l.importing = asked
		if loaded == nil {
			continue
		}
	}
	return pkg
}

// loadEnclosingPackage resolves an import of a nested module from outside
// its file: the path's parent is a directory package whose loading declares
// the nested module. It reports whether the path is now loaded.
func (l *moduleLoader) loadEnclosingPackage(path string) bool {
	slash := strings.LastIndexByte(path, '/')
	if slash <= 0 {
		return false
	}
	parent := path[:slash]
	if _, loaded := l.packages[parent]; !loaded {
		parentDir, found := l.resolveImportDir(parent)
		if !found {
			if _, nested := l.packages[path]; nested {
				return true
			}
			return l.loadEnclosingPackage(parent) && l.packages[path] != nil
		}
		if l.loadPackage(parentDir, parent, false) == nil {
			return false
		}
	}
	_, loaded := l.packages[path]
	return loaded
}

// extractNestedModules turns every `module name { ... }` block of the
// package into the package `<path>/name` (section 3.5): the block's
// statements become that package's single file under a synthesized package
// clause, it is loaded like any other package (its own nested modules
// included), and the enclosing package binds `name` through an implicit
// import placed with the file's imports. A nested module is a package in
// every respect — its own `pub` boundary, its own internal names, an
// ordinary node of the import graph — so nothing downstream distinguishes
// it from a directory.
func (l *moduleLoader) extractNestedModules(pkg *loadedPackage) bool {
	ok := true
	seen := map[string]string{}
	for _, file := range pkg.Files {
		var kept []ast.Statement
		var implicit []ast.Statement
		for _, stmt := range file.Root.Statements {
			decl, isModule := stmt.(*ast.ModuleDeclaration)
			if !isModule {
				kept = append(kept, stmt)
				continue
			}
			if decl.Name == nil || decl.Body == nil {
				l.reportAt(CodeNestedModule, file.Path, decl, "nested module without a name or body")
				ok = false
				continue
			}
			name := decl.Name.Value
			switch {
			case !modules.ValidPackageName(name):
				// The name is the program's, as it wrote it.
				l.reportAt(CodeNestedModule, file.Path, decl.Name, "%q is not a valid package name", name).AsWritten = true
				ok = false
				continue
			case modules.Reserved(name):
				l.reportAt(CodeReservedIdentifier, file.Path, decl.Name, "identifier %q contains the reserved sequence __", name)
				ok = false
				continue
			case reservedNativeABISuffix(name) != "":
				l.reportAt(CodeReservedIdentifier, file.Path, decl.Name, "identifier %q ends in reserved native ABI suffix %q", name, reservedNativeABISuffix(name))
				ok = false
				continue
			case typechecker.CompilerKnownLibrary(name) || name == "derive":
				// A nested module binds its name in the enclosing package
				// as an import does, and a compiler-known library's name is
				// not one a package may bind (docs/spec/83-modules.md
				// sections 3.3 and 3.5). The module is what the program
				// wrote, so the refusal is the module's, not that of the
				// import the loader writes for it.
				d := l.reportAt(CodeNestedModule, file.Path, decl.Name, "nested module %s takes the name of a compiler-known library; the name is reserved", name)
				d.AddHelp("give the module another name: `" + name + ".member` names a member of the library in every package")
				ok = false
				continue
			}
			if prior, dup := seen[name]; dup {
				l.reportAt(CodeNestedModule, file.Path, decl.Name, "nested module %s declared twice (first in %s)", name, prior)
				ok = false
				continue
			}
			seen[name] = file.Path
			childDir := filepath.Join(pkg.Dir, name)
			if pkg.Dir != "<stdlib>" && directoryHasSources(childDir) {
				d := l.reportAt(CodeNestedModule, file.Path, decl.Name, "nested module %s and directory %s both claim the package %s/%s", name, childDir, pkg.Path, name)
				d.AddHelp("keep one of them")
				ok = false
				continue
			}
			if pkg.Dir != "<stdlib>" {
				l.recordNoSourceDir(childDir)
			}
			childPath := pkg.Path + "/" + name
			if _, loaded := l.packages[childPath]; loaded {
				l.reportAt(CodeNestedModule, file.Path, decl.Name, "package %s is already loaded", childPath)
				ok = false
				continue
			}
			clause := &ast.PackageStatement{Token: decl.Token, Name: decl.Name}
			child := &loadedPackage{
				Path:         childPath,
				Dir:          childDir,
				TemplatePath: childPath,
				Imports:      map[string]*importBinding{},
				Selective:    map[string]*importBinding{},
				Exports:      modules.Exports{},
				Renames:      map[string]string{},
				Bootstrap:    map[string]*ast.ImportStatement{},
				Files: []*packageFile{{
					Path: file.Path,
					Text: file.Text,
					Root: &ast.Program{Statements: append([]ast.Statement{clause}, decl.Body.Statements...)},
					File: file.File,
				}},
			}
			l.packages[childPath] = child
			l.nested = append(l.nested, childPath)
			if l.finishPackage(child, nil, nil) == nil {
				ok = false
				continue
			}
			// The enclosing package sees the module as `name.member`.
			imp := &ast.ImportStatement{Token: decl.Token, Path: &ast.Identifier{Token: decl.Name.Token, Value: childPath}, Alias: decl.Name, Implicit: true}
			implicit = append(implicit, imp)
		}
		if len(implicit) == 0 {
			continue
		}
		// Implicit imports join the file's imports, after the clause.
		var rebuilt []ast.Statement
		if len(kept) != 0 {
			if _, isClause := kept[0].(*ast.PackageStatement); isClause {
				rebuilt = append(rebuilt, kept[0])
				kept = kept[1:]
			}
		}
		rebuilt = append(rebuilt, implicit...)
		file.Root.Statements = append(rebuilt, kept...)
	}
	return ok
}

// directoryHasManifest reports whether dir holds an oak.mod.
func directoryHasManifest(dir string) bool {
	info, err := os.Stat(filepath.Join(dir, modules.ManifestFile))
	return err == nil && !info.IsDir()
}

// directoryHasSources reports whether dir holds any .oak file.
func directoryHasSources(dir string) bool {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return false
	}
	for _, entry := range entries {
		if !entry.IsDir() && strings.HasSuffix(entry.Name(), ".oak") {
			return true
		}
	}
	return false
}

func sortedAliases(imports map[string]*importBinding) []string {
	aliases := make([]string, 0, len(imports))
	for alias := range imports {
		aliases = append(aliases, alias)
	}
	sort.Strings(aliases)
	return aliases
}

// checkPackageClause enforces section 2: every file opens with the same
// package clause, the name is valid, and an importable package is named
// after its directory segment.
func (l *moduleLoader) checkPackageClause(pkg *loadedPackage) bool {
	ok := true
	for _, file := range pkg.Files {
		var clause *ast.PackageStatement
		if len(file.Root.Statements) != 0 {
			clause, _ = file.Root.Statements[0].(*ast.PackageStatement)
		}
		if clause == nil {
			// The root package may omit the clause: a clause-less file is
			// `package main`, the single-file rule (section 2). Imported
			// packages must declare theirs.
			if !pkg.IsRoot {
				var node ast.Node
				if len(file.Root.Statements) != 0 {
					node = file.Root.Statements[0]
				}
				l.reportAt(CodePackageClause, file.Path, node, "an imported package's file must begin with a package clause")
				ok = false
				continue
			}
			if pkg.Name == "" {
				pkg.Name = "main"
			} else if pkg.Name != "main" {
				l.reportFile(CodePackageClause, file.Path, "file without a package clause is package main, but a sibling declares %q", pkg.Name)
				ok = false
			}
			continue
		}
		name := clause.Name.Value
		if !modules.ValidPackageName(name) {
			// The name is the program's, as it wrote it.
			l.reportAt(CodePackageClause, file.Path, clause, "invalid package name %q (lowercase ASCII identifier, no __)", name).AsWritten = true
			ok = false
			continue
		}
		if pkg.Name == "" {
			pkg.Name = name
		} else if pkg.Name != name {
			l.reportAt(CodePackageClause, file.Path, clause, "package clause %q disagrees with %q in a sibling file", name, pkg.Name)
			ok = false
		}
		for _, stmt := range declarationsOf(file) {
			if _, again := stmt.(*ast.PackageStatement); again {
				l.reportAt(CodePackageClause, file.Path, stmt, "duplicate package clause")
				ok = false
			}
		}
	}
	if !ok {
		return false
	}
	if !pkg.IsRoot && pkg.Name != modules.LastSegment(pkg.TemplatePath) {
		l.reportAt(CodePackageClause, pkg.Files[0].Path, pkg.Files[0].Root.Statements[0], "package %q must be named after its import path segment %q (import path %s)", pkg.Name, modules.LastSegment(pkg.TemplatePath), pkg.TemplatePath)
		return false
	}
	if !pkg.IsRoot && pkg.Name == "main" {
		l.reportAt(CodePackageClause, pkg.Files[0].Path, pkg.Files[0].Root.Statements[0], "package main cannot be imported")
		return false
	}
	return true
}

// declarationsOf returns a file's statements after its package clause.
func declarationsOf(file *packageFile) []ast.Statement {
	return afterPackageClause(file.Root.Statements)
}

// collectDeclarations builds the export table and the rename map.
func (l *moduleLoader) collectDeclarations(pkg *loadedPackage) {
	seen := declaredNames{}
	if pkg.IsRoot {
		// A function of the root with a body, spelled like a layout query,
		// takes its internal name in every file of the root, and the
		// queries keep theirs (compiler/builtin_shadow.go).
		roots := make([]*ast.Program, 0, len(pkg.Files))
		for _, file := range pkg.Files {
			roots = append(roots, file.Root)
		}
		pkg.LayoutNamed = shadowLayoutNamedFunctions(roots)
	}
	for _, file := range pkg.Files {
		// A parameter or a local of function type spelled like a builtin is
		// what a call of the name means in its function, in any package
		// (compiler/builtin_shadow.go).
		shadowCallableBinders(file.Root)
		// Nor does a body declare a function under the name of a primitive
		// type. The declaration is read before its tokens are stamped with
		// their file (elaborate), so the diagnostic is given the file here:
		// without it a package of several files did not say which one.
		for _, refused := range constructorNamesInBodies(file.Root) {
			refused.File = file.Path
			l.diagnostics = append(l.diagnostics, refused)
		}
		for _, stmt := range file.Root.Statements {
			name, kind, exported, opaque, renamable := declarationMember(stmt)
			if name == "" {
				continue
			}
			// A name of the package is declared once
			// (compiler/redeclaration.go).
			if prior, redeclared := seen.declare(name, kind, file.Path); redeclared {
				l.diagnostics = append(l.diagnostics, redeclaration(stmt, file.Path, name, prior))
				continue
			}
			pkg.Exports[name] = modules.Member{Name: name, Kind: kind, Exported: exported, Opaque: opaque}
			if renamable && !pkg.IsRoot {
				pkg.Renames[name] = modules.Mangle(pkg.Path, name)
			}
			if pkg.IsRoot {
				// The root's members keep their names, except a function
				// spelled like a builtin (compiler/builtin_shadow.go).
				if internal := builtinShadowRename(stmt); internal != "" {
					pkg.Renames[name] = internal
				}
			}
			// A primitive type is in scope in every package, so no package
			// declares a function of its name.
			if refused := constructorNameDiagnostic(stmt); refused != nil {
				refused.File = file.Path
				l.diagnostics = append(l.diagnostics, refused)
			}
			if opaque {
				internal := name
				if !pkg.IsRoot {
					internal = modules.Mangle(pkg.Path, name)
				}
				l.opaque[internal] = pkg.Path
			}
		}
	}
	// What a protocol and a `literals` declaration project are members of
	// the package too, exported as the declaration is (docs/spec/
	// 112-protocols.md section 2, docs/spec/113-literals.md section 2;
	// compiler/projections.go). A name the package declares itself stays
	// that declaration's: the lowering refuses the projection there. And
	// a concurrent test is declared once in a package, under its own name.
	var statements []ast.Statement
	for _, file := range pkg.Files {
		statements = append(statements, file.Root.Statements...)
	}
	tests := declaredNames{}
	for _, file := range pkg.Files {
		for _, stmt := range file.Root.Statements {
			if test, concurrent := stmt.(*ast.ConcurrentDeclaration); concurrent && test.Name != nil {
				if prior, redeclared := tests.declare(test.Name.Value, modules.KindType, file.Path); redeclared {
					l.diagnostics = append(l.diagnostics, redeclaration(stmt, file.Path, test.Name.Value, prior))
				}
				continue
			}
			for _, member := range projectedMembers(stmt, statements) {
				if _, declared := pkg.Exports[member.Name]; declared {
					continue
				}
				pkg.Exports[member.Name] = member
				if !pkg.IsRoot {
					pkg.Renames[member.Name] = modules.Mangle(pkg.Path, member.Name)
				}
			}
		}
	}
}

// declarationMember classifies a top-level statement. Methods and tag
// schemas are looked up by label, never renamed (section 7).
func declarationMember(stmt ast.Statement) (name string, kind modules.MemberKind, exported, opaque, renamable bool) {
	switch s := stmt.(type) {
	case *ast.FunctionStatement:
		if s.Name == nil {
			return "", 0, false, false, false
		}
		if s.Receiver != nil {
			return "", 0, false, false, false
		}
		return s.Name.Value, modules.KindValue, s.Exported, false, true
	case *ast.VariableDeclaration:
		if s.Name == nil {
			return "", 0, false, false, false
		}
		return s.Name.Value, modules.KindValue, s.Exported, false, true
	case *ast.ADTType:
		if s.Name == nil {
			return "", 0, false, false, false
		}
		return s.Name.Value, modules.KindType, s.Exported, s.Opaque, true
	case *ast.InterfaceType:
		if s.Name == nil {
			return "", 0, false, false, false
		}
		return s.Name.Value, modules.KindInterface, s.Exported, false, true
	case *ast.TagDeclaration:
		if s.Name == nil {
			return "", 0, false, false, false
		}
		return s.Name.Value, modules.KindTag, s.Exported, false, true
	}
	return "", 0, false, false, false
}

// collectImports validates the import statements of every file and merges
// them into the package's alias table (imports are package-scoped, section
// 3.3).
func (l *moduleLoader) collectImports(pkg *loadedPackage) bool {
	ok := true
	for _, file := range pkg.Files {
		// Imports precede declarations in a file (section 3.2), whichever
		// import it is: the bootstrap imports too (import_rules.go).
		var placement importPlacement
		for _, stmt := range declarationsOf(file) {
			imp, late := placement.next(stmt)
			if imp == nil {
				continue
			}
			if late {
				l.diagnostics = append(l.diagnostics, lateImport(imp, file.Path))
				ok = false
			}
			if imp.Path == nil {
				l.reportAt(CodeImportPathInvalid, file.Path, imp, "import without a path")
				ok = false
				continue
			}
			path := imp.Path.Value
			if err := modules.ValidateImportPath(path); err != nil {
				l.reportAt(CodeImportPathInvalid, file.Path, imp, "%v", err)
				ok = false
				continue
			}
			if bootstrapImports[path] {
				if imp.Alias != nil || imp.Signature != nil {
					l.reportIn(CodeImportPlacement, file.Path, imp, "the bootstrap import %s is unqualified and cannot be bound or sealed", path)
					ok = false
					continue
				}
				pkg.Bootstrap[path] = imp
				continue
			}
			if imp.Open {
				if imp.Signature != nil || imp.Alias != nil {
					l.reportIn(CodeImportPlacement, file.Path, imp, "an open import cannot be bound or sealed")
					ok = false
					continue
				}
				binding := &importBinding{Path: path, Template: path, Statement: imp, File: file.Path, Open: true, Arguments: imp.Arguments}
				if len(imp.Arguments) != 0 {
					binding.Path = l.instancePath(pkg, imp.Path.Value, imp.Arguments, file, imp)
				}
				if existing, dup := pkg.Imports["*"+binding.Path]; dup {
					l.reportIn(CodeImportAlias, file.Path, imp, "package %q is already opened (in %s)", path, existing.File)
					ok = false
					continue
				}
				pkg.Imports["*"+binding.Path] = binding
				pkg.Edges = append(pkg.Edges, binding.Path)
				continue
			}
			if len(imp.Names) != 0 {
				if imp.Signature != nil {
					l.reportIn(CodeImportPlacement, file.Path, imp, "a selective import cannot be sealed")
					ok = false
					continue
				}
				binding := &importBinding{Path: path, Template: path, Statement: imp, File: file.Path, Selective: imp.Names, Arguments: imp.Arguments}
				if len(imp.Arguments) != 0 {
					binding.Path = l.instancePath(pkg, imp.Path.Value, imp.Arguments, file, imp)
				}
				for _, name := range imp.Names {
					if modules.Reserved(name.Value) {
						l.reportAt(CodeReservedIdentifier, file.Path, name, "identifier %q contains the reserved sequence __", name.Value)
						ok = false
						continue
					}
					if suffix := reservedNativeABISuffix(name.Value); suffix != "" {
						l.reportAt(CodeReservedIdentifier, file.Path, name, "identifier %q ends in reserved native ABI suffix %q", name.Value, suffix)
						ok = false
						continue
					}
					if _, declared := pkg.Exports[name.Value]; declared {
						l.reportIn(CodeImportAlias, file.Path, name, "selective import %q collides with a package-level declaration", name.Value)
						ok = false
						continue
					}
					if _, dup := pkg.Selective[name.Value]; dup {
						l.reportIn(CodeImportAlias, file.Path, name, "selective import %q is bound twice", name.Value)
						ok = false
						continue
					}
					if _, isAlias := pkg.Imports[name.Value]; isAlias {
						l.reportIn(CodeImportAlias, file.Path, name, "selective import %q collides with an import alias", name.Value)
						ok = false
						continue
					}
					pkg.Selective[name.Value] = binding
				}
				pkg.Imports["{"+binding.Path] = binding
				pkg.Edges = append(pkg.Edges, binding.Path)
				continue
			}
			alias := modules.LastSegment(path)
			if imp.Alias != nil {
				alias = imp.Alias.Value
			}
			if !modules.ValidPackageName(alias) && imp.Alias == nil {
				l.reportAt(CodeImportPathInvalid, file.Path, imp, "import path %q does not end in a package name; bind it explicitly (name := import(...))", path)
				ok = false
				continue
			}
			if modules.Reserved(alias) {
				l.reportAt(CodeReservedIdentifier, file.Path, imp, "import alias %q contains the reserved sequence __", alias)
				ok = false
				continue
			}
			if suffix := reservedNativeABISuffix(alias); suffix != "" {
				l.reportAt(CodeReservedIdentifier, file.Path, imp, "import alias %q ends in reserved native ABI suffix %q", alias, suffix)
				ok = false
				continue
			}
			if typechecker.CompilerKnownLibrary(alias) || alias == "derive" {
				l.reportIn(CodeImportAlias, file.Path, imp, "import alias %q is a compiler-known library name", alias)
				ok = false
				continue
			}
			if _, declared := pkg.Exports[alias]; declared {
				l.reportIn(CodeImportAlias, file.Path, imp, "import alias %q collides with a package-level declaration", alias)
				ok = false
				continue
			}
			if existing, dup := pkg.Imports[alias]; dup {
				if existing.Path != path {
					l.reportIn(CodeImportAlias, file.Path, imp, "import alias %q already binds %q (in %s)", alias, existing.Path, existing.File)
					ok = false
				} else if imp.Signature != nil || existing.Signature != nil {
					l.reportIn(CodeImportAlias, file.Path, imp, "import %q is bound in more than one file with a signature; seal it once", path)
					ok = false
				}
				continue
			}
			binding := &importBinding{Alias: alias, Path: path, Template: path, Signature: imp.Signature, Statement: imp, File: file.Path, Arguments: imp.Arguments, Used: imp.Implicit}
			if len(imp.Arguments) != 0 {
				binding.Path = l.instancePath(pkg, imp.Path.Value, imp.Arguments, file, imp)
			}
			if _, selective := pkg.Selective[alias]; selective {
				l.reportIn(CodeImportAlias, file.Path, imp, "import alias %q collides with a selective import", alias)
				ok = false
				continue
			}
			pkg.Imports[alias] = binding
			pkg.Edges = append(pkg.Edges, binding.Path)
		}
	}
	sort.Strings(pkg.Edges)
	return ok
}

// elaborate renames a dependency's declarations and resolves the package's
// qualified references. Dependencies are elaborated before importers.
func (l *moduleLoader) elaborate(pkg *loadedPackage) {
	// Check source spellings before package elaboration mangles exported names.
	for _, file := range pkg.Files {
		issues := file.returnSourceDiagnostics
		if len(issues) == 0 {
			issues = reservedIdentifierDiagnostics(file.Root, file.Path, true)
		}
		l.diagnostics = append(l.diagnostics, issues...)
	}
	// Methods live with their receiver type (section 6.5).
	for _, file := range pkg.Files {
		for _, stmt := range declarationsOf(file) {
			fn, isFn := stmt.(*ast.FunctionStatement)
			if !isFn || fn.Receiver == nil || fn.Receiver.Type == nil {
				continue
			}
			base := firstIdentifier(fn.Receiver.Type)
			if base == nil {
				continue
			}
			if library, _, qualified := splitDotted(base.Value); qualified {
				if binding := pkg.Imports[library]; binding != nil {
					d := l.reportAt(CodeMethodOrphan, file.Path, fn.Receiver.Type, "method %s declared on %s, a type of package %s", fn.Name.Value, base.Value, binding.Path)
					d.AddNote("methods are declared in the package that declares their receiver type; write a function taking the value instead")
				}
			}
		}
	}
	// Sealed imports: resolve the signature shape, check membership and
	// kind, and substitute type members before names are rewritten.
	for _, alias := range sortedAliases(pkg.Imports) {
		l.prepareSignature(pkg, pkg.Imports[alias])
	}
	// Open imports bind every exported member of the package unqualified,
	// exactly as a selective import naming them all would; the names are
	// known now that the dependency is loaded. A name bound twice — by a
	// declaration, an alias, a selective import, or another open — is
	// rejected rather than resolved by precedence, so what an identifier
	// means never depends on what a dependency adds later.
	for _, alias := range sortedAliases(pkg.Imports) {
		binding := pkg.Imports[alias]
		if !binding.Open {
			continue
		}
		target := l.packages[binding.Path]
		if target == nil {
			continue
		}
		exports := make([]string, 0, len(target.Exports))
		for name, member := range target.Exports {
			if member.Exported {
				exports = append(exports, name)
			}
		}
		sort.Strings(exports)
		// What the name would collide with, or "" when it is free.
		boundBy := func(name string) string {
			switch {
			case pkg.Exports[name].Name != "":
				return "a package-level declaration"
			case pkg.Imports[name] != nil:
				return "an import alias"
			case pkg.Selective[name] != nil && pkg.Selective[name] != binding:
				if other := pkg.Selective[name]; other.Open {
					return fmt.Sprintf("the open import of %q", other.Template)
				}
				return fmt.Sprintf("the selective import from %q", pkg.Selective[name].Template)
			}
			return ""
		}
		names, collisions := modules.OpenBind(func(name string) bool { return boundBy(name) != "" }, exports)
		for _, name := range collisions {
			d := l.reportAt(CodeOpenCollision, binding.File, binding.Statement, "open import of %q binds %q, which collides with %s", binding.Template, name, boundBy(name))
			d.AddHelp("import the package under an alias, or select the members you need: { f, g } := import(...)")
		}
		for _, name := range names {
			pkg.Selective[name] = binding
		}
	}
	// Selective imports bind unqualified names through the same lookup.
	for name, binding := range pkg.Selective {
		target := l.packages[binding.Path]
		if target == nil {
			continue
		}
		internal := l.resolveMember(pkg, nil, binding, name, binding.Statement)
		pkg.Renames[name] = internal
	}
	// What the root declares and this package binds no meaning for: no
	// identifier of the package names it (section 3.4).
	var outside *outOfPackage
	if !pkg.IsRoot {
		outside = &outOfPackage{names: map[string]bool{}, kept: map[*ast.Identifier]bool{}}
		for name := range l.rootNames {
			if _, bound := pkg.Renames[name]; !bound && !pkg.arguments[name] {
				outside.names[name] = true
			}
		}
	}
	for _, file := range pkg.Files {
		// A builtin type's name written alone where a type stands is the
		// builtin in every package, as it is in one file: no declaration
		// of the package, no name it imports and no member of the root
		// takes it (builtinTypesWrittenAlone).
		builtinAlone, builtinBracketed, builtinCalled := builtinTypesWrittenAlone(file.Root)
		// meansTheBuiltin decides, for an identifier that spells a builtin
		// type, whether the builtin is meant where it stands, as one file
		// would read it: always where a type stands; in a bracket where
		// the name in scope is a type; and where it is called, where the
		// name in scope is a type that is no refinement. The name in
		// scope is the package's own declaration or the one it imports.
		meansTheBuiltin := func(id *ast.Identifier) bool {
			if builtinAlone[id] {
				return true
			}
			if !builtinBracketed[id] && !builtinCalled[id] {
				return false
			}
			owner := pkg
			if binding := pkg.Selective[id.Value]; binding != nil {
				owner = l.packages[binding.Path]
			}
			if owner == nil || owner.Exports[id.Value].Kind != modules.KindType {
				return false
			}
			return builtinBracketed[id] || !l.refinements[owner.Path][id.Value]
		}
		visitor := &syntaxVisitor{
			expr: func(slot reflect.Value) {
				if expr, isExpression := slot.Interface().(ast.Expression); isExpression {
					outside.note(expr)
				}
				switch node := slot.Interface().(type) {
				case *ast.InvocationExpression:
					if replacement := l.rewriteSealedCall(pkg, file, node); replacement != nil {
						slot.Set(reflect.ValueOf(ast.Expression(replacement)))
						return
					}
					// A fluent builder call (.append_text, .finish_text,
					// .append_bytes, .append_byte, .append_json_string,
					// .finish_json) resolves to the owning stdlib package in
					// lowerLibrarySugar; record the import as used so
					// OAK-M0107 does not falsely reject it. A package that
					// binds no import has none to record, and does not ask
					// which package owns the name: the answer costs a parse
					// of the sugar packages (stdlibExportTable), which a
					// program whose only import is import(std) paid for each
					// build that took this way and not when it compiled as a
					// bare source.
					if member, isMember := node.Function.(*ast.IndexExpression); isMember && member.Dot && len(pkg.Imports) != 0 {
						if base, isAlias := member.Left.(*ast.Identifier); !isAlias || pkg.Imports[base.Value] == nil {
							if name, isIdent := member.Index.(*ast.Identifier); isIdent && stdlibFluentMethods[name.Value] {
								if owner, isLibrary := sugarOwner(name.Value); isLibrary {
									for _, binding := range pkg.Imports {
										if binding.Path == owner {
											binding.Used = true
										}
									}
								}
							}
						}
					}
				case *ast.IndexExpression:
					if !node.Dot {
						return
					}
					base, isIdent := node.Left.(*ast.Identifier)
					if !isIdent {
						return
					}
					binding := pkg.Imports[base.Value]
					if binding == nil {
						return
					}
					member, isMember := node.Index.(*ast.Identifier)
					if !isMember {
						return
					}
					binding.Used = true
					internal := l.resolveMember(pkg, file, binding, member.Value, node)
					replacement := &ast.Identifier{Token: base.Token, Value: internal}
					replacement.Token.Literal = internal
					if coercion := binding.coerce[member.Value]; coercion != nil {
						if coercion.value != "" {
							slot.Set(reflect.ValueOf(ast.Expression(coerceCall("__abstract_"+coercion.value, base.Token, replacement))))
							return
						}
						l.reportAt(CodeSignatureMismatch, file.Path, node, "%s.%s uses abstract types in its signature and must be called directly", binding.Alias, member.Value)
					}
					slot.Set(reflect.ValueOf(ast.Expression(replacement)))
				}
			},
			ident: func(id *ast.Identifier, label bool) {
				if label || meansTheBuiltin(id) {
					return
				}
				if library, member, qualified := splitDotted(id.Value); qualified {
					if binding := pkg.Imports[library]; binding != nil {
						binding.Used = true
						id.Value = l.resolveMember(pkg, file, binding, member, id)
					}
					return
				}
				if _, isAlias := pkg.Imports[id.Value]; isAlias {
					d := l.reportIn(CodeImportAlias, file.Path, id, "%s is an imported package, not a value; use %s.member", id.Value, id.Value)
					d.AddNote("import aliases are package-scoped names and cannot be redeclared or passed around")
					return
				}
				if binding := pkg.Selective[id.Value]; binding != nil {
					binding.Used = true
				}
				if internal, renamed := pkg.Renames[id.Value]; renamed {
					id.Value = internal
				} else {
					outside.rename(id)
				}
			},
			tag: func(name *string, at *token.Token) {
				if library, member, qualified := splitDotted(*name); qualified {
					if binding := pkg.Imports[library]; binding != nil {
						binding.Used = true
						// A tag's namespace is a string of its field, not a
						// node: a member the package lacks is reported at
						// the tag, and where the node has no token at the
						// import that the name goes through.
						var node ast.Node = binding.Statement
						if at != nil && at.Line > 0 {
							node = &ast.Identifier{Token: *at, Value: *name}
						}
						*name = l.resolveMember(pkg, file, binding, member, node)
					}
					return
				}
				if binding := pkg.Selective[*name]; binding != nil {
					binding.Used = true
				}
				if internal, renamed := pkg.Renames[*name]; renamed {
					*name = internal
				} else if outside != nil && outside.names[*name] {
					// A tag schema, or the realization of a dispatch
					// slot, that only the root declares.
					*name = outOfPackageName(*name)
				}
			},
		}
		visitor.walk(reflect.ValueOf(file.Root), false)
	}
	for _, alias := range sortedAliases(pkg.Imports) {
		binding := pkg.Imports[alias]
		// An import nothing uses is an error (section 3.3) in every package
		// but the root of a session that asked to import before it uses
		// (WithImportsBeforeUse): a REPL's, and no single file's.
		if !binding.Used && !(l.comp.importsBeforeUse && l.comp.sessionFiles != nil && pkg.IsRoot) {
			d := l.reportIn(CodeImportAlias, binding.File, binding.Statement, "import %q is unused", binding.Path)
			d.AddHelp("remove the import or use one of its members")
		}
		l.collectObligations(pkg, binding)
	}
	// Every token records its package and file: position-keyed resolution
	// records stay distinct across packages, the checker reads the owning
	// package back for opacity, and diagnostics name the file (section 7).
	for _, file := range pkg.Files {
		stampSemanticContext(reflect.ValueOf(file.Root), pkg.Path+"#"+file.Path)
	}
	for _, file := range pkg.Files {
		for _, stmt := range file.Root.Statements {
			switch stmt.(type) {
			case *ast.PackageStatement, *ast.ImportStatement:
				continue
			}
			// Signature shapes (`Name: type = { Key: type, ... }`) are
			// compile-time interfaces, never runtime records.
			if isSignatureShape(stmt) {
				continue
			}
			pkg.Statements = append(pkg.Statements, stmt)
		}
	}
}

// A package never names a declaration of the package that imports it
// (docs/spec/83-modules.md section 3.4).
//
// The program the checker reads is one flat tree with one scope (section
// 7). The members of every package but the root stand in it under internal
// names, which no source spells; the members of the root keep the names
// the program gave them, because every stage after this one, and every
// tool, knows the root's declarations by those names. An identifier of
// another package that its own package did not bind was therefore left as
// it was written, and met the root's declaration of that spelling: a
// dependency called the function, read and wrote the binding, and named
// the type, the interface and the tag schema of the program that imported
// it, and what it meant depended on which program that was.
//
// So where a package that is not the root writes the spelling of one of
// the root's members, the identifier takes outOfPackageName, binders and
// uses alike, exactly as the elaborator renames a package's own members:
// what the package binds under the spelling (a parameter, a local, a type
// parameter) is what its uses name, and where it binds nothing they name
// nothing, which the checker reports as it reports any unbound name, at
// the identifier and under the spelling the source has. It is the rename
// the root's functions spelled like a builtin take, for the same reason:
// the name means what its own scope declares and not what the flat
// program holds under that spelling. This changes nothing of the root, nor
// of a package that writes no such spelling.
//
// A nested module of the root is a package like any other (section 3.5),
// and so is a standard library package and an instance of a generic
// package. An instance holds the arguments of its import where its
// parameters stood, spelled as the importer resolved them: those name the
// importer's declarations, the root's when the root imports it.

// outOfPackageName is the spelling an identifier of a package other than
// the root takes where it is spelled like a member of the root: the
// internal spelling of a root function declared under a builtin's name
// (ast.BuiltinShadowName). No source can write it, a function of the root
// that carries it is never among the names so given, and every stage
// after this one spells it back as the program does: a diagnostic, the
// emitted C, an API snapshot, the Lean extraction.
func outOfPackageName(name string) string { return ast.BuiltinShadowName(name) }

// unqualifiedNamesOf lists the spellings the members of the root stand
// under in the flat program: every member the root does not rename itself
// (a function spelled like a builtin, compiler/builtin_shadow.go). A name
// that means something in every package without a declaration is not
// among them: a builtin type, a type constructor, a compiler-known
// library. A package that writes `View` or `c` means the language's, and
// is left to mean it. Nor is the name of a float intrinsic. Where the
// root declares a function or a binding under a name of the last two
// kinds, it is the root that gives the name up (freeLanguageNames).
func unqualifiedNamesOf(root *loadedPackage) map[string]bool {
	names := map[string]bool{}
	if root == nil {
		return names
	}
	for name := range root.Exports {
		if _, renamed := root.Renames[name]; renamed {
			continue
		}
		// A member that stands under the internal spelling already is
		// under no spelling a source writes.
		if _, internal := ast.BuiltinShadowed(name); internal {
			continue
		}
		if builtinTypeName(name) || stepsAside(name) {
			continue
		}
		names[name] = true
	}
	return names
}

// freeLanguageNames gives a function or a binding of the root that is
// spelled like a float intrinsic or like a compiler-known library the
// root's internal spelling (ast.BuiltinShadowName), in its declaration and
// at every use in the root, where another package writes the spelling.
//
// A float intrinsic steps aside for a binding of its name at each stage
// that knows it (docs/spec/20-types.md section 11.3.5), and so does a
// library's name in an expression (docs/spec/92-ffi.md section 2); each
// stage asks by the spelling, in the one scope the flat program has. So a
// root that declared `abs` took `abs(x)` in every package it imported:
// the standard library's `math` computed with the program's function, and
// `math.exp(0.5)` was 1.5 under `abs: (x: f64): f64 = 0.0`. A root that
// declared `c` took `c.Int(x)` from every package the same way. A
// package's identifier of the spelling cannot be renamed instead, as a
// root member's other spellings are (elaborate): whether it is the
// language's or a binding the function holds is the function's scope to
// say, and a call left as written beside a binder renamed would lose the
// binder. Under the internal spelling the root's declaration is still
// what the name means everywhere in the root, as for any function spelled
// like a builtin (docs/spec/83-modules.md section 3.4), and it is in
// nobody else's way. A root whose name no other package writes keeps it.
// The spliced bootstrap library is the other text beside the root in the
// flat program, and the root gives the name up to it as well, where the
// library calls the intrinsic or names a member of the library
// (languageNamesUsed). A bare source has no loader:
// yieldLanguageNames does the same for it where the library is spliced
// (compiler/stdlib.go).
func (l *moduleLoader) freeLanguageNames(root *loadedPackage) {
	if root == nil {
		return
	}
	held := map[string]bool{}
	for name, member := range root.Exports {
		if _, renamed := root.Renames[name]; !renamed && member.Kind == modules.KindValue && stepsAside(name) {
			held[name] = true
		}
	}
	if len(held) == 0 {
		return
	}
	for _, pkg := range l.packages {
		if pkg == root || pkg.IsRoot {
			continue
		}
		for _, file := range pkg.Files {
			// Every identifier of the spelling counts, a binder of the
			// package's own too: a package may read the name as a value,
			// and which it is takes a scope to tell. So does the name
			// before a dot (`c.Fn[...]` in a type).
			(&syntaxVisitor{ident: func(id *ast.Identifier, label bool) {
				if label {
					return
				}
				name := id.Value
				if library, _, qualified := splitDotted(name); qualified {
					name = library
				}
				if held[name] {
					root.Renames[name] = ast.BuiltinShadowName(name)
				}
			}}).walk(reflect.ValueOf(file.Root), false)
		}
	}
	// The bootstrap library is spliced into the program after elaboration
	// (loadStandardLibrary), and what it takes from the language is read
	// off its text here, so that the root's table of renames holds the
	// name like any other the root gives up.
	if library := l.splicedLibrary(); library != nil {
		for name := range languageNamesUsed(library, func(name string) bool { return held[name] }) {
			root.Renames[name] = ast.BuiltinShadowName(name)
		}
	}
}

// splicedLibrary parses the bootstrap text the program of this build
// splices (loadStandardLibrary), or returns nil where it splices none. A
// text that does not parse is the splice's to report.
func (l *moduleLoader) splicedLibrary() *ast.Program {
	imported, testing := false, false
	for _, pkg := range l.packages {
		imported = imported || pkg.Bootstrap["std"] != nil
		testing = testing || pkg.Bootstrap["testing"] != nil
	}
	prelude, spliced := splicedPrelude(imported, testing, l.preludeCore)
	if !spliced {
		return nil
	}
	library, err := New().WithSource(splicedLibraryFile, stdlib.Spliced(prelude, testing).Text()).Parse().Get()
	if err != nil {
		return nil
	}
	return library.Root
}

// stepsAside reports a name of the language that steps aside for a
// binding of its spelling wherever a stage finds one: a float intrinsic
// (docs/spec/20-types.md section 11.3.5), and a compiler-known library in
// an expression (docs/spec/92-ffi.md section 2).
func stepsAside(name string) bool {
	return typechecker.FloatIntrinsicName(name) || typechecker.CompilerKnownLibrary(name)
}

// calleeHead is the name a call is made by, and whether type arguments
// stand between the name and the call: `len` in len(v), `size_of` in
// size_of[T]().
func calleeHead(call *ast.InvocationExpression) (callee *ast.Identifier, applied bool) {
	if call == nil {
		return nil, false
	}
	head := call.Function
	for {
		application, isApplication := head.(*ast.IndexExpression)
		if !isApplication || application == nil || application.Dot {
			break
		}
		head, applied = application.Left, true
	}
	callee, _ = head.(*ast.Identifier)
	return callee, applied
}

// calledWithoutDeclaration reports a call that is the language's in every
// package, whatever the root declares under the callee's name: a builtin
// called by its name, and a layout query, which is written with a type
// argument (applied: `size_of[T]()`). A binding of the root that holds no
// function keeps such a name (compiler/builtin_shadow.go), and so does a
// function with a body that is spelled like a layout query.
func calledWithoutDeclaration(name string, applied bool) bool {
	return typechecker.CallBuiltinName(name) || (applied && typechecker.LayoutQueryName(name))
}

// outOfPackage collects, for a package that is not the root, the
// identifiers that are spelled like a member of the root and are no
// reference to anything in scope, so that elaborate leaves them as they
// are written: the callee of a call the language defines, the field an
// offset_of query names, and the custody state of an owned buffer, which
// is a marker and never a declaration (typechecker.BufferCustodyState).
type outOfPackage struct {
	// names are the root's spellings this package does not bind itself.
	names map[string]bool
	// kept are the identifiers that keep their spelling.
	kept map[*ast.Identifier]bool
}

// note reads one expression before the walk reaches the identifiers
// inside it.
func (o *outOfPackage) note(expr ast.Expression) {
	if o == nil || len(o.names) == 0 {
		return
	}
	if state := typechecker.BufferCustodyState(expr); state != nil {
		o.kept[state] = true
	}
	call, isCall := expr.(*ast.InvocationExpression)
	if !isCall || call == nil {
		return
	}
	callee, applied := calleeHead(call)
	if callee == nil {
		return
	}
	if calledWithoutDeclaration(callee.Value, applied) {
		o.kept[callee] = true
	}
	// offset_of[T](field): the argument is a field's label.
	if applied && callee.Value == "offset_of" && len(call.Arguments) == 1 {
		if field, isField := call.Arguments[0].(*ast.Identifier); isField && field != nil {
			o.kept[field] = true
		}
	}
}

// rename gives an identifier that names a member of the root its
// spelling out of the root, and reports whether it did.
func (o *outOfPackage) rename(id *ast.Identifier) bool {
	if o == nil || id == nil || !o.names[id.Value] || o.kept[id] {
		return false
	}
	id.Value = outOfPackageName(id.Value)
	return true
}

// isSignatureShape reports whether a declaration is a record shape with an
// abstract type member, i.e. a named import signature (section 6.3).
func isSignatureShape(stmt ast.Statement) bool {
	adt, isADT := stmt.(*ast.ADTType)
	if !isADT || len(adt.Variants) != 1 {
		return false
	}
	shape, isShape := adt.Variants[0].Literal.(*ast.RecordLiteral)
	if !isShape {
		return false
	}
	for _, field := range shape.FieldOrder {
		if ident, isIdent := field.Value.(*ast.Identifier); isIdent && ident.Value == "type" {
			return true
		}
	}
	return false
}

var (
	tokenStructType         = reflect.TypeOf(token.Token{})
	tokenSemanticContextIdx = func() int {
		f, ok := tokenStructType.FieldByName("SemanticContext")
		if !ok || len(f.Index) != 1 {
			panic("token.Token missing SemanticContext field")
		}
		return f.Index[0]
	}()
	tokenFieldCache sync.Map // reflect.Type -> []int (fields that can reach token.Token)
)

func typeCanReachToken(typ reflect.Type, seen map[reflect.Type]bool) bool {
	if typ == tokenStructType {
		return true
	}
	switch typ.Kind() {
	case reflect.Interface:
		return true
	case reflect.Pointer, reflect.Slice, reflect.Map:
		return typeCanReachToken(typ.Elem(), seen)
	case reflect.Struct:
		if seen[typ] {
			return false
		}
		seen[typ] = true
		for i := 0; i < typ.NumField(); i++ {
			if typeCanReachToken(typ.Field(i).Type, seen) {
				return true
			}
		}
	}
	return false
}

func tokenFields(typ reflect.Type) []int {
	if cached, ok := tokenFieldCache.Load(typ); ok {
		return cached.([]int)
	}
	var fields []int
	for i := 0; i < typ.NumField(); i++ {
		if typeCanReachToken(typ.Field(i).Type, map[reflect.Type]bool{}) {
			fields = append(fields, i)
		}
	}
	cached, _ := tokenFieldCache.LoadOrStore(typ, fields)
	return cached.([]int)
}

// stampSemanticContext sets every token's SemanticContext so position-keyed
// resolution records never collide across packages (the stdlib stamps
// "std" the same way).
func stampSemanticContext(value reflect.Value, context string) {
	switch value.Kind() {
	case reflect.Ptr, reflect.Interface:
		if value.IsNil() {
			return
		}
		stampSemanticContext(value.Elem(), context)
	case reflect.Struct:
		if value.Type() == tokenStructType {
			if value.CanSet() {
				value.Field(tokenSemanticContextIdx).SetString(context)
			}
			return
		}
		for _, i := range tokenFields(value.Type()) {
			field := value.Field(i)
			if field.CanSet() || field.Kind() == reflect.Ptr || field.Kind() == reflect.Interface || field.Kind() == reflect.Slice {
				stampSemanticContext(field, context)
			}
		}
	case reflect.Slice:
		for i := 0; i < value.Len(); i++ {
			stampSemanticContext(value.Index(i), context)
		}
	case reflect.Map:
		if value.Len() == 0 {
			return
		}
		iter := value.MapRange()
		for iter.Next() {
			stampSemanticContext(iter.Value(), context)
		}
	}
}

func splitDotted(name string) (library, member string, ok bool) {
	index := strings.IndexByte(name, '.')
	if index <= 0 || index == len(name)-1 {
		return "", "", false
	}
	return name[:index], name[index+1:], true
}

// resolveMember decides `alias.member` with modules.Lookup and returns the
// internal name to substitute. On failure it reports and still returns the
// would-be internal name so the failure does not cascade.
func (l *moduleLoader) resolveMember(pkg *loadedPackage, file *packageFile, binding *importBinding, member string, node ast.Node) string {
	target := l.packages[binding.Path]
	internal := modules.Mangle(binding.Path, member)
	if target == nil {
		return internal
	}
	if builtin, ok := builtinNamespaceMember(target, binding, member); ok {
		return builtin
	}
	found, outcome := modules.Lookup(target.Exports, binding.sig, member)
	switch outcome {
	case modules.Resolved:
		_ = found
		if fresh, abstract := binding.abstractNames[member]; abstract {
			// A sealed `Name: type` member is a fresh abstract type.
			return fresh
		}
		return internal
	case modules.NotInSignature:
		d := l.reportAt(CodeSignatureMismatch, fileName(file, binding), node, "%s.%s is outside the signature %s was sealed with", binding.Alias, member, binding.Alias)
		d.AddNote("a sealed import exposes exactly the members its signature lists")
	case modules.NoSuchMember:
		l.reportAt(CodeNoSuchMember, fileName(file, binding), node, "package %s has no member %s", binding.Template, member)
	case modules.NotExported:
		d := l.reportAt(CodeMemberNotExported, fileName(file, binding), node, "%s is not exported by package %s", member, binding.Template)
		d.AddHelp(fmt.Sprintf("mark the declaration pub in package %s to export it", binding.Template))
	}
	return internal
}

// builtinNamespaceMember resolves `atomic.<operation>_<order>` to the
// language builtin `atomic_<operation>_<order>` when the importer binds the
// standard library's atomic package unsealed and the package itself declares
// no member of that name (docs/spec/89-atomic.md section 3). The qualified
// spelling is the builtin: the substituted identifier is the one
// semir.LookupAtomicBuiltin owns, so the checker, the interpreter, and every
// backend see exactly the flat call and no wrapper exists to inline. A
// package declaration of the same name wins, and a sealed import exposes
// only its signature, so the namespace never widens what a signature admits.
func builtinNamespaceMember(target *loadedPackage, binding *importBinding, member string) (string, bool) {
	prefix, namespaced := stdlib.BuiltinNamespaces[binding.Path]
	if !namespaced || target.Dir != "<stdlib>" || binding.sig != nil {
		return "", false
	}
	if _, declared := target.Exports[member]; declared {
		return "", false
	}
	builtin := prefix + member
	if _, recognized := semir.LookupAtomicBuiltin(builtin); !recognized {
		return "", false
	}
	return builtin, true
}

func fileName(file *packageFile, binding *importBinding) string {
	if file != nil {
		return file.Path
	}
	return binding.File
}

// coerceCall wraps expr in a compiler-only coercion builtin between a fresh
// abstract type and its underlying type (typechecker/modules.go).
func coerceCall(builtin string, tok token.Token, expr ast.Expression) ast.Expression {
	callee := &ast.Identifier{Token: tok, Value: builtin}
	callee.Token.Literal = builtin
	return &ast.InvocationExpression{Token: tok, Function: callee, Arguments: []ast.Expression{expr}}
}

// rewriteSealedCall rewrites `alias.member(args)` through a sealed import
// whose member signature mentions abstract type members: arguments in
// abstract positions are unwrapped to the underlying type and an abstract
// result is wrapped, so the fresh type is introduced and eliminated only at
// the sealed boundary (section 6.3).
func (l *moduleLoader) rewriteSealedCall(pkg *loadedPackage, file *packageFile, call *ast.InvocationExpression) ast.Expression {
	access, isAccess := call.Function.(*ast.IndexExpression)
	if !isAccess || !access.Dot {
		return nil
	}
	base, isIdent := access.Left.(*ast.Identifier)
	member, isMember := access.Index.(*ast.Identifier)
	if !isIdent || !isMember {
		return nil
	}
	binding := pkg.Imports[base.Value]
	if binding == nil || binding.coerce == nil {
		return nil
	}
	coercion := binding.coerce[member.Value]
	if coercion == nil || coercion.value != "" {
		return nil
	}
	binding.Used = true
	internal := l.resolveMember(pkg, file, binding, member.Value, access)
	callee := &ast.Identifier{Token: base.Token, Value: internal}
	callee.Token.Literal = internal
	rewritten := &ast.InvocationExpression{BaseNode: call.BaseNode, Token: call.Token, Function: callee}
	for i, arg := range call.Arguments {
		if i < len(coercion.params) && coercion.params[i] != "" {
			arg = coerceCall("__concrete_"+coercion.params[i], base.Token, arg)
		}
		rewritten.Arguments = append(rewritten.Arguments, arg)
	}
	if coercion.result != "" {
		return coerceCall("__abstract_"+coercion.result, base.Token, rewritten)
	}
	return rewritten
}

// prepareSignature resolves a sealed import's signature shape (inline, a
// shape declared in this package, or an exported shape of an imported
// package), validates membership and kind against the package's export
// table, marks abstract type members opaque for this package, and
// substitutes type members in place before renaming (section 6.3).
func (l *moduleLoader) prepareSignature(pkg *loadedPackage, binding *importBinding) {
	if binding.Signature == nil {
		return
	}
	target := l.packages[binding.Path]
	if target == nil {
		return
	}
	shape := l.signatureShape(pkg, binding)
	if shape == nil {
		return
	}
	binding.shape = shape
	binding.sigKinds = map[string]modules.MemberKind{}
	binding.abstractNames = map[string]string{}
	binding.coerce = map[string]*memberCoercion{}
	typeMembers := map[string]string{}
	usingKey := pkg.Path
	for _, field := range shape.FieldOrder {
		binding.sigOrder = append(binding.sigOrder, field.Name)
		if ident, isIdent := field.Value.(*ast.Identifier); isIdent && ident.Value == "type" {
			binding.sigKinds[field.Name] = modules.KindType
			internal := modules.Mangle(binding.Path, field.Name)
			typeMembers[field.Name] = internal
			if field.Manifest != nil {
				// `Key: type = T`: shared, transparent; T must be the
				// package's definition (checked by the type checker).
				l.obligations = append(l.obligations, typechecker.SignatureObligation{
					Internal: internal, Member: binding.Alias + "." + field.Name, Type: field.Manifest, Node: binding.Statement, TypeMember: true,
				})
				continue
			}
			// An abstract member is a fresh nominal type for this binding;
			// its definition is unreachable here (sealed opacity).
			fresh := modules.Mangle(pkg.Path+"@"+binding.Alias, field.Name)
			binding.abstractNames[field.Name] = fresh
			l.abstract[fresh] = internal
			if l.sealed[fresh] == nil {
				l.sealed[fresh] = map[string]bool{}
			}
			l.sealed[fresh][usingKey] = true
			continue
		}
		binding.sigKinds[field.Name] = modules.KindValue
	}
	// Value members mentioning abstract members need boundary coercions.
	for _, field := range shape.FieldOrder {
		if binding.sigKinds[field.Name] != modules.KindValue {
			continue
		}
		abstractOf := func(expr ast.Expression) string {
			if ident, isIdent := expr.(*ast.Identifier); isIdent {
				return binding.abstractNames[ident.Value]
			}
			return ""
		}
		switch t := field.Value.(type) {
		case *ast.FunctionTypeExpression:
			coercion := &memberCoercion{result: abstractOf(t.Return)}
			mentions := coercion.result != ""
			for _, param := range t.Parameters {
				fresh := abstractOf(param)
				mentions = mentions || fresh != ""
				coercion.params = append(coercion.params, fresh)
			}
			if mentions {
				binding.coerce[field.Name] = coercion
			}
		default:
			if fresh := abstractOf(field.Value); fresh != "" {
				binding.coerce[field.Name] = &memberCoercion{value: fresh}
			}
		}
	}
	binding.sig = &modules.Signature{Members: binding.sigKinds}
	problems := modules.Conforms(target.Exports, *binding.sig, binding.sigOrder)
	for _, problem := range problems {
		switch problem.Outcome {
		case modules.NoSuchMember:
			l.reportAt(CodeSignatureMismatch, binding.File, binding.Statement, "signature member %s: package %s has no such declaration", problem.Name, binding.Path)
		case modules.NotExported:
			l.reportAt(CodeSignatureMismatch, binding.File, binding.Statement, "signature member %s is not exported by package %s", problem.Name, binding.Path)
		default:
			l.reportAt(CodeSignatureMismatch, binding.File, binding.Statement, "signature member %s must be a %s, but package %s declares a %s", problem.Name, problem.Want, binding.Path, problem.Got)
		}
	}
	if len(problems) != 0 {
		binding.shape = nil
		return
	}
	// Sibling type members denote the package's types. Substituted names
	// are internal (or prelude) names, which the renaming walk leaves alone.
	for _, field := range shape.FieldOrder {
		if binding.sigKinds[field.Name] != modules.KindValue {
			continue
		}
		value := field.Value
		(&syntaxVisitor{ident: func(id *ast.Identifier, label bool) {
			if label {
				return
			}
			if internal, isTypeMember := typeMembers[id.Value]; isTypeMember {
				id.Value = internal
			}
		}}).walk(reflect.ValueOf(&value).Elem(), false)
	}
}

// signatureShape resolves the signature expression to a record shape:
// inline `{ ... }`, `Name` declared in this package, or `alias.Name`
// exported by an imported package.
func (l *moduleLoader) signatureShape(pkg *loadedPackage, binding *importBinding) *ast.RecordLiteral {
	switch sig := binding.Signature.(type) {
	case *ast.RecordLiteral:
		if sig.TypeName == nil {
			return sig
		}
	case *ast.Identifier:
		if library, member, qualified := splitDotted(sig.Value); qualified {
			other := pkg.Imports[library]
			if other == nil {
				break
			}
			other.Used = true
			source := l.packages[other.Path]
			if source == nil {
				break
			}
			if _, outcome := modules.Lookup(source.Exports, other.sig, member); outcome != modules.Resolved {
				l.reportAt(CodeSignatureMismatch, binding.File, binding.Statement, "signature %s is not an exported shape of package %s", sig.Value, other.Path)
				return nil
			}
			if shape := declaredShape(source, modules.Mangle(other.Path, member)); shape != nil {
				return shape
			}
			break
		}
		if shape := declaredShape(pkg, sig.Value); shape != nil {
			return shape
		}
	}
	l.reportAt(CodeSignatureMismatch, binding.File, binding.Statement, "an import signature must be a record shape { member: Type, Name: type, ... }, inline or declared as Name: type = { ... }")
	return nil
}

// declaredShape finds `name: type = { ... }` in a package's files. Imported
// packages have already been renamed, so name is their internal name.
func declaredShape(pkg *loadedPackage, name string) *ast.RecordLiteral {
	for _, file := range pkg.Files {
		for _, stmt := range file.Root.Statements {
			adt, isADT := stmt.(*ast.ADTType)
			if !isADT || adt.Name == nil || adt.Name.Value != name || len(adt.Variants) != 1 {
				continue
			}
			if shape, isShape := adt.Variants[0].Literal.(*ast.RecordLiteral); isShape && shape.TypeName == nil {
				return shape
			}
		}
	}
	return nil
}

// collectObligations records, after renaming, the member types the checker
// must verify for a sealed import, and the contract for offline checks.
func (l *moduleLoader) collectObligations(pkg *loadedPackage, binding *importBinding) {
	if binding.shape == nil {
		return
	}
	sealed := SealedImport{Importer: pkg.Path, Alias: binding.Alias, Package: binding.Template}
	for _, field := range binding.shape.FieldOrder {
		member := SealedMember{Name: field.Name, Kind: "type"}
		if binding.sigKinds[field.Name] == modules.KindValue {
			member.Kind = "value"
			if canonical, err := canonicalTypeExpression(field.Value); err == nil {
				member.Type = dependencySpelling(canonical, binding.Path)
			}
		}
		sealed.Members = append(sealed.Members, member)
	}
	l.sealedList = append(l.sealedList, sealed)
	for _, field := range binding.shape.FieldOrder {
		if binding.sigKinds[field.Name] != modules.KindValue {
			continue
		}
		internal := modules.Mangle(binding.Path, field.Name)
		l.obligations = append(l.obligations, typechecker.SignatureObligation{
			Internal: internal,
			Member:   binding.Alias + "." + field.Name,
			Type:     field.Value,
			Node:     binding.Statement,
		})
	}
}

// firstIdentifier returns the leftmost identifier of a type expression.
func firstIdentifier(expr ast.Expression) *ast.Identifier {
	switch e := expr.(type) {
	case *ast.Identifier:
		return e
	case *ast.IndexExpression:
		return firstIdentifier(e.Left)
	case *ast.PrefixExpression:
		return firstIdentifier(e.Right)
	}
	return nil
}

// merge assembles the flat program: bootstrap imports first, dependencies
// in compile order, the root package last.
func (l *moduleLoader) merge(order []string, root *loadedPackage) *SyntaxTree {
	program := &ast.Program{}
	bootstrap := map[string]*ast.ImportStatement{}
	for _, path := range order {
		for name, imp := range l.packages[path].Bootstrap {
			if _, seen := bootstrap[name]; !seen {
				bootstrap[name] = imp
			}
		}
	}
	for _, name := range []string{"std", "testing"} {
		if imp, present := bootstrap[name]; present {
			program.Statements = append(program.Statements, imp)
		}
	}
	// The root package's clause is not forwarded: root declarations keep
	// their source names in the emitted C (oak_<name>) whatever the package
	// is called, so single-file programs, `oak build` roots, and the test
	// runner's harness agree on one naming rule.
	for _, path := range order {
		if path == root.Path {
			continue
		}
		program.Statements = append(program.Statements, l.packages[path].Statements...)
	}
	program.Statements = append(program.Statements, root.Statements...)
	public := &ast.Program{Statements: append([]ast.Statement(nil), root.Statements...)}
	// The library sugar's route to package members (section 9): the exported
	// members of the sugar packages under their own spelling, and the
	// compatibility spellings of the others. Nothing else is in the table,
	// and only compiler-generated syntax is resolved through it, so importing
	// a package never binds an unqualified name in the importer.
	libraryNames := map[string]string{}
	for _, path := range order {
		pkg := l.packages[path]
		if pkg.Dir != "<stdlib>" {
			continue
		}
		if sugarPackage(path) {
			for name, member := range pkg.Exports {
				if member.Exported {
					libraryNames[name] = modules.Mangle(path, name)
				}
			}
		}
		for _, compatibility := range stdlib.CompatibilityNames[path] {
			member, exported := pkg.Exports[compatibility.Member]
			if exported && member.Exported {
				libraryNames[compatibility.Name] = modules.Mangle(path, compatibility.Member)
			}
		}
	}
	// Module ownership of every loaded package, for per-module discipline
	// profiles (docs/spec/85-discipline.md section 1): the module whose path
	// is the longest prefix of the package's import path, the same rule
	// resolveImportDir applies when locating the directory.
	moduleOf := map[string]string{}
	moduleProfiles := map[string]string{}
	moduleAdmits := map[string]map[string]bool{}
	standardLibrary := map[string]bool{}
	for _, path := range order {
		pkg := l.packages[path]
		if pkg.Dir == "<stdlib>" {
			standardLibrary[path] = true
			continue
		}
		importPath := path
		if pkg.TemplatePath != "" {
			importPath = pkg.TemplatePath
		}
		if module, ok := l.moduleOfPath(importPath); ok {
			moduleOf[path] = module.Manifest.Path
			moduleProfiles[module.Manifest.Path] = module.Manifest.Profile
			moduleAdmits[module.Manifest.Path] = admittedCodes(module.Manifest)
		}
	}
	imports := map[string][]string{}
	qualifiers := map[string][]ImportQualifier{}
	for _, path := range order {
		pkg := l.packages[path]
		imports[path] = append([]string(nil), pkg.Edges...)
		for _, alias := range sortedAliases(pkg.Imports) {
			binding := pkg.Imports[alias]
			if bootstrapImports[binding.Path] || l.packages[binding.Path] == nil {
				continue
			}
			qualifier := ImportQualifier{Alias: alias, Package: binding.Path, Display: binding.Template}
			if qualifier.Display == "" {
				qualifier.Display = binding.Path
			}
			if binding.sig != nil {
				qualifier.Sealed = map[string]bool{}
				for member := range binding.sig.Members {
					qualifier.Sealed[member] = true
				}
			}
			qualifiers[path] = append(qualifiers[path], qualifier)
		}
	}
	nestedDeclarations := map[string][]ast.Statement{}
	for _, path := range l.nested {
		if pkg := l.packages[path]; pkg != nil {
			nestedDeclarations[path] = pkg.Statements
		}
	}
	rootModule := ""
	steady := map[string]string{}
	if l.root != nil {
		rootModule = l.root.Manifest.Path
		moduleProfiles[rootModule] = l.root.Manifest.Profile
		moduleAdmits[rootModule] = admittedCodes(l.root.Manifest)
		// Steady-state entry points must be functions of packages this
		// module contains; the check happens here, where every package and
		// its exports are known, so an entry that names nothing fails the
		// build rather than silently forbidding nothing.
		for _, entry := range l.root.Manifest.Steady {
			pkg := l.packages[entry.Path]
			if pkg == nil || moduleOf[entry.Path] != rootModule {
				l.reportDirective(CodeManifest, l.root, []string{"steady", entry.Path, entry.Name}, "steady entry %s %s names a package this module does not contain", entry.Path, entry.Name)
				continue
			}
			member, ok := pkg.Exports[entry.Name]
			if !ok || member.Kind != modules.KindValue {
				l.reportDirective(CodeManifest, l.root, []string{"steady", entry.Path, entry.Name}, "steady entry %s %s names no function of that package", entry.Path, entry.Name)
				continue
			}
			internal := entry.Name
			if !pkg.IsRoot {
				internal = modules.Mangle(pkg.Path, entry.Name)
			}
			steady[internal] = entry.Path + " " + entry.Name
		}
	}
	exports := map[string]modules.Exports{}
	renames := map[string]map[string]string{}
	for path, pkg := range l.packages {
		exports[path] = pkg.Exports
		renames[path] = pkg.Renames
		if len(pkg.LayoutNamed) != 0 {
			// What a label of that spelling names is the function, as for
			// a callable spelled like a builtin: the checker is told both.
			known := make(map[string]string, len(pkg.Renames)+len(pkg.LayoutNamed))
			for name, internal := range pkg.Renames {
				known[name] = internal
			}
			for name, internal := range pkg.LayoutNamed {
				known[name] = internal
			}
			renames[path] = known
		}
	}
	links := l.collectLinks(moduleOf)
	if observe := l.comp.inputObserver; observe != nil {
		for _, link := range links {
			if link.Kind == "object" && link.Path != "" {
				observe(InputLinked, link.Path)
			}
		}
	}
	sourceFiles := make([]string, 0, len(l.sourceFiles))
	for file := range l.sourceFiles {
		sourceFiles = append(sourceFiles, file)
	}
	sort.Strings(sourceFiles)
	sourceDirs := make([]SourceDirInput, 0, len(l.sourceDirs))
	for _, dir := range l.sourceDirs {
		sourceDirs = append(sourceDirs, dir)
	}
	sort.Slice(sourceDirs, func(i, j int) bool { return sourceDirs[i].Path < sourceDirs[j].Path })
	absentFiles := make([]string, 0, len(l.absentFiles))
	for file := range l.absentFiles {
		absentFiles = append(absentFiles, file)
	}
	sort.Strings(absentFiles)
	noSourceDirs := make([]string, 0, len(l.noSourceDirs))
	for dir := range l.noSourceDirs {
		noSourceDirs = append(noSourceDirs, dir)
	}
	sort.Strings(noSourceDirs)
	cachedModules := make([]CachedModuleInput, 0, len(l.cachedModules))
	for _, cm := range l.cachedModules {
		cachedModules = append(cachedModules, cm)
	}
	sort.Slice(cachedModules, func(i, j int) bool { return cachedModules[i].Dir < cachedModules[j].Dir })
	info := &ModuleInfo{Links: links, Public: public, OpaqueTypes: l.opaque, Exports: exports, Renames: renames, SealedOpaque: l.sealed, Abstract: l.abstract, Obligations: l.obligations, Parameters: l.parameters, Packages: order, PreludeCore: l.preludeCore, AsmUnits: l.asmUnits, LibraryNames: libraryNames, ModuleOf: moduleOf, ModuleProfiles: moduleProfiles, ModuleAdmits: moduleAdmits, RootModule: rootModule, RootPackage: root.Path, StandardLibrary: standardLibrary, Sealed: l.sealedList, NestedModules: l.nested, NestedDeclarations: nestedDeclarations, Steady: steady, Imports: imports, Qualifiers: qualifiers, SourceFiles: sourceFiles, SourceDirs: sourceDirs, AbsentFiles: absentFiles, NoSourceDirs: noSourceDirs, CachedModules: cachedModules}
	// A package is a directory. The root package of one file given alone
	// is that file (WithFile): the name the emitted C gives a trap in it,
	// the text a proof is bound to, and the name of what was to be built
	// are the file's, as they were when a file compiled as a bare source.
	origin := SourceText{Path: root.Dir}
	if l.comp.rootFile != "" {
		origin = l.comp.source
		info.RootFile = l.comp.rootFile
	}
	return &SyntaxTree{
		Source:  origin,
		File:    root.Files[0].File,
		Root:    program,
		Modules: info,
	}
}

// syntaxVisitor walks a syntax tree reflectively. expr is called on every
// settable expression slot (pre-order) and may replace its content; ident
// is called on every identifier with label=true for member labels
// (`.field`, variant and method names) that name nothing in scope.
type syntaxVisitor struct {
	expr  func(slot reflect.Value)
	ident func(id *ast.Identifier, label bool)
	// tag is called on every field tag namespace (a string, not an
	// identifier node): package-scoped tag schemas rename through it. at
	// is the token the name was written at, when the node has one.
	tag func(name *string, at *token.Token)
	// lowered says the walk is a stage's after the checker, over what a
	// lane lowers: it does not enter the declaration of a template inside
	// a body (templateOfBody).
	lowered bool
}

var (
	tokenType           = reflect.TypeOf(token.Token{})
	identifierType      = reflect.TypeOf(&ast.Identifier{})
	indexExpressionType = reflect.TypeOf(ast.IndexExpression{})
	variantExprType     = reflect.TypeOf(ast.VariantExpression{})
	variantPatternType  = reflect.TypeOf(ast.VariantPattern{})
	adtVariantType      = reflect.TypeOf(ast.ADTVariant{})
	interfaceMethodType = reflect.TypeOf(ast.InterfaceMethod{})
	functionStmtType    = reflect.TypeOf(ast.FunctionStatement{})
	fieldAccessorType   = reflect.TypeOf(ast.FieldAccessorExpression{})
	importStmtType      = reflect.TypeOf(ast.ImportStatement{})
	fieldTagType        = reflect.TypeOf(ast.FieldTag{})
	dispatchSlotType    = reflect.TypeOf(ast.DispatchSlot{})
	packageStmtType     = reflect.TypeOf(ast.PackageStatement{})
)

func (sv *syntaxVisitor) walk(v reflect.Value, label bool) {
	switch v.Kind() {
	case reflect.Interface:
		if v.IsNil() {
			return
		}
		if _, isExpr := v.Interface().(ast.Expression); isExpr && v.CanSet() && sv.expr != nil {
			sv.expr(v)
		}
		sv.walk(v.Elem(), label)
	case reflect.Pointer:
		if v.IsNil() {
			return
		}
		if v.Type() == identifierType {
			if sv.ident != nil {
				sv.ident(v.Interface().(*ast.Identifier), label)
			}
			return
		}
		if sv.lowered && v.Type().Elem() == functionStmtType && templateOfBody(v.Interface()) {
			return
		}
		sv.walk(v.Elem(), label)
	case reflect.Struct:
		t := v.Type()
		if t == tokenType || t == packageStmtType {
			return
		}
		if t == fieldTagType && sv.tag != nil && v.CanAddr() {
			sv.tag(v.FieldByName("Name").Addr().Interface().(*string), v.FieldByName("Token").Addr().Interface().(*token.Token))
		}
		if t == dispatchSlotType && sv.tag != nil && v.CanAddr() {
			// A dispatch slot names its realization as a string
			// (docs/spec/93-simd.md section 6): a library package's
			// realization resolves to the package's internal name like any
			// other reference.
			sv.tag(v.FieldByName("Realization").Addr().Interface().(*string), nil)
		}
		for _, vf := range visitorFields(t) {
			slotLabel := label || vf.alwaysLabel
			if !slotLabel && vf.dotLabelIdx >= 0 {
				slotLabel = v.Field(vf.dotLabelIdx).Bool()
			} else if !slotLabel && vf.recvLabelIdx >= 0 {
				slotLabel = !v.Field(vf.recvLabelIdx).IsNil()
			}
			sv.walk(v.Field(vf.index), slotLabel)
		}
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			sv.walk(v.Index(i), label)
		}
	case reflect.Map:
		if v.Len() == 0 {
			return
		}
		keys := v.MapKeys()
		sort.Slice(keys, func(i, j int) bool { return keys[i].String() < keys[j].String() })
		for _, key := range keys {
			value := reflect.New(v.Type().Elem()).Elem()
			value.Set(v.MapIndex(key))
			sv.walk(value, label)
			v.SetMapIndex(key, value)
		}
	}
}

type visitorField struct {
	index        int
	alwaysLabel  bool
	dotLabelIdx  int // >= 0: label when struct field dotLabelIdx is true (IndexExpression.Dot)
	recvLabelIdx int // >= 0: label when struct field recvLabelIdx is non-nil (FunctionStatement.Receiver)
}

var visitorFieldCache sync.Map // reflect.Type -> []visitorField

func typeCanReachVisitorNode(typ reflect.Type, seen map[reflect.Type]bool) bool {
	if typ == fieldTagType || typ == dispatchSlotType {
		return true
	}
	switch typ.Kind() {
	case reflect.Pointer, reflect.Interface:
		return true
	case reflect.Slice, reflect.Map:
		return typeCanReachVisitorNode(typ.Elem(), seen)
	case reflect.Struct:
		if typ == tokenStructType || seen[typ] {
			return false
		}
		seen[typ] = true
		for i := 0; i < typ.NumField(); i++ {
			f := typ.Field(i)
			if f.IsExported() && typeCanReachVisitorNode(f.Type, seen) {
				return true
			}
		}
	}
	return false
}

func visitorFields(t reflect.Type) []visitorField {
	if cached, ok := visitorFieldCache.Load(t); ok {
		return cached.([]visitorField)
	}
	var dotIdx, recvIdx = -1, -1
	if t == indexExpressionType {
		if f, ok := t.FieldByName("Dot"); ok && len(f.Index) == 1 {
			dotIdx = f.Index[0]
		}
	} else if t == functionStmtType {
		if f, ok := t.FieldByName("Receiver"); ok && len(f.Index) == 1 {
			recvIdx = f.Index[0]
		}
	}
	var fields []visitorField
	for i := 0; i < t.NumField(); i++ {
		field := t.Field(i)
		if !field.IsExported() {
			continue
		}
		if t == importStmtType && field.Name != "Signature" {
			continue
		}
		if !typeCanReachVisitorNode(field.Type, map[reflect.Type]bool{}) {
			continue
		}
		vf := visitorField{index: i, dotLabelIdx: -1, recvLabelIdx: -1}
		switch t {
		case indexExpressionType:
			if field.Name == "Index" {
				vf.dotLabelIdx = dotIdx
			}
		case variantExprType, variantPatternType:
			vf.alwaysLabel = field.Name == "Variant"
		case adtVariantType, interfaceMethodType:
			vf.alwaysLabel = field.Name == "Name"
		case fieldAccessorType:
			vf.alwaysLabel = field.Name == "Field"
		case functionStmtType:
			if field.Name == "Name" {
				vf.recvLabelIdx = recvIdx
			}
		}
		fields = append(fields, vf)
	}
	cached, _ := visitorFieldCache.LoadOrStore(t, fields)
	return cached.([]visitorField)
}

// instancePath is the identity of a generic package instantiation: the
// template path, '@', and the resolved argument atoms joined by ','. Import
// paths contain no '@' and atoms no ',', so the identity decodes uniquely
// and mangles injectively (section 6.7).
func (l *moduleLoader) instancePath(pkg *loadedPackage, template string, arguments []ast.Expression, file *packageFile, node ast.Node) string {
	atoms := make([]string, 0, len(arguments))
	for _, argument := range arguments {
		atom, ok := l.argumentAtom(pkg, argument)
		if !ok {
			l.reportAt(CodeGenericPackageArgument, file.Path, node, "instantiation argument %s is not a primitive type, an integer constant, a declared type, or an imported type", argument.String())
			atom = "?"
		}
		atoms = append(atoms, atom)
	}
	return template + "@" + strings.Join(atoms, ",")
}

// argumentAtom resolves an instantiation argument as the importer would
// resolve it: primitives and constants stand for themselves, the importer's
// own types and imported types become their internal names.
func (l *moduleLoader) argumentAtom(pkg *loadedPackage, argument ast.Expression) (string, bool) {
	switch a := argument.(type) {
	case *ast.IntegerLiteral:
		return fmt.Sprintf("%d", a.Value), true
	case *ast.Identifier:
		if primitiveTypeNames[a.Value] {
			return a.Value, true
		}
		if library, member, qualified := splitDotted(a.Value); qualified {
			binding := pkg.Imports[library]
			if binding == nil {
				return "", false
			}
			binding.Used = true
			if bootstrapImports[binding.Path] {
				return member, true
			}
			return modules.Mangle(binding.Path, member), true
		}
		if member, declared := pkg.Exports[a.Value]; declared && member.Kind == modules.KindType {
			if pkg.IsRoot {
				return a.Value, true
			}
			return modules.Mangle(pkg.Path, a.Value), true
		}
		if internal, renamed := pkg.Renames[a.Value]; renamed {
			return internal, true
		}
	case *ast.IndexExpression:
		if a.Dot {
			return "", false
		}
		left, ok := l.argumentAtom(pkg, a.Left)
		if !ok {
			return "", false
		}
		right, ok := l.argumentAtom(pkg, a.Index)
		if !ok {
			return "", false
		}
		return left + "_" + right, true
	}
	return "", false
}

var primitiveTypeNames = map[string]bool{
	"i8": true, "i16": true, "i32": true, "i64": true,
	"u8": true, "u16": true, "u32": true, "u64": true, "u128": true,
	"int": true, "uint": true, "ptr": true, "uptr": true,
	"byte": true, "rune": true, "Bool": true, "string": true,
	"f32": true, "f64": true, "f16": true, "bf16": true, "f8e4m3": true, "f8e5m2": true,
}

// instantiate substitutes a generic package's parameters with the import's
// arguments (or checks that a non-generic package received none).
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
	bindings := map[string]ast.Expression{}
	for i, param := range params {
		if param.Name == nil {
			return false
		}
		bindings[param.Name.Value] = arguments[i]
	}
	// Arguments are spelled in the importer; resolve them to what the
	// importer's own elaboration would produce so the instance and its
	// importer agree on every name.
	resolved := map[string]ast.Expression{}
	pkg.arguments = map[string]bool{}
	for name, argument := range bindings {
		resolved[name] = l.resolvedArgument(importer, argument)
		// The instance names what its arguments name (elaborate).
		(&syntaxVisitor{ident: func(id *ast.Identifier, label bool) {
			if !label {
				pkg.arguments[id.Value] = true
			}
		}}).walk(reflect.ValueOf(resolved[name]), false)
	}
	// Declared parameter contracts are checked at the import site by the
	// type checker, against the resolved argument (section 6.7).
	for _, param := range params {
		if param.Constraint == nil {
			continue
		}
		// `N: u32` is a const parameter: its argument must be an integer
		// constant, which the substitution already requires literally.
		if kind, isIdent := param.Constraint.(*ast.Identifier); isIdent && primitiveTypeNames[kind.Value] {
			if _, isLiteral := resolved[param.Name.Value].(*ast.IntegerLiteral); !isLiteral {
				l.reportAt(CodeGenericPackageArgument, importer.File, importer.Statement, "parameter %s: %s takes an integer constant, got %s", param.Name.Value, kind.Value, resolved[param.Name.Value].String())
				return false
			}
			continue
		}
		constraint := cloneSyntax(reflect.ValueOf(param.Constraint)).Interface().(ast.Expression)
		pkg.pendingParams = append(pkg.pendingParams, typechecker.ParameterObligation{
			Package:    pkg.TemplatePath,
			Param:      param.Name.Value,
			Constraint: constraint,
			Argument:   resolved[param.Name.Value],
			Node:       importer.Statement,
		})
	}
	for _, file := range pkg.Files {
		for _, stmt := range file.Root.Statements {
			if c, ok := stmt.(*ast.PackageStatement); ok {
				c.TypeParams = nil
			}
		}
		(&syntaxVisitor{
			expr: func(slot reflect.Value) {
				if ident, isIdent := slot.Interface().(*ast.Identifier); isIdent {
					if argument, bound := resolved[ident.Value]; bound {
						clone := cloneSyntax(reflect.ValueOf(argument)).Interface().(ast.Expression)
						slot.Set(reflect.ValueOf(clone))
					}
				}
			},
			ident: func(id *ast.Identifier, label bool) {
				if label {
					return
				}
				if argument, bound := resolved[id.Value]; bound {
					if argIdent, isIdent := argument.(*ast.Identifier); isIdent {
						id.Value = argIdent.Value
					} else if lit, isLit := argument.(*ast.IntegerLiteral); isLit {
						id.Value = fmt.Sprintf("%d", lit.Value)
					} else {
						l.reportAt(CodeGenericPackageArgument, file.Path, id, "parameter %s is used where only a type name can appear, but the argument %s is not a name", id.Value, argument.String())
					}
				}
			},
		}).walk(reflect.ValueOf(file.Root), false)
	}
	return true
}

// resolvedArgument rewrites an instantiation argument into the importer's
// resolved spelling (internal names for its own and imported types).
func (l *moduleLoader) resolvedArgument(importer *importBinding, argument ast.Expression) ast.Expression {
	pkg := l.packageOfBinding(importer)
	if pkg == nil {
		return argument
	}
	clone := cloneSyntax(reflect.ValueOf(argument)).Interface().(ast.Expression)
	(&syntaxVisitor{ident: func(id *ast.Identifier, label bool) {
		if label {
			return
		}
		if atom, ok := l.argumentAtom(pkg, id); ok {
			id.Value = atom
		}
	}}).walk(reflect.ValueOf(&clone).Elem(), false)
	return clone
}

func (l *moduleLoader) packageOfBinding(binding *importBinding) *loadedPackage {
	for _, pkg := range l.packages {
		for _, candidate := range pkg.Imports {
			if candidate == binding {
				return pkg
			}
		}
	}
	return nil
}

// dependencySpelling rewrites canonical type text containing internal names
// of package `path` into the spelling that package's own API snapshot uses:
// its declarations by bare name.
func dependencySpelling(canonical, path string) string {
	text := modules.DemangleText(canonical)
	return strings.ReplaceAll(text, path+".", "")
}

// collectLinks resolves every located module's `link` and `framework`
// lines into link order (docs/spec/83-modules.md section 4.6): the root
// module first, in declaration order, then each dependency module that
// contributes a loaded package, by module path. A `link` path is resolved
// against the declaring module's root, must exist as a regular file, and
// must stay inside that root through symlinks; anything else is a manifest
// error (OAK-M0112) naming the directive.
func (l *moduleLoader) collectLinks(moduleOf map[string]string) []LinkInput {
	var roots []*moduleRoot
	if l.root != nil {
		roots = append(roots, l.root)
	}
	var dependencyPaths []string
	seen := map[string]bool{}
	for _, module := range moduleOf {
		if (l.root != nil && module == l.root.Manifest.Path) || seen[module] {
			continue
		}
		seen[module] = true
		dependencyPaths = append(dependencyPaths, module)
	}
	sort.Strings(dependencyPaths)
	for _, module := range dependencyPaths {
		if root, ok := l.located[module]; ok {
			roots = append(roots, root)
		}
	}
	var links []LinkInput
	for _, root := range roots {
		for _, rel := range root.Manifest.Links {
			resolved, ok := l.resolveLinkInput(root, rel)
			if !ok {
				continue
			}
			links = append(links, LinkInput{Module: root.Manifest.Path, Kind: "object", Path: resolved})
		}
		for _, name := range root.Manifest.Frameworks {
			links = append(links, LinkInput{Module: root.Manifest.Path, Kind: "framework", Path: name})
		}
	}
	// A standard library realization's shim follows the manifests' inputs:
	// linked whenever the package is part of the program, once.
	var shimmed []string
	usesNetwork := false
	seenShim := map[string]bool{}
	for path, pkg := range l.packages {
		if pkg.Dir != "<stdlib>" {
			continue
		}
		realization := path
		if target, replaced := l.realizations[path]; replaced {
			realization = target
		}
		switch realization {
		case "regex", "net", "net/mail", "net/http", "net/tcp", "net/udp", "net/quic", "net/stream":
			usesNetwork = true
		}
		if _, hasShim := stdlib.NativeShims[realization]; hasShim && !seenShim[realization] {
			seenShim[realization] = true
			shimmed = append(shimmed, realization)
		}
	}
	sort.Strings(shimmed)
	for _, path := range shimmed {
		shim := stdlib.NativeShims[path]
		links = append(links, LinkInput{Module: "stdlib", Kind: "source", Path: shim.File, Source: shim.Source})
	}
	if usesNetwork {
		links = append(links, LinkInput{Module: "stdlib", Kind: "sdk", Path: "liboaknet.a"})
	}
	return links
}

// resolveLinkInput maps a manifest's `link` path to the absolute file it
// names, failing closed when the file is missing, is not a regular file, or
// resolves (through symlinks) outside the module root.
func (l *moduleLoader) resolveLinkInput(root *moduleRoot, rel string) (string, bool) {
	path := filepath.Join(root.Dir, filepath.FromSlash(rel))
	info, err := os.Stat(path)
	if err != nil {
		l.reportDirective(CodeManifest, root, []string{"link", rel}, "module %s: link %s: %v", root.Manifest.Path, rel, err)
		return "", false
	}
	if !info.Mode().IsRegular() {
		l.reportDirective(CodeManifest, root, []string{"link", rel}, "module %s: link %s is not a regular file", root.Manifest.Path, rel)
		return "", false
	}
	rootReal, err := filepath.EvalSymlinks(root.Dir)
	if err != nil {
		l.reportDirective(CodeManifest, root, []string{"link", rel}, "module %s: link %s: %v", root.Manifest.Path, rel, err)
		return "", false
	}
	pathReal, err := filepath.EvalSymlinks(path)
	if err != nil {
		l.reportDirective(CodeManifest, root, []string{"link", rel}, "module %s: link %s: %v", root.Manifest.Path, rel, err)
		return "", false
	}
	relCheck, err := filepath.Rel(rootReal, pathReal)
	if err != nil || relCheck == ".." || strings.HasPrefix(relCheck, ".."+string(filepath.Separator)) {
		l.reportDirective(CodeManifest, root, []string{"link", rel}, "module %s: link %s resolves outside the module root", root.Manifest.Path, rel)
		return "", false
	}
	abs, err := filepath.Abs(path)
	if err != nil {
		l.reportDirective(CodeManifest, root, []string{"link", rel}, "module %s: link %s: %v", root.Manifest.Path, rel, err)
		return "", false
	}
	return abs, true
}

// admittedCodes is the set of recorded-assumption codes a manifest admits.
func admittedCodes(manifest modules.Manifest) map[string]bool {
	if len(manifest.Admits) == 0 {
		return nil
	}
	codes := make(map[string]bool, len(manifest.Admits))
	for _, code := range manifest.Admits {
		codes[code] = true
	}
	return codes
}
