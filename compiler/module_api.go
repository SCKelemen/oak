package compiler

// Module-level API snapshots (docs/spec/82-package-semver.md section 6): the
// checked public API of every package in an oak.mod module, keyed by import
// path, produced through the ordinary package build so visibility, opacity,
// and the semantic gates apply exactly as they do when compiling.

import (
	"encoding/json"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/packageapi"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// ModulePackages lists the import paths and directories of every package in
// the module rooted at moduleDir (directories holding .oak files, excluding
// hidden directories, vendor, and testdata), in sorted path order.
func ModulePackages(moduleDir string) (modules.Manifest, map[string]string, error) {
	root, err := filepath.Abs(moduleDir)
	if err != nil {
		return modules.Manifest{}, nil, err
	}
	text, err := os.ReadFile(filepath.Join(root, modules.ManifestFile))
	if err != nil {
		return modules.Manifest{}, nil, fmt.Errorf("%s: %w", moduleDir, err)
	}
	manifest, err := modules.ParseManifest(string(text))
	if err != nil {
		return modules.Manifest{}, nil, err
	}
	packages := map[string]string{}
	err = filepath.WalkDir(root, func(path string, entry fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if entry.IsDir() {
			name := entry.Name()
			if path != root && (strings.HasPrefix(name, ".") || name == "vendor" || name == "testdata") {
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.HasSuffix(entry.Name(), ".oak") || strings.HasSuffix(entry.Name(), "_test.oak") {
			return nil
		}
		dir := filepath.Dir(path)
		rel, err := filepath.Rel(root, dir)
		if err != nil {
			return err
		}
		importPath := manifest.Path
		if rel != "." {
			importPath = manifest.Path + "/" + filepath.ToSlash(rel)
		}
		packages[importPath] = dir
		return nil
	})
	if err != nil {
		return manifest, nil, err
	}
	return manifest, packages, nil
}

// GenericPackages returns the generic packages among the packages of a
// module, import path to directory as ModulePackages lists them: the
// packages whose package clause declares parameters
// (docs/spec/83-modules.md section 6.7). A generic package is a template
// that an import instantiates with arguments, and it cannot be the root of
// a build (OAK-M0305). A command that builds every package of a module as a
// root therefore leaves these out, and says which
// (docs/spec/115-tooling.md section 1, "Generic packages").
//
// The answer is read from the source and builds nothing: the first
// statement of one of the directory's files is a package clause with
// parameters, which is what the loader asks before it refuses the package
// as a root. A directory with a file the parser refuses is not among them:
// that package is built as any other and is refused with its syntax errors,
// so what a command says of a package that does not parse is what it said
// before a generic package was left out.
func GenericPackages(packages map[string]string) map[string]string {
	generic := map[string]string{}
	for path, dir := range packages {
		if genericPackageDir(dir) {
			generic[path] = dir
		}
	}
	return generic
}

// genericPackageDir reports whether the package in dir is generic. The
// files are those a build of the package reads: .oak files that are neither
// hidden nor test files. Nearly every package is settled by the beginning
// of each of its files, which is all that is read of them; a directory
// with a clause that opens a parameter list is read whole and parsed, so
// that the answer is the parser's.
func genericPackageDir(dir string) bool {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return false
	}
	var files []string
	candidate := false
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".oak") || strings.HasPrefix(name, ".") || strings.HasSuffix(name, "_test.oak") {
			continue
		}
		file := filepath.Join(dir, name)
		files = append(files, file)
		candidate = candidate || fileOpensParameters(file)
	}
	if !candidate {
		return false
	}
	generic := false
	for _, file := range files {
		text, err := os.ReadFile(file)
		if err != nil {
			return false
		}
		p := parser.New(layout.New(scanner.New(string(text))))
		root := p.ParseProgram()
		p.RejectTopLevelStatements(root)
		if root == nil || len(p.Errors()) != 0 {
			return false
		}
		if len(root.Statements) == 0 {
			continue
		}
		if clause, ok := root.Statements[0].(*ast.PackageStatement); ok && len(clause.TypeParams) != 0 {
			generic = true
		}
	}
	return generic
}

// clauseHead is how much of a file is read to see how it begins: room for
// the comments that stand before a package clause. A file that is not
// settled within it is read whole.
const clauseHead = 4096

// fileOpensParameters reports whether the file begins, after its comments,
// with `package name [`: the only beginning of a file whose first statement
// can be a package clause with parameters.
func fileOpensParameters(path string) bool {
	file, err := os.Open(path)
	if err != nil {
		return false
	}
	defer file.Close()
	head := make([]byte, clauseHead)
	n, err := io.ReadFull(file, head)
	if err != nil && err != io.EOF && err != io.ErrUnexpectedEOF {
		return false
	}
	if opens, settled := clauseOpensParameters(string(head[:n]), err != nil); settled {
		return opens
	}
	rest, err := io.ReadAll(file)
	if err != nil {
		return false
	}
	opens, _ := clauseOpensParameters(string(head[:n])+string(rest), true)
	return opens
}

// clauseOpensParameters reports whether a source text begins, after its
// comments, with `package name [`. When the text is only the head of a
// file and ends before the answer does, it is not settled: a token that
// ends where the head ends may go on in the file.
func clauseOpensParameters(text string, whole bool) (opens, settled bool) {
	tokens := scanner.New(text)
	for _, want := range [...]token.TokenKind{token.PACKAGE, token.IDENT, token.LBRACK} {
		tok := tokens.NextToken()
		for tok.TokenKind == token.TRIVIA || tok.TokenKind == token.COMMENT || tok.TokenKind == token.SEMI {
			tok = tokens.NextToken()
		}
		if !whole && tok.ByteEnd >= len(text) {
			return false, false
		}
		if tok.TokenKind != want {
			return false, true
		}
	}
	return true, true
}

// GenericPackageImports returns the packages that the generic package in
// dir imports, as the loader lists a package's imports for `oak list`
// (ModuleInfo.Imports): the paths its files import, sorted, without the
// bootstrap imports. The second result is false when the source alone does
// not say them: an import that takes arguments names an instance, whose
// path the loader makes from the arguments as the importer resolves them
// (docs/spec/83-modules.md section 7), and a nested module is a package of
// its own that the loader declares (section 3.5).
func GenericPackageImports(dir string) ([]string, bool) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, false
	}
	imported := map[string]bool{}
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".oak") || strings.HasPrefix(name, ".") || strings.HasSuffix(name, "_test.oak") {
			continue
		}
		text, err := os.ReadFile(filepath.Join(dir, name))
		if err != nil {
			return nil, false
		}
		p := parser.New(layout.New(scanner.New(string(text))))
		root := p.ParseProgram()
		if root == nil || len(p.Errors()) != 0 {
			return nil, false
		}
		for _, stmt := range root.Statements {
			switch s := stmt.(type) {
			case *ast.ModuleDeclaration:
				return nil, false
			case *ast.ImportStatement:
				if s.Path == nil || len(s.Arguments) != 0 {
					return nil, false
				}
				if !bootstrapImports[s.Path.Value] {
					imported[s.Path.Value] = true
				}
			}
		}
	}
	paths := make([]string, 0, len(imported))
	for path := range imported {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	return paths, true
}

// ModuleAPISnapshot snapshots every package of a module at the given
// version. Each package is built as a root package, so its declarations keep
// their source names and only pub declarations are projected. A generic
// package (GenericPackages) cannot be built as a root and has no snapshot:
// the module's snapshot says nothing of it
// (docs/spec/82-package-semver.md section 6).
func ModuleAPISnapshot(moduleDir, version string) (packageapi.ModuleSnapshot, error) {
	snapshot, _, err := ModuleAPISnapshotOf(moduleDir, version, nil)
	return snapshot, err
}

// ModuleAPISnapshotOf is ModuleAPISnapshot for the packages of the module
// that only names by import path, and for every package when only is nil.
// A package that is not named is not built, so one that does not check
// does not stop the snapshot of another: `oak doc dir` documents the
// packages under a directory and not the module
// (docs/spec/115-tooling.md section 1, the row of `oak doc`). With the
// snapshot it returns the generic packages it left out among those asked
// for, import path to directory, for the command to name; they are
// returned beside an error too, once the module's packages are known.
func ModuleAPISnapshotOf(moduleDir, version string, only map[string]bool) (packageapi.ModuleSnapshot, map[string]string, error) {
	if _, err := packageapi.ParseVersion(version); err != nil {
		return packageapi.ModuleSnapshot{}, nil, err
	}
	manifest, packages, err := ModulePackages(moduleDir)
	if err != nil {
		return packageapi.ModuleSnapshot{}, nil, err
	}
	paths := make([]string, 0, len(packages))
	for path := range packages {
		if only == nil || only[path] {
			paths = append(paths, path)
		}
	}
	sort.Strings(paths)
	asked := make(map[string]string, len(paths))
	for _, path := range paths {
		asked[path] = packages[path]
	}
	generic := GenericPackages(asked)
	snapshot := packageapi.ModuleSnapshot{Module: manifest.Path, Version: version, Packages: map[string]packageapi.Snapshot{}}
	for _, path := range paths {
		if _, left := generic[path]; left {
			continue
		}
		comp := New().WithPackageName(path).WithPackageDir(packages[path]).WithCodegenChecks()
		model, err := comp.SemanticModel().Get()
		if err != nil {
			return packageapi.ModuleSnapshot{}, generic, fmt.Errorf("package %s: %w", path, err)
		}
		one, err := buildAPISnapshot(path, version, model, comp.options)
		if err != nil {
			return packageapi.ModuleSnapshot{}, generic, fmt.Errorf("package %s: %w", path, err)
		}
		snapshot.Packages[path] = one
		// Nested modules (83-modules.md section 3.5) are packages of the
		// module too: each is projected from its elaborated declarations,
		// spelled as a directory package would spell itself.
		nested, err := nestedAPISnapshots(model, version, comp.options)
		if err != nil {
			return packageapi.ModuleSnapshot{}, generic, fmt.Errorf("package %s: %w", path, err)
		}
		for nestedPath, one := range nested {
			if _, dup := snapshot.Packages[nestedPath]; dup {
				return packageapi.ModuleSnapshot{}, generic, fmt.Errorf("package %s is both a directory and a nested module", nestedPath)
			}
			snapshot.Packages[nestedPath] = one
		}
	}
	return snapshot, generic, nil
}

// nestedAPISnapshots snapshots every nested module of a checked package.
// Their declarations carry internal names after elaboration; every emitted
// name and type is demangled and the module's own path prefix dropped, so
// `Box` reads as `Box` and another package's type as `path.Name`, exactly as
// in a root build. Instances of generic packages carry no separate API.
func nestedAPISnapshots(model *SemanticModel, version string, options Options) (map[string]packageapi.Snapshot, error) {
	out := map[string]packageapi.Snapshot{}
	if model.Tree == nil || model.Tree.Modules == nil {
		return out, nil
	}
	for _, nestedPath := range model.Tree.Modules.NestedModules {
		if strings.Contains(nestedPath, "@") {
			continue
		}
		program := &ast.Program{Statements: model.Tree.Modules.NestedDeclarations[nestedPath]}
		spell := func(text string) string { return dependencySpelling(text, nestedPath) }
		one, err := snapshotDeclarations(nestedPath, version, program, model.TypeChecker, options, spell)
		if err != nil {
			return nil, fmt.Errorf("nested module %s: %w", nestedPath, err)
		}
		out[nestedPath] = one
	}
	return out, nil
}

// ReadModuleSnapshot decodes a module API snapshot file, bounded in size so a
// hostile archive cannot make the decoder allocate without limit.
func ReadModuleSnapshot(path string) (packageapi.ModuleSnapshot, error) {
	const limit = 64 << 20
	info, err := os.Stat(path)
	if err != nil {
		return packageapi.ModuleSnapshot{}, err
	}
	if info.Size() > limit {
		return packageapi.ModuleSnapshot{}, fmt.Errorf("%s exceeds %d bytes", path, limit)
	}
	data, err := os.ReadFile(path)
	if err != nil {
		return packageapi.ModuleSnapshot{}, err
	}
	// A module snapshot carries "packages"; a single-package snapshot
	// (`oak mod api --package`) carries "exports" and is read as a module of
	// one package, so the same diff and bump rules apply to both shapes.
	var shape struct {
		Packages json.RawMessage `json:"packages"`
		Exports  json.RawMessage `json:"exports"`
	}
	if err := json.Unmarshal(data, &shape); err != nil {
		return packageapi.ModuleSnapshot{}, fmt.Errorf("%s: %w", path, err)
	}
	if len(shape.Packages) == 0 && len(shape.Exports) != 0 {
		var one packageapi.Snapshot
		if err := json.Unmarshal(data, &one); err != nil {
			return packageapi.ModuleSnapshot{}, fmt.Errorf("%s: %w", path, err)
		}
		return packageapi.ModuleSnapshot{Module: one.Package, Version: one.Version, Packages: map[string]packageapi.Snapshot{one.Package: one}}, nil
	}
	var snapshot packageapi.ModuleSnapshot
	if err := json.Unmarshal(data, &snapshot); err != nil {
		return packageapi.ModuleSnapshot{}, fmt.Errorf("%s: %w", path, err)
	}
	return snapshot, nil
}

// VerifyArchiveAPI is the API-honesty check run by `oak mod download` on an
// extracted archive before it is installed (docs/spec/82-package-semver.md
// section 7): when the archive carries api.json, that snapshot must name the
// required version and equal the API the module's source actually exposes.
// An archive without api.json is accepted; the digest already pins its bytes.
func VerifyArchiveAPI(dir string, version packageapi.Version) error {
	carried, err := ReadModuleSnapshot(filepath.Join(dir, modules.APIFile))
	if os.IsNotExist(err) {
		return nil
	}
	if err != nil {
		return err
	}
	if carried.Version != version.String() {
		return fmt.Errorf("%s declares version %s, required %s", modules.APIFile, carried.Version, version)
	}
	actual, err := ModuleAPISnapshot(dir, version.String())
	if err != nil {
		return err
	}
	if !packageapi.SameAPI(carried, actual) {
		return fmt.Errorf("%s does not match the API the module's source exposes", modules.APIFile)
	}
	return nil
}

// TryResult is one package's outcome when built against a candidate.
type TryResult struct {
	Package string
	Err     error
}

// TryReplacement builds every package of the module at moduleDir with the
// dependency `path` replaced by the local module at candidateDir, deciding
// what no snapshot can: whether the module's unsealed imports of that
// dependency still compile (docs/spec/82-package-semver.md section 8). The
// candidate's oak.mod must declare `path`; the module's manifest is never
// rewritten and nothing is fetched. A generic package of the module has no
// result of its own: it is built where a package of the module imports it
// with arguments, in that package's result.
func TryReplacement(moduleDir, path, candidateDir string) ([]TryResult, error) {
	candidate, err := filepath.Abs(candidateDir)
	if err != nil {
		return nil, err
	}
	text, err := os.ReadFile(filepath.Join(candidate, modules.ManifestFile))
	if err != nil {
		return nil, fmt.Errorf("candidate: %w", err)
	}
	manifest, err := modules.ParseManifest(string(text))
	if err != nil {
		return nil, fmt.Errorf("candidate: %w", err)
	}
	if manifest.Path != path {
		return nil, fmt.Errorf("candidate %s declares module %q, not %q", candidate, manifest.Path, path)
	}
	_, packages, err := ModulePackages(moduleDir)
	if err != nil {
		return nil, err
	}
	generic := GenericPackages(packages)
	paths := make([]string, 0, len(packages))
	for p := range packages {
		if _, left := generic[p]; left {
			continue
		}
		paths = append(paths, p)
	}
	sort.Strings(paths)
	results := make([]TryResult, 0, len(paths))
	for _, p := range paths {
		_, err := New().WithPackageDir(packages[p]).WithReplace(path, candidate).Check().Get()
		results = append(results, TryResult{Package: p, Err: err})
	}
	return results, nil
}

// RequirementGraph returns, for the module at moduleDir and every module
// its manifests reach, the require directives of each — the edges of the
// module graph `oak mod graph` prints. Modules are located as a build
// locates them (replace directives, then the module cache); a module that
// cannot be located contributes no edges.
func RequirementGraph(moduleDir string) (map[string][]modules.Requirement, error) {
	root, err := filepath.Abs(moduleDir)
	if err != nil {
		return nil, err
	}
	text, err := os.ReadFile(filepath.Join(root, modules.ManifestFile))
	if err != nil {
		return nil, err
	}
	manifest, err := modules.ParseManifest(string(text))
	if err != nil {
		return nil, err
	}
	cache := os.Getenv("OAKMODCACHE")
	graph := map[string][]modules.Requirement{manifest.Path: manifest.Requires}
	queue := append([]modules.Requirement(nil), manifest.Requires...)
	for len(queue) != 0 {
		requirement := queue[0]
		queue = queue[1:]
		if _, seen := graph[requirement.Path]; seen {
			continue
		}
		dir := ""
		if replacement, replaced := manifest.Replaces[requirement.Path]; replaced {
			dir = replacement
			if !filepath.IsAbs(dir) {
				dir = filepath.Join(root, filepath.FromSlash(dir))
			}
		} else if cache != "" {
			dir = modules.CacheDir(cache, requirement.Path, requirement.Version)
		}
		graph[requirement.Path] = nil
		if dir == "" {
			continue
		}
		depText, err := os.ReadFile(filepath.Join(dir, modules.ManifestFile))
		if err != nil {
			continue
		}
		dep, err := modules.ParseManifest(string(depText))
		if err != nil {
			continue
		}
		graph[requirement.Path] = dep.Requires
		queue = append(queue, dep.Requires...)
	}
	return graph, nil
}
