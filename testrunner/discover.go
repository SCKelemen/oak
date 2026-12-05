// Package testrunner implements the host side of oak test. Test bodies always
// pass through Compilation.EmitC and execute as native, isolated processes.
package testrunner

import (
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/target"
)

type Test struct {
	Generator string `json:"generator,omitempty"`
	Name      string `json:"name"`
	File      string `json:"file"`
	Line      int    `json:"line"`
	Kind      string `json:"kind"`
	// Threads, Setup and Check describe a concurrent test (Kind
	// "concurrent"): its thread count and whether it has those clauses.
	Threads int  `json:"threads,omitempty"`
	Setup   bool `json:"setup,omitempty"`
	Check   bool `json:"check,omitempty"`
}

type Package struct {
	Dir string
	// Name is the package clause of a module package (docs/spec/83-modules.md);
	// empty for a bootstrap package assembled by concatenation.
	Name   string
	Module bool
	Source string
	// Profile is the discipline profile the test build is judged under
	// ("" or "default", or "strict"; docs/spec/85-discipline.md section 1).
	Profile string
	// Target is the build target of the test binary (`oak test --target`,
	// docs/spec/90-backend.md section 2a); the zero value is the host. A
	// foreign target is built through its cross toolchain and not run.
	Target target.Target
	// CPU is the processor of the test build (`oak test --cpu`): the asm
	// lane reads its extensions as `oak build --cpu` does.
	CPU      string
	Tests    []Test
	Registry []Test
	// Schema decodes semantic trace events for people and tools; nil when the
	// directory has no oak-trace.json.
	Schema *TraceSchema
	// TestFiles names the package's *_test.oak files, in name order.
	TestFiles []string
	// Theorems are the `theorem` declarations of the test files, by name
	// (Kind "theorem"). `oak test` lists and counts them and runs none:
	// `oak prove` discharges them (docs/spec/110-testing.md, "Theorems in
	// test files").
	Theorems []Test
	// NestedTheorems are the theorems that the nested modules of the test
	// files declare (Kind "theorem"), each named through its modules
	// (`inner.holds`). `oak test` lists and counts them with Theorems
	// (docs/spec/110-testing.md, "What a run does not register"); they are
	// kept apart because `oak prove` reads Theorems by name. Discover fills
	// them.
	NestedTheorems []Test
	// NotRun are the declarations of the package's files that read as a
	// test and that Discover does not register, by file and position. A
	// run names each in a line of its own.
	NotRun []NotRun
	// clauseErr is the package-clause rule the directory breaks, if any;
	// tests are the parsed test files, which Discover registers tests from;
	// plain are the package's other files, which Discover searches for
	// declarations that read as a test.
	clauseErr error
	tests     []testFile
	plain     []plainFile
}

// testFile is one *_test.oak file as Load parsed it.
type testFile struct {
	name string
	tree *compiler.SyntaxTree
}

// plainFile is one .oak file of the package that is no test file, as Load
// read it.
type plainFile struct {
	name string
	text string
}

// Compilation is the package as `oak test` compiles it, before a run's own
// configuration (profile, target, simulation bindings; packageCompilation):
// a module package through the module loader with the root package's test
// files, a bootstrap package as its concatenated source. `oak prove` checks
// this same program, so a theorem in a test file is discharged with the
// names the test build gives it (docs/spec/125-verification.md section 4.2).
// A directory that breaks the package-clause rule has no test build.
func (p Package) Compilation() (compiler.Compilation, error) {
	if p.clauseErr != nil {
		return compiler.Compilation{}, p.clauseErr
	}
	return p.compilation(), nil
}

// compilation is Compilation for a package Discover has accepted.
func (p Package) compilation() compiler.Compilation {
	if p.Module {
		// Module packages resolve imports through the enclosing oak.mod; the
		// root package's *_test.oak files join it only in this test build.
		return compiler.New().WithPackageDir(p.Dir).WithTestFiles(true)
	}
	// The source is the package's files joined in name order: an import of
	// a later file follows the declarations of an earlier one, which the
	// placement rule of a single file would refuse
	// (compiler.Compilation.WithJoinedFiles).
	return compiler.New().WithSource(filepath.Join(p.Dir, "<oak-test-package>"), p.Source).WithJoinedFiles()
}

// symbol is the C name the generated translation unit gives a top-level
// function of the root package: root declarations keep their source names
// whatever the package clause says (docs/spec/83-modules.md section 7,
// compiler/modules.go merge); only imported packages are renamed. The
// name is the backend's to spell (docs/spec/90-backend.md, "C identifier
// mangling"), so the harness asks it: `oak_<name>` for a name of ASCII
// that the generated C does not use itself.
func (p Package) symbol(name string) string {
	return codegen.CFunctionName("", name)
}

// packageClause returns the package name declared by the first statement of
// an Oak source file, or "" when the file has no package clause.
func packageClause(source string) string {
	for _, line := range strings.Split(source, "\n") {
		trimmed := strings.TrimSpace(line)
		if trimmed == "" || strings.HasPrefix(trimmed, "//") {
			continue
		}
		if name, ok := strings.CutPrefix(trimmed, "package "); ok {
			return strings.TrimSpace(name)
		}
		return ""
	}
	return ""
}

var cIdentifier = regexp.MustCompile(`^[A-Za-z_][A-Za-z_0-9]*$`)

// Load reads the package directory dir as `oak test` compiles it
// (docs/spec/110-testing.md, "Entry points and discovery"): every immediate
// .oak file, the *_test.oak files included. Files that open with a package
// clause make a module package, which the compiler's loader assembles;
// otherwise the files are concatenated in name order. Load parses the test
// files and records the theorems they declare; Discover registers the
// tests. `oak prove` loads a directory that has test files through it, so
// both commands compile one program (Package.Compilation).
func Load(dir string) (Package, error) {
	pkg := Package{Dir: dir}
	entries, err := os.ReadDir(dir)
	if err != nil {
		return Package{}, err
	}
	var src strings.Builder
	clauses := 0
	files := 0
	for _, entry := range entries {
		if entry.IsDir() || !strings.HasSuffix(entry.Name(), ".oak") || strings.HasPrefix(entry.Name(), ".") {
			continue
		}
		path := filepath.Join(dir, entry.Name())
		data, err := os.ReadFile(path)
		if err != nil {
			return Package{}, err
		}
		// A directory whose files open with package clauses is a module
		// package: the compiler's loader assembles it, not concatenation.
		files++
		if name := packageClause(string(data)); name != "" {
			if clauses != 0 && name != pkg.Name {
				if pkg.clauseErr == nil {
					pkg.clauseErr = fmt.Errorf("%s: package clause %q disagrees with %q", path, name, pkg.Name)
				}
			} else {
				pkg.Name = name
			}
			pkg.Module = true
			clauses++
		}
		// Newlines prevent final comments/layout blocks from eating the next file.
		fmt.Fprintf(&src, "\n// oak test source: %s\n%s\n", entry.Name(), data)
		if !strings.HasSuffix(entry.Name(), "_test.oak") {
			pkg.plain = append(pkg.plain, plainFile{name: entry.Name(), text: string(data)})
			continue
		}
		tree, err := compiler.New().WithSource(path, string(data)).Parse().Get()
		if err != nil {
			return Package{}, fmt.Errorf("%s: %w", path, err)
		}
		pkg.TestFiles = append(pkg.TestFiles, entry.Name())
		pkg.tests = append(pkg.tests, testFile{name: entry.Name(), tree: tree})
		for _, stmt := range tree.Root.Statements {
			// A theorem is listed and counted, never run: `oak prove`
			// discharges it (docs/spec/110-testing.md, "Theorems in test
			// files").
			if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Theorem && fn.Name != nil {
				pkg.Theorems = append(pkg.Theorems, Test{Name: fn.Name.Value, File: entry.Name(), Line: fn.Token.Line, Kind: "theorem"})
			}
		}
	}
	if pkg.clauseErr == nil && clauses != 0 && clauses != files {
		pkg.clauseErr = fmt.Errorf("%s: every file of a module package must begin with the same package clause", dir)
	}
	pkg.Source = src.String()
	sort.SliceStable(pkg.Theorems, func(i, j int) bool { return pkg.Theorems[i].Name < pkg.Theorems[j].Name })
	return pkg, nil
}

// Discover loads each selected package once. A *_test.oak path selects
// declarations from that file while all siblings still supply code and generators.
// Recursive discovery excludes hidden directories, vendor and testdata. A
// package is returned when its test files register a test or declare a
// theorem, or when one of its files holds a declaration that reads as a
// test and is not registered (Package.NotRun).
func Discover(paths []string) ([]Package, error) {
	if len(paths) == 0 {
		paths = []string{"."}
	}
	// A nil selection runs the entire directory and takes precedence over files.
	dirs := map[string]map[string]bool{}
	for _, path := range paths {
		recursive := path == "..." || strings.HasSuffix(path, string(filepath.Separator)+"...")
		if recursive {
			root := strings.TrimSuffix(path, "...")
			if root == "" {
				root = "."
			}
			err := filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
				if err != nil {
					return err
				}
				if d.IsDir() {
					if p != root && (strings.HasPrefix(d.Name(), ".") || d.Name() == "vendor" || d.Name() == "testdata") {
						return filepath.SkipDir
					}
				} else if strings.HasSuffix(d.Name(), "_test.oak") {
					dir, err := filepath.Abs(filepath.Dir(p))
					if err != nil {
						return err
					}
					dirs[dir] = nil
				}
				return nil
			})
			if err != nil {
				return nil, err
			}
		} else {
			info, err := os.Stat(path)
			if err != nil {
				return nil, err
			}
			abs, err := filepath.Abs(path)
			if err != nil {
				return nil, err
			}
			if info.IsDir() {
				dirs[abs] = nil
				continue
			}
			dir, name := filepath.Dir(abs), filepath.Base(abs)
			if !info.Mode().IsRegular() || strings.HasPrefix(name, ".") || !strings.HasSuffix(name, "_test.oak") {
				return nil, fmt.Errorf("oak test expects a *_test.oak file, directory, or ./... pattern, got %s", path)
			}
			files, exists := dirs[dir]
			if !exists {
				files = map[string]bool{}
				dirs[dir] = files
			}
			if files != nil {
				files[name] = true
			}
		}
	}
	names := make([]string, 0, len(dirs))
	for dir := range dirs {
		names = append(names, dir)
	}
	sort.Strings(names)
	var packages []Package
	for _, dir := range names {
		pkg, err := Load(dir)
		if err != nil {
			return nil, err
		}
		schema, err := loadTraceSchema(dir)
		if err != nil {
			return nil, err
		}
		pkg.Schema = schema
		if pkg.clauseErr != nil {
			return nil, pkg.clauseErr
		}
		// A command generator with the file that declares it, for the place
		// of a refusal.
		type generator struct {
			fn   *ast.FunctionStatement
			path string
		}
		generators := map[string]generator{}
		for _, file := range pkg.tests {
			path := filepath.Join(dir, file.name)
			for _, stmt := range file.tree.Root.Statements {
				// A concurrent test (docs/spec/110-testing.md, "Concurrent
				// tests") runs on the checked interpreter, never in the
				// native harness.
				if decl, concurrent := stmt.(*ast.ConcurrentDeclaration); concurrent && decl.Name != nil {
					pkg.Tests = append(pkg.Tests, Test{Name: decl.Name.Value, File: file.name, Line: decl.Token.Line, Kind: "concurrent",
						Threads: len(decl.Threads), Setup: decl.Setup != nil, Check: decl.Check != nil})
					continue
				}
				fn, ok := stmt.(*ast.FunctionStatement)
				if !ok || fn.Name == nil {
					continue
				}
				kind := testKind(fn.Name.Value)
				if strings.HasPrefix(fn.Name.Value, "Generate") && testKind(strings.TrimPrefix(fn.Name.Value, "Generate")) != "" {
					if _, exists := generators[fn.Name.Value]; exists {
						return nil, fmt.Errorf("duplicate generator %s", fn.Name.Value)
					}
					generators[fn.Name.Value] = generator{fn: fn, path: path}
				}
				if kind == "" {
					continue
				}
				if err := validateTest(fn, kind); err != nil {
					return nil, fmt.Errorf("%s:%d: %w", path, fn.Token.Line, err)
				}
				pkg.Tests = append(pkg.Tests, Test{Name: fn.Name.Value, File: file.name, Line: fn.Token.Line, Kind: kind})
			}
		}
		sort.Slice(pkg.Tests, func(i, j int) bool { return pkg.Tests[i].Name < pkg.Tests[j].Name })
		for i := 1; i < len(pkg.Tests); i++ {
			if pkg.Tests[i-1].Name == pkg.Tests[i].Name {
				return nil, fmt.Errorf("duplicate test %s in %s", pkg.Tests[i].Name, dir)
			}
		}
		for i := range pkg.Tests {
			name := "Generate" + pkg.Tests[i].Name
			if companion, declared := generators[name]; declared {
				if pkg.Tests[i].Kind != "property" && pkg.Tests[i].Kind != "simulation" {
					return nil, fmt.Errorf("%s:%d: %s: command generators require a Property or Sim target", companion.path, companion.fn.Token.Line, name)
				}
				if err := validateTest(companion.fn, "generator"); err != nil {
					return nil, fmt.Errorf("%s:%d: %w", companion.path, companion.fn.Token.Line, err)
				}
				pkg.Tests[i].Generator = name
				delete(generators, name)
			}
		}
		if len(generators) != 0 {
			// The first by its place, so that the refusal is the same on
			// every run.
			var first generator
			for _, companion := range generators {
				if first.fn == nil || companion.path < first.path || companion.path == first.path && companion.fn.Token.Line < first.fn.Token.Line {
					first = companion
				}
			}
			return nil, fmt.Errorf("%s:%d: command generator %s has no registered target", first.path, first.fn.Token.Line, first.fn.Name.Value)
		}
		for _, test := range pkg.Tests {
			if test.Kind != "concurrent" {
				pkg.Registry = append(pkg.Registry, test)
			}
		}
		for _, test := range pkg.Tests {
			if test.Generator != "" {
				pkg.Registry = append(pkg.Registry, Test{Name: test.Generator, Kind: "generator"})
			}
		}
		pkg.findUnregistered()
		// Keep target IDs in the native dispatch table stable across selections.
		if files := dirs[dir]; files != nil {
			excluded := func(test Test) bool { return !files[test.File] }
			pkg.Tests = slices.DeleteFunc(pkg.Tests, excluded)
			pkg.Theorems = slices.DeleteFunc(pkg.Theorems, excluded)
			pkg.NestedTheorems = slices.DeleteFunc(pkg.NestedTheorems, excluded)
			pkg.NotRun = slices.DeleteFunc(pkg.NotRun, func(declaration NotRun) bool { return !files[declaration.File] })
		}
		if len(pkg.Tests) != 0 || len(pkg.Theorems) != 0 || len(pkg.NestedTheorems) != 0 || len(pkg.NotRun) != 0 {
			packages = append(packages, pkg)
		}
	}
	return packages, nil
}

// testPrefixes are the prefixes of a test's name with the kind each one
// registers (docs/spec/110-testing.md, "Entry points and discovery"). They
// are the whole list: the runner has no other kind.
var testPrefixes = []struct{ prefix, kind string }{{"Property", "property"}, {"Fuzz", "fuzz"}, {"Sim", "simulation"}, {"Table", "table"}, {"Launch", "launch"}, {"Test", "unit"}}

func testKind(name string) string {
	for _, p := range testPrefixes {
		if strings.HasPrefix(name, p.prefix) && len(name) > len(p.prefix) {
			next := name[len(p.prefix)]
			if next == '_' || next >= 'A' && next <= 'Z' {
				return p.kind
			}
		}
	}
	return ""
}

func validateTest(fn *ast.FunctionStatement, kind string) error {
	if !cIdentifier.MatchString(fn.Name.Value) || !takesSignature(fn, kind) {
		return fmt.Errorf("%s must be a non-generic %s test returning (), with %s", fn.Name.Value, kind, map[bool]string{true: "no arguments", false: "one []u8 argument"}[kind == "unit" || kind == "launch"])
	}
	return nil
}

// takesSignature reports whether fn is declared as the runner takes a test
// of the kind: no method, not generic, no extern binding, the result (),
// and no parameter for a unit or a launch target, one `[]u8` for every
// other kind and for a command generator.
func takesSignature(fn *ast.FunctionStatement, kind string) bool {
	if fn.Receiver != nil || len(fn.TypeParams) != 0 || fn.ExternSymbol != "" {
		return false
	}
	ret, ok := fn.ReturnType.(*ast.Identifier)
	if !ok || ret.Value != "()" {
		return false
	}
	if kind == "unit" || kind == "launch" {
		return len(fn.Parameters) == 0
	}
	if len(fn.Parameters) != 1 || fn.Parameters[0].Variadic {
		return false
	}
	view, ok := fn.Parameters[0].Type.(*ast.IndexExpression)
	if !ok || view.Dot {
		return false
	}
	element, eok := view.Left.(*ast.Identifier)
	marker, mok := view.Index.(*ast.Identifier)
	return eok && mok && element.Value == "u8" && marker.Value == ""
}
