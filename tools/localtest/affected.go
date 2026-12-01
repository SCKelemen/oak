package main

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
)

// affected is the outcome of --changed: per import path, nil for every test
// of the package or the set of selected test names.
type affected struct {
	tests map[string]map[string]bool
	lean  bool
	// oak lists example directories to run with `oak test`: they import a
	// changed library package and no Go test names them.
	oak   []string
	notes []string
}

func (a *affected) all(path string) { a.tests[path] = nil }

func (a *affected) add(path string, names []string) {
	if set, ok := a.tests[path]; ok && set == nil {
		return
	}
	if a.tests[path] == nil {
		a.tests[path] = map[string]bool{}
	}
	for _, name := range names {
		a.tests[path][name] = true
	}
}

// changedFiles lists the files that differ from the merge base with base,
// committed or not, and the untracked ones, relative to root.
func changedFiles(root, base string) ([]string, error) {
	mergeBase, err := output(root, "git", "merge-base", "HEAD", base)
	if err != nil {
		return nil, err
	}
	diff, err := output(root, "git", "diff", "--name-only", strings.TrimSpace(mergeBase))
	if err != nil {
		return nil, err
	}
	untracked, err := output(root, "git", "ls-files", "--others", "--exclude-standard")
	if err != nil {
		return nil, err
	}
	seen := map[string]bool{}
	var files []string
	for _, name := range strings.Fields(diff + "\n" + untracked) {
		if !seen[name] {
			seen[name] = true
			files = append(files, name)
		}
	}
	sort.Strings(files)
	return files, nil
}

// selectAffected maps changed files to tests. The rules, from sound to
// heuristic:
//
//  1. A non-test Go file, or a file a package embeds, changes that package:
//     every test of every package that depends on it runs.
//  2. A Go test file selects the tests it declares and every test that
//     reaches one of its declarations through the package's test files.
//  3. A stdlib .oak file of a library-only package (one the flat prelude does
//     not include) selects the tests whose source names that package, or a
//     package or example directory that imports it. This one is a heuristic:
//     it reads test source, not what a test executes.
//  4. Any other file selects the tests whose source names its path or one of
//     its parent directories. A file nothing names is reported.
func selectAffected(root string, packages []*goPackage, files []string) (*affected, error) {
	plan := &affected{tests: map[string]map[string]bool{}}
	byDir := map[string]*goPackage{}
	byPath := map[string]*goPackage{}
	embeddedBy := map[string]*goPackage{}
	for _, p := range packages {
		byDir[p.Dir] = p
		byPath[p.ImportPath] = p
		for _, name := range p.EmbedFiles {
			embeddedBy[filepath.Join(p.Dir, name)] = p
		}
	}
	library, libraryErr := readStdlibLayout(root)

	changedPackages := map[string]bool{}
	testFiles := map[*goPackage][]string{}
	var needles []string
	oakImporter := map[string]bool{}
	for _, file := range files {
		abs := filepath.Join(root, file)
		dir := filepath.Dir(abs)
		switch {
		case strings.HasSuffix(file, "_test.go") && byDir[dir] != nil:
			testFiles[byDir[dir]] = append(testFiles[byDir[dir]], abs)
		case strings.HasSuffix(file, ".go") && byDir[dir] != nil:
			changedPackages[byDir[dir].ImportPath] = true
		case strings.HasPrefix(file, "stdlib/") && strings.HasSuffix(file, ".oak") && libraryErr == nil && library.libraryOnly(file):
			names := library.dependents(root, file)
			if len(names) > 0 && names[len(names)-1] == "std" && byDir[filepath.Join(root, "stdlib")] != nil {
				// A package of the flat prelude imports it, so every
				// program does: no narrowing is possible.
				changedPackages[byDir[filepath.Join(root, "stdlib")].ImportPath] = true
				continue
			}
			plan.notes = append(plan.notes, fmt.Sprintf("%s: library packages %s (heuristic: tests that name them)", file, strings.Join(names, ", ")))
			for _, name := range names {
				needles = append(needles, `import("`+name+`")`, "="+name)
			}
			for _, dir := range library.importers(root, names) {
				needles = append(needles, dir)
				// Benchmark programs are built by their drivers, not by
				// `oak test`; only example packages hold Oak tests.
				oakImporter[dir] = strings.HasPrefix(dir, "examples/")
			}
		case embeddedBy[abs] != nil:
			changedPackages[embeddedBy[abs].ImportPath] = true
			if strings.HasSuffix(file, ".lean") {
				plan.lean = true
			}
		case strings.HasSuffix(file, ".lean"):
			plan.lean = true
		default:
			if _, err := os.Stat(abs); err != nil {
				plan.notes = append(plan.notes, file+": deleted; tests that named it are not selected")
				continue
			}
			needles = append(needles, pathNeedles(file)...)
		}
	}

	// Rule 1: reverse dependencies, test imports included.
	for _, p := range packages {
		if !p.hasTests() {
			continue
		}
		reached := map[string]bool{p.ImportPath: true}
		for _, dep := range p.Deps {
			reached[dep] = true
		}
		for _, imported := range append(append([]string{}, p.TestImports...), p.XTestImports...) {
			reached[imported] = true
			if q := byPath[imported]; q != nil {
				for _, dep := range q.Deps {
					reached[dep] = true
				}
			}
		}
		for path := range changedPackages {
			if reached[path] {
				plan.all(p.ImportPath)
				break
			}
		}
	}
	if len(changedPackages) > 0 {
		plan.notes = append(plan.notes, fmt.Sprintf("changed Go packages: %s (every dependent test runs)", strings.Join(sortedKeys(changedPackages), ", ")))
	}

	// Rules 2 to 4 read the test sources.
	matched := map[string]bool{}
	for _, p := range packages {
		if !p.hasTests() {
			continue
		}
		if set, ok := plan.tests[p.ImportPath]; ok && set == nil {
			for _, n := range needles {
				matched[n] = true // a full package run covers whatever names it
			}
			continue
		}
		source, err := parseTestFiles(p)
		if err != nil {
			return nil, err
		}
		everything, names := source.reach(testFiles[p], needles, matched)
		if everything {
			plan.all(p.ImportPath)
		} else if len(names) > 0 {
			plan.add(p.ImportPath, names)
		}
	}
	for _, n := range needles {
		if matched[n] || strings.HasPrefix(n, "=") || strings.HasPrefix(n, "import(") {
			continue
		}
		if _, err := os.Stat(filepath.Join(root, n, "oak.mod")); err == nil && oakImporter[n] {
			plan.oak = append(plan.oak, n)
			plan.notes = append(plan.notes, n+": no Go test names it; running `oak test` there (`oak vet` if it holds no Oak tests)")
			continue
		}
		plan.notes = append(plan.notes, "no test names "+n)
	}
	return plan, nil
}

// pathNeedles are the strings a test names a file by: its path and each
// parent directory of at least two components. A top-level directory
// ("docs", "tools") is named by too many unrelated tests to select on.
func pathNeedles(file string) []string {
	needles := []string{file}
	for dir := filepath.Dir(file); strings.Contains(dir, "/"); dir = filepath.Dir(dir) {
		needles = append(needles, dir)
	}
	return needles
}

// testSource is the declarations of a package's test files: what each
// top-level declaration names and which strings it holds.
type testSource struct {
	decls []*testDecl
}

type testDecl struct {
	names    []string
	file     string
	uses     map[string]bool
	literals []string
	isTest   bool
}

func parseTestFiles(p *goPackage) (*testSource, error) {
	source := &testSource{}
	fset := token.NewFileSet()
	for _, name := range append(append([]string{}, p.TestGoFiles...), p.XTestGoFiles...) {
		path := filepath.Join(p.Dir, name)
		file, err := parser.ParseFile(fset, path, nil, parser.SkipObjectResolution)
		if err != nil {
			return nil, err
		}
		for _, d := range file.Decls {
			decl := &testDecl{file: path, uses: map[string]bool{}}
			switch d := d.(type) {
			case *ast.FuncDecl:
				decl.names = []string{d.Name.Name}
				decl.isTest = d.Recv == nil && isTestName(d.Name.Name)
				if d.Recv != nil {
					// A reached method reaches its receiver type: whatever
					// uses the type may call the method.
					decl.names = nil
					for _, field := range d.Recv.List {
						ast.Inspect(field.Type, func(n ast.Node) bool {
							if id, ok := n.(*ast.Ident); ok {
								decl.names = append(decl.names, id.Name)
							}
							return true
						})
					}
				}
			case *ast.GenDecl:
				for _, spec := range d.Specs {
					switch spec := spec.(type) {
					case *ast.ValueSpec:
						for _, id := range spec.Names {
							decl.names = append(decl.names, id.Name)
						}
					case *ast.TypeSpec:
						decl.names = append(decl.names, spec.Name.Name)
					}
				}
			}
			ast.Inspect(d, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.Ident:
					decl.uses[n.Name] = true
				case *ast.BasicLit:
					if n.Kind == token.STRING {
						if text, err := strconv.Unquote(n.Value); err == nil {
							decl.literals = append(decl.literals, text)
						}
					}
				}
				return true
			})
			source.decls = append(source.decls, decl)
		}
	}
	return source, nil
}

func isTestName(name string) bool {
	return strings.HasPrefix(name, "Test") || strings.HasPrefix(name, "Example") || strings.HasPrefix(name, "Fuzz")
}

// reach returns the tests that a changed test file or a needle reaches:
// declarations of the changed files and declarations holding a needle are
// the seeds, and a declaration that uses a reached name is reached. A
// changed TestMain or init reaches every test.
func (s *testSource) reach(changed, needles []string, matched map[string]bool) (everything bool, tests []string) {
	changedFile := map[string]bool{}
	for _, file := range changed {
		changedFile[file] = true
	}
	reached := map[*testDecl]bool{}
	names := map[string]bool{}
	mark := func(d *testDecl) {
		reached[d] = true
		for _, name := range d.names {
			names[name] = true
			if name == "TestMain" || name == "init" {
				everything = true
			}
		}
	}
	for _, d := range s.decls {
		if changedFile[d.file] {
			mark(d)
			continue
		}
		for _, needle := range needles {
			if d.holds(needle) {
				matched[needle] = true
				mark(d)
			}
		}
	}
	for grew := true; grew; {
		grew = false
		for _, d := range s.decls {
			if reached[d] {
				continue
			}
			for name := range d.uses {
				if names[name] {
					mark(d)
					grew = true
					break
				}
			}
		}
	}
	for _, d := range s.decls {
		if reached[d] && d.isTest {
			tests = append(tests, d.names[0])
		}
	}
	sort.Strings(tests)
	return everything, tests
}

// holds reports whether a string of the declaration names the needle. A
// needle "=x" matches a literal that is exactly x (a package name in a
// table); "import(...)" matches anywhere; a path matches as a whole path
// component sequence.
func (d *testDecl) holds(needle string) bool {
	for _, text := range d.literals {
		switch {
		case strings.HasPrefix(needle, "="):
			if text == needle[1:] {
				return true
			}
		case strings.HasPrefix(needle, "import("):
			if strings.Contains(text, needle) {
				return true
			}
		default:
			if containsPath(text, needle) {
				return true
			}
		}
	}
	return false
}

// containsPath reports whether text holds needle as whole path components:
// "examples/crdt" is in "examples/crdt/main.oak" and not in "examples/crdt2".
func containsPath(text, needle string) bool {
	for from := 0; from < len(text); {
		at := strings.Index(text[from:], needle)
		if at < 0 {
			return false
		}
		at += from
		end := at + len(needle)
		before := at == 0 || !isPathByte(text[at-1]) || text[at-1] == '/'
		after := end == len(text) || !isPathByte(text[end]) || text[end] == '/'
		if before && after {
			return true
		}
		from = at + 1
	}
	return false
}

func isPathByte(b byte) bool {
	return b == '_' || b == '-' || b == '/' || b == '.' || b >= '0' && b <= '9' || b >= 'a' && b <= 'z' || b >= 'A' && b <= 'Z'
}

// stdlibLayout is read from stdlib/source.go: which embedded .oak files make
// up each library package, and which files the flat prelude and the other
// exported sources include (exported variables and functions, followed
// through the unexported variables and functions they name).
type stdlibLayout struct {
	packages map[string]map[string]bool // package name -> files
	flat     map[string]bool            // files reachable outside Packages
}

var importClause = regexp.MustCompile(`import\("([^"]+)"\)`)

func readStdlibLayout(root string) (*stdlibLayout, error) {
	path := filepath.Join(root, "stdlib", "source.go")
	file, err := parser.ParseFile(token.NewFileSet(), path, nil, parser.ParseComments|parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	embeds := map[string]string{}    // variable -> embedded file
	uses := map[string][]string{}    // variable -> variables its initializer names
	entries := map[string][]string{} // Packages key -> variables
	var exported []string
	for _, d := range file.Decls {
		// A function is a node too: the flat prelude is assembled inside
		// FlatSource, which calls unexported helpers that name sources.
		if fn, ok := d.(*ast.FuncDecl); ok && fn.Recv == nil && fn.Body != nil {
			uses[fn.Name.Name] = identifiers(fn.Body)
			if fn.Name.IsExported() {
				exported = append(exported, fn.Name.Name)
			}
			continue
		}
		gen, ok := d.(*ast.GenDecl)
		if !ok || gen.Tok != token.VAR {
			continue
		}
		for _, spec := range gen.Specs {
			value := spec.(*ast.ValueSpec)
			for i, id := range value.Names {
				for _, group := range []*ast.CommentGroup{gen.Doc, value.Doc} {
					if group == nil {
						continue
					}
					for _, c := range group.List {
						if rest, ok := strings.CutPrefix(c.Text, "//go:embed "); ok {
							embeds[id.Name] = filepath.ToSlash(filepath.Join("stdlib", strings.TrimSpace(rest)))
						}
					}
				}
				if i >= len(value.Values) {
					continue
				}
				if id.Name == "Packages" {
					lit, ok := value.Values[i].(*ast.CompositeLit)
					if !ok {
						return nil, fmt.Errorf("%s: Packages is not a map literal", path)
					}
					for _, element := range lit.Elts {
						pair := element.(*ast.KeyValueExpr)
						key, err := strconv.Unquote(pair.Key.(*ast.BasicLit).Value)
						if err != nil {
							return nil, err
						}
						entries[key] = identifiers(pair.Value)
					}
					continue
				}
				uses[id.Name] = identifiers(value.Values[i])
				if id.IsExported() {
					exported = append(exported, id.Name)
				}
			}
		}
	}
	if len(entries) == 0 || len(embeds) == 0 {
		return nil, fmt.Errorf("%s: no Packages entries or embedded files found", path)
	}
	var files func(name string, into map[string]bool, seen map[string]bool)
	files = func(name string, into map[string]bool, seen map[string]bool) {
		if seen[name] {
			return
		}
		seen[name] = true
		if file, ok := embeds[name]; ok {
			into[file] = true
		}
		for _, used := range uses[name] {
			files(used, into, seen)
		}
	}
	layout := &stdlibLayout{packages: map[string]map[string]bool{}, flat: map[string]bool{}}
	for key, variables := range entries {
		layout.packages[key] = map[string]bool{}
		for _, v := range variables {
			files(v, layout.packages[key], map[string]bool{})
		}
	}
	for _, name := range exported {
		files(name, layout.flat, map[string]bool{})
	}
	return layout, nil
}

func identifiers(e ast.Node) []string {
	var names []string
	ast.Inspect(e, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			names = append(names, id.Name)
		}
		return true
	})
	return names
}

// owners are the library packages a file belongs to.
func (l *stdlibLayout) owners(file string) []string {
	var names []string
	for name, files := range l.packages {
		if files[file] {
			names = append(names, name)
		}
	}
	sort.Strings(names)
	return names
}

// libraryOnly holds for a file that belongs to a library package and that no
// flat source includes, and whose dependents are library-only as well.
func (l *stdlibLayout) libraryOnly(file string) bool {
	return len(l.owners(file)) > 0 && !l.flat[file]
}

// dependents are the owners of file and every library package that imports
// one of them, transitively. A dependent in the flat prelude cannot be
// narrowed; libraryOnly's caller treats that through the returned name
// "std", which every program imports.
func (l *stdlibLayout) dependents(root, file string) []string {
	reached := map[string]bool{}
	for _, name := range l.owners(file) {
		reached[name] = true
	}
	for grew := true; grew; {
		grew = false
		for name, files := range l.packages {
			if reached[name] {
				continue
			}
			for member := range files {
				text, err := os.ReadFile(filepath.Join(root, member))
				if err != nil {
					continue
				}
				for _, m := range importClause.FindAllStringSubmatch(string(text), -1) {
					if reached[m[1]] {
						reached[name] = true
						grew = true
						if l.flat[member] {
							reached["std"] = true
						}
					}
				}
			}
		}
	}
	names := sortedKeys(reached)
	if reached["std"] { // keep the marker last for the caller
		names = append(slicesDelete(names, "std"), "std")
	}
	return names
}

func slicesDelete(names []string, drop string) []string {
	kept := names[:0]
	for _, name := range names {
		if name != drop {
			kept = append(kept, name)
		}
	}
	return kept
}

// importers are the directories outside stdlib (examples, benchmarks, lib)
// holding an .oak file that imports one of names; a test that names such a
// directory exercises the package.
func (l *stdlibLayout) importers(root string, names []string) []string {
	wanted := map[string]bool{}
	for _, name := range names {
		wanted[name] = true
	}
	dirs := map[string]bool{}
	for _, top := range []string{"examples", "benchmarks", "lib"} {
		filepath.WalkDir(filepath.Join(root, top), func(path string, entry os.DirEntry, err error) error {
			if err != nil || entry.IsDir() || !strings.HasSuffix(path, ".oak") {
				return nil
			}
			text, err := os.ReadFile(path)
			if err != nil {
				return nil
			}
			for _, m := range importClause.FindAllStringSubmatch(string(text), -1) {
				if wanted[m[1]] {
					rel, _ := filepath.Rel(root, filepath.Dir(path))
					dirs[filepath.ToSlash(rel)] = true
				}
			}
			return nil
		})
	}
	return sortedKeys(dirs)
}

func sortedKeys(set map[string]bool) []string {
	keys := make([]string, 0, len(set))
	for key := range set {
		keys = append(keys, key)
	}
	sort.Strings(keys)
	return keys
}
