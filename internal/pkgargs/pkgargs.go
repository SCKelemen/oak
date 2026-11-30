// Package pkgargs resolves the package arguments of the oak command
// (docs/spec/115-tooling.md section 1): a directory, a single .oak file, or
// a pattern — `./...` and `dir/...` expand to the packages under a
// directory.
package pkgargs

import (
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/modules"
)

// IsPattern reports whether an argument is a package pattern (`./...`,
// `dir/...`).
func IsPattern(arg string) bool {
	return arg == "..." || strings.HasSuffix(arg, "/...")
}

// Expand turns arguments into package directories: a plain argument stands
// for itself; `dir/...` expands to every package directory under dir — the
// module's packages when an oak.mod is above dir, otherwise every directory
// under dir holding .oak files (hidden, vendor, and testdata directories
// excluded). An empty list means ".".
func Expand(args []string) ([]string, error) {
	if len(args) == 0 {
		return []string{"."}, nil
	}
	var out []string
	seen := map[string]bool{}
	add := func(dir string) {
		clean := filepath.Clean(dir)
		if !seen[clean] {
			seen[clean] = true
			out = append(out, clean)
		}
	}
	for _, arg := range args {
		if !IsPattern(arg) {
			add(arg)
			continue
		}
		root := strings.TrimSuffix(arg, "...")
		root = strings.TrimSuffix(root, "/")
		if root == "" || root == "." {
			root = "."
		}
		dirs, err := packagesUnder(root)
		if err != nil {
			return nil, err
		}
		if len(dirs) == 0 {
			return nil, fmt.Errorf("%s: no packages under %s", arg, root)
		}
		for _, dir := range dirs {
			add(dir)
		}
	}
	return out, nil
}

// Patterned reports which of the directories Expand returns for args only
// a pattern names: those in the expansion of a pattern argument that no
// plain argument names as well. `oak build` links the packages its
// arguments name and checks, without linking, a package without `main`
// that it reached through a pattern alone (docs/spec/115-tooling.md
// section 1, "Package patterns"). The keys are spelled as Expand spells
// them.
func Patterned(args []string) (map[string]bool, error) {
	only := map[string]bool{}
	for _, arg := range args {
		if !IsPattern(arg) {
			continue
		}
		dirs, err := Expand([]string{arg})
		if err != nil {
			return nil, err
		}
		for _, dir := range dirs {
			only[dir] = true
		}
	}
	for _, arg := range args {
		if !IsPattern(arg) {
			delete(only, filepath.Clean(arg))
		}
	}
	return only, nil
}

// packagesUnder lists package directories below root, in sorted order.
func packagesUnder(root string) ([]string, error) {
	abs, err := filepath.Abs(root)
	if err != nil {
		return nil, err
	}
	if moduleDir := EnclosingModule(abs); moduleDir != "" {
		_, packages, err := compiler.ModulePackages(moduleDir)
		if err != nil {
			return nil, err
		}
		var dirs []string
		for _, dir := range packages {
			if dir == abs || strings.HasPrefix(dir, abs+string(filepath.Separator)) {
				dirs = append(dirs, relativeOrAbs(dir))
			}
		}
		sort.Strings(dirs)
		return dirs, nil
	}
	var dirs []string
	err = filepath.WalkDir(abs, func(path string, entry fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if entry.IsDir() {
			name := entry.Name()
			if path != abs && (strings.HasPrefix(name, ".") || name == modules.VendorDir || name == "testdata") {
				return filepath.SkipDir
			}
			return nil
		}
		if strings.HasSuffix(entry.Name(), ".oak") && !strings.HasSuffix(entry.Name(), "_test.oak") {
			dir := filepath.Dir(path)
			if len(dirs) == 0 || dirs[len(dirs)-1] != dir {
				dirs = append(dirs, dir)
			}
		}
		return nil
	})
	if err != nil {
		return nil, err
	}
	for i, dir := range dirs {
		dirs[i] = relativeOrAbs(dir)
	}
	sort.Strings(dirs)
	return dirs, nil
}

// EnclosingModule walks up from dir to the nearest oak.mod, or "".
func EnclosingModule(dir string) string {
	for {
		if info, err := os.Stat(filepath.Join(dir, modules.ManifestFile)); err == nil && !info.IsDir() {
			return dir
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return ""
		}
		dir = parent
	}
}

// relativeOrAbs renders a directory relative to the working directory when
// that is shorter and does not leave it.
func relativeOrAbs(dir string) string {
	wd, err := os.Getwd()
	if err != nil {
		return dir
	}
	rel, err := filepath.Rel(wd, dir)
	if err != nil || strings.HasPrefix(rel, "..") {
		return dir
	}
	if rel == "." {
		return "."
	}
	return "./" + rel
}

// Compilation builds a Compilation for a package directory or a single
// source file. A file whose only imports are the bootstrap modules
// (import(std), import(testing)) compiles alone. A file that imports a
// package by path, such as import("host"), compiles as a one-file root
// package: its imports resolve through the module enclosing its directory
// and the standard library, as a package directory's would, and sibling
// files are not part of it. Either way the file is under the import rules
// of a file (docs/spec/83-modules.md section 3, compiler/import_rules.go):
// the in-memory route is the REPL's too, and a file asks for neither of
// the things a session asks of it.
func Compilation(target string) (compiler.Compilation, error) {
	info, err := os.Stat(target)
	if err != nil {
		return compiler.Compilation{}, err
	}
	if info.IsDir() {
		return compiler.New().WithPackageDir(target), nil
	}
	source, err := os.ReadFile(target)
	if err != nil {
		return compiler.Compilation{}, err
	}
	single := compiler.New().WithSource(target, string(source))
	if !importsPackages(single) {
		return single, nil
	}
	// The one file of the package is named as the command was given it,
	// the name the single-source path gives it too, so that a diagnostic
	// spells a single file one way whichever path compiles it
	// (docs/spec/15-diagnostics.md section 2).
	return compiler.New().WithSessionSources(filepath.Dir(target), map[string]string{
		target: string(source),
	}), nil
}

// importsPackages reports whether a single-file compilation imports
// anything beyond the bootstrap modules. A file that does not parse reports
// false, so the error comes from the ordinary single-file path.
func importsPackages(single compiler.Compilation) bool {
	tree, err := single.Parse().Get()
	if err != nil {
		return false
	}
	for _, stmt := range tree.Root.Statements {
		imp, ok := stmt.(*ast.ImportStatement)
		if !ok {
			continue
		}
		if imp.Alias != nil || imp.Path == nil || (imp.Path.Value != "std" && imp.Path.Value != "testing") {
			return true
		}
	}
	return false
}
