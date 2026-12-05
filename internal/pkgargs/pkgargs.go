// Package pkgargs resolves the package arguments of the oak command
// (docs/spec/115-tooling.md section 1): a directory, a single .oak file, or
// a pattern — `./...` and `dir/...` expand to the packages under a
// directory.
package pkgargs

import (
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"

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

// GenericLeftOut is the line with which a command says that it leaves a
// generic package out of the roots it builds (docs/spec/115-tooling.md
// section 1, "Generic packages"): the command's name, the package's import
// path, and its directory as a command names one, relative to the working
// directory when it lies in it. A generic package is a template
// (docs/spec/83-modules.md section 6.7) and cannot be the root of a build
// (OAK-M0305), so a command that builds each package of a module as a root
// would otherwise refuse the module for holding one.
func GenericLeftOut(command, importPath, dir string) string {
	return fmt.Sprintf("%s: %s (%s) is a generic package and is left out: it is built where a package imports it with arguments (docs/spec/83-modules.md section 6.7)",
		command, importPath, filepath.Clean(relativeOrAbs(dir)))
}

// SayGenericLeftOut writes the line of GenericLeftOut for each of the
// generic packages, import path to directory, in the order of their paths.
func SayGenericLeftOut(stderr io.Writer, command string, generic map[string]string) {
	paths := make([]string, 0, len(generic))
	for path := range generic {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	for _, path := range paths {
		fmt.Fprintln(stderr, GenericLeftOut(command, path, generic[path]))
	}
}

// PatternedGeneric reports which of the directories that only a pattern
// names (Patterned) hold a generic package of the module they are in, each
// with the package's import path. `oak vet` leaves these out of what it
// checks. `oak build` does not ask: the expansion of a pattern is the same
// for both, and a build refuses the package as a root (OAK-M0305). A
// directory an argument names itself is not in the answer, nor is one
// outside a module, where no package can import it.
func PatternedGeneric(args []string) (map[string]string, error) {
	only, err := Patterned(args)
	if err != nil {
		return nil, err
	}
	out := map[string]string{}
	modulesSeen := map[string]map[string]string{}
	for dir := range only {
		abs, err := filepath.Abs(dir)
		if err != nil {
			continue
		}
		moduleDir := EnclosingModule(abs)
		if moduleDir == "" {
			continue
		}
		byDir, seen := modulesSeen[moduleDir]
		if !seen {
			byDir = map[string]string{}
			// A module that cannot be read has no generic packages to
			// leave out: the check of each of its packages says why.
			if _, packages, err := compiler.ModulePackages(moduleDir); err == nil {
				for path, packageDir := range compiler.GenericPackages(packages) {
					byDir[packageDir] = path
				}
			}
			modulesSeen[moduleDir] = byDir
		}
		if path, generic := byDir[abs]; generic {
			out[dir] = path
		}
	}
	return out, nil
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
// source file. A file given alone is the root package of one file
// (docs/spec/83-modules.md section 2), and it is loaded as its directory
// is loaded, with that one file for its sources
// (compiler.Compilation.WithFile): one loader holds a file and a directory
// to the same rules, so the two have one answer. Sibling files are not
// part of it.
//
// This is the one place a command turns a file it was given into a
// compilation. A file used to take one of two ways from here, chosen by
// what it imports, and neither was the directory's: see WithFile.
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
	// The one file of the package is named as the command was given it, so
	// that a diagnostic spells a single file one way
	// (docs/spec/15-diagnostics.md section 2).
	return compiler.New().WithFile(target, string(source)), nil
}

// GeneratedFile builds a Compilation for a file oak itself wrote and builds
// with `oak build --generated`, such as the witness driver of the prover's
// shell (compiler.Compilation.WithGeneratedSource). Such a file is no
// package of a program: it is one text, compiled as a bare source, which
// loads no package. Its identifiers may contain the reserved sequence that
// joins a package to a member in the names the compiler makes
// (docs/spec/83-modules.md section 7), and beside a loaded package one of
// them could be the name of that package's member: under the loader the
// witness driver's `utf8__valid` was the standard library's `utf8.valid`,
// declared twice.
func GeneratedFile(target string) (compiler.Compilation, error) {
	source, err := os.ReadFile(target)
	if err != nil {
		return compiler.Compilation{}, err
	}
	return compiler.New().WithSource(target, string(source)).WithGeneratedSource(), nil
}
