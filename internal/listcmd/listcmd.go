// Package listcmd implements `oak list` (docs/spec/115-tooling.md): the
// packages of a module with their imports, or the embedded standard library
// (`oak list std`).
package listcmd

import (
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/cliapp"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/stdlib"
)

// NewCommand returns `oak list`.
func NewCommand() *clix.Command {
	cmd := clix.NewCommand("list")
	cmd.Short = "list the packages of the module (or std) with their imports"
	cmd.Usage = "oak list [--json] [--deps] [dir|pattern|std]"
	cmd.Long = "oak list std lists the packages of the standard library with their imports, from any directory; the name of one of them lists that one."
	var asJSON, deps bool
	var target string
	cmd.Flags.BoolVar(clix.BoolVarOptions{
		FlagOptions: clix.FlagOptions{Name: "json", Usage: "one JSON object per package"},
		Value:       &asJSON,
	})
	cmd.Flags.BoolVar(clix.BoolVarOptions{
		FlagOptions: clix.FlagOptions{Name: "deps", Usage: "include every package a build reaches (dependencies, standard library)"},
		Value:       &deps,
	})
	cmd.Flags.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "package", Usage: "module directory, package directory, pattern, or std", Positional: true},
		Default:     ".",
		Value:       &target,
	})
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(list(ctx.App.Out, ctx.App.Err, target, asJSON, deps))
	}
	return cmd
}

type listedPackage struct {
	Path    string   `json:"path"`
	Dir     string   `json:"dir,omitempty"`
	Module  string   `json:"module"`
	Imports []string `json:"imports"`
}

// list prints the packages of the module at target (or, with deps, every
// package the module's build reaches) with their imports; `std` lists the
// embedded standard library packages.
func list(stdout, stderr io.Writer, target string, asJSON, deps bool) int {
	if target == "std" || target == "std/..." {
		return emitListed(stdout, stderr, listStdlib(), asJSON)
	}
	if _, ok := stdlib.Packages[target]; ok {
		if info, err := os.Stat(target); err != nil || !info.IsDir() {
			return emitListed(stdout, stderr, []listedPackage{stdlibEntry(target, stdlib.Packages[target])}, asJSON)
		}
	}
	dir := strings.TrimSuffix(strings.TrimSuffix(target, "..."), "/")
	if dir == "" {
		dir = "."
	}
	if !pkgargs.IsPattern(target) {
		if info, err := os.Stat(dir); err == nil && !info.IsDir() {
			fmt.Fprintf(stderr, "oak list: %s is a file; pass a module or package directory\n", target)
			return 1
		}
	}
	var only map[string]bool
	if pkgargs.IsPattern(target) {
		targets, err := pkgargs.Expand([]string{target})
		if err != nil {
			fmt.Fprintf(stderr, "oak list: %v\n", err)
			return 1
		}
		only = map[string]bool{}
		for _, t := range targets {
			if abs, err := filepath.Abs(t); err == nil {
				only[abs] = true
			}
		}
		if moduleDir := pkgargs.EnclosingModule(mustAbs(dir)); moduleDir != "" {
			dir = moduleDir
		}
	} else {
		// Support running `oak list` inside a package subdirectory (cli-dx 15):
		// walk up to the enclosing oak.mod and scope output to dir's subtree.
		absDir := mustAbs(dir)
		if _, err := os.Stat(filepath.Join(absDir, modules.ManifestFile)); err != nil {
			if moduleDir := pkgargs.EnclosingModule(absDir); moduleDir != "" {
				dir = moduleDir
				only = map[string]bool{absDir: true}
			}
		}
	}
	manifest, packages, err := compiler.ModulePackages(dir)
	if err != nil {
		fmt.Fprintf(stderr, "oak list: %v\n", err)
		return 1
	}
	// A generic package is a template and no root of a build
	// (docs/spec/83-modules.md section 6.7, OAK-M0305), so it is listed
	// from its source, as a standard library package is: its path, its
	// directory, the module, and the imports its files write. Where the
	// source does not say its imports it is left out, and a line says so
	// (docs/spec/115-tooling.md section 1, "Generic packages").
	generic, err := compiler.GenericPackages(dir)
	if err != nil {
		fmt.Fprintf(stderr, "oak list: %v\n", err)
		return 1
	}
	seen := map[string]bool{}
	var out []listedPackage
	paths := make([]string, 0, len(packages))
	for path := range packages {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	for _, path := range paths {
		if only != nil {
			absPkg, err := filepath.Abs(packages[path])
			if err != nil {
				continue
			}
			matched := only[absPkg]
			if !matched && !pkgargs.IsPattern(target) {
				for root := range only {
					if strings.HasPrefix(absPkg, root+string(filepath.Separator)) {
						matched = true
						break
					}
				}
			}
			if !matched {
				continue
			}
		}
		if _, isGeneric := generic[path]; isGeneric {
			imports, known := compiler.GenericPackageImports(packages[path])
			if !known {
				fmt.Fprintln(stderr, pkgargs.GenericLeftOut("oak list", path, packages[path]))
				continue
			}
			if !seen[path] {
				seen[path] = true
				out = append(out, listedPackage{Path: path, Dir: packages[path], Module: manifest.Path, Imports: imports})
			}
			continue
		}
		tree, err := compiler.New().WithPackageDir(packages[path]).Parse().Get()
		if err != nil {
			fmt.Fprintf(stderr, "oak list: %s: %v\n", path, err)
			return 1
		}
		for _, loaded := range tree.Modules.Packages {
			if seen[loaded] {
				continue
			}
			// An instance of the module's own root package is
			// `module@arguments` (docs/spec/83-modules.md section 7): a
			// package of the module, as an instance of any other package
			// of it is by its path.
			inModule := modules.HasPathPrefix(loaded, manifest.Path) || strings.HasPrefix(loaded, manifest.Path+"@")
			if !deps && !inModule {
				continue
			}
			seen[loaded] = true
			entry := listedPackage{Path: loaded, Module: tree.Modules.ModuleOf[loaded], Imports: tree.Modules.Imports[loaded]}
			if inModule {
				entry.Dir = packages[loaded]
			}
			if tree.Modules.StandardLibrary[loaded] {
				entry.Module = "std"
			}
			if entry.Imports == nil {
				entry.Imports = []string{}
			}
			out = append(out, entry)
		}
	}
	return emitListed(stdout, stderr, out, asJSON)
}

func emitListed(stdout, stderr io.Writer, out []listedPackage, asJSON bool) int {
	sort.Slice(out, func(i, j int) bool { return out[i].Path < out[j].Path })
	if asJSON {
		encoder := json.NewEncoder(stdout)
		encoder.SetIndent("", "  ")
		if err := encoder.Encode(out); err != nil {
			fmt.Fprintf(stderr, "oak list: %v\n", err)
			return 1
		}
		return 0
	}
	for _, entry := range out {
		fmt.Fprintln(stdout, entry.Path)
		for _, imported := range entry.Imports {
			fmt.Fprintf(stdout, "\t%s\n", imported)
		}
	}
	return 0
}

func listStdlib() []listedPackage {
	out := make([]listedPackage, 0, len(stdlib.Packages))
	for path, src := range stdlib.Packages {
		out = append(out, stdlibEntry(path, src))
	}
	sort.Slice(out, func(i, j int) bool { return out[i].Path < out[j].Path })
	return out
}

func stdlibEntry(path, src string) listedPackage {
	imports := parseImportPaths(src)
	return listedPackage{
		Path:    path,
		Module:  "std",
		Imports: imports,
	}
}

func parseImportPaths(src string) []string {
	p := parser.New(scanner.New(src))
	prog := p.ParseProgram()
	if prog == nil {
		return []string{}
	}
	seen := map[string]bool{}
	var out []string
	add := func(path string) {
		if path != "" && !seen[path] {
			seen[path] = true
			out = append(out, path)
		}
	}
	for _, stmt := range prog.Statements {
		switch s := stmt.(type) {
		case *ast.ImportStatement:
			if s.Path != nil {
				add(s.Path.Value)
			}
		case *ast.VariableDeclaration:
			if imp, ok := s.Value.(*ast.ImportExpression); ok && imp.Path != nil {
				add(imp.Path.Value)
			}
		}
	}
	sort.Strings(out)
	if out == nil {
		return []string{}
	}
	return out
}

func mustAbs(dir string) string {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return dir
	}
	return abs
}
