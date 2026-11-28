// Package listcmd implements `oak list` (docs/spec/115-tooling.md): the
// packages of a module with their imports.
package listcmd

import (
	"encoding/json"
	"fmt"
	"io"
	"path/filepath"
	"sort"
	"strings"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/cliapp"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/modules"
)

// NewCommand returns `oak list`.
func NewCommand() *clix.Command {
	cmd := clix.NewCommand("list")
	cmd.Short = "list the packages of the module with their imports"
	cmd.Usage = "oak list [--json] [--deps] [dir|pattern]"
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
		FlagOptions: clix.FlagOptions{Name: "package", Usage: "module directory or package pattern", Positional: true},
		Default:     ".",
		Value:       &target,
	})
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(list(ctx.App.Out, ctx.App.Err, target, asJSON, deps))
	}
	return cmd
}

// list prints the packages of the module at target (or, with deps, every
// package the module's build reaches) with their imports; a pattern
// selects the module packages under its directory.
func list(stdout, stderr io.Writer, target string, asJSON, deps bool) int {
	dir := strings.TrimSuffix(strings.TrimSuffix(target, "..."), "/")
	if dir == "" {
		dir = "."
	}
	var only map[string]bool
	if pkgargs.IsPattern(target) {
		targets, err := pkgargs.Expand([]string{target})
		if err != nil {
			fmt.Fprintf(stderr, "oak list: %v\n", err)
			return 1
		}
		only = map[string]bool{}
		for _, target := range targets {
			if abs, err := filepath.Abs(target); err == nil {
				only[abs] = true
			}
		}
		if moduleDir := pkgargs.EnclosingModule(mustAbs(dir)); moduleDir != "" {
			dir = moduleDir
		}
	}
	manifest, packages, err := compiler.ModulePackages(dir)
	if err != nil {
		fmt.Fprintf(stderr, "oak list: %v\n", err)
		return 1
	}
	type listed struct {
		Path    string   `json:"path"`
		Dir     string   `json:"dir,omitempty"`
		Module  string   `json:"module"`
		Imports []string `json:"imports"`
	}
	seen := map[string]bool{}
	var out []listed
	paths := make([]string, 0, len(packages))
	for path := range packages {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	for _, path := range paths {
		if only != nil {
			if abs, err := filepath.Abs(packages[path]); err != nil || !only[abs] {
				continue
			}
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
			inModule := modules.HasPathPrefix(loaded, manifest.Path)
			if !deps && !inModule {
				continue
			}
			seen[loaded] = true
			entry := listed{Path: loaded, Module: tree.Modules.ModuleOf[loaded], Imports: tree.Modules.Imports[loaded]}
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

func mustAbs(dir string) string {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return dir
	}
	return abs
}
