// Package doccmd implements `oak doc` (docs/spec/115-tooling.md): the
// public declarations of a module's packages, or of one package, with
// their canonical types, from the same API snapshot the semver tooling
// uses.
package doccmd

import (
	"fmt"
	"io"
	"os"
	"sort"
	"strings"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/cliapp"
	"github.com/SCKelemen/oak/packageapi"
)

// NewCommand returns `oak doc`.
func NewCommand() *clix.Command {
	cmd := clix.NewCommand("doc")
	cmd.Short = "print the public declarations of a module or package"
	cmd.Usage = "oak doc [--package P] [dir] [name]"
	var packageName string
	var args []string
	cmd.Flags.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "package", Usage: "document one package under this import path"},
		Value:       &packageName,
	})
	cmd.Flags.ArgsVar(clix.ArgsVarOptions{Name: "args", Usage: "a module or package directory (default .) and a declaration name to filter by, in either order", Value: &args})
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(document(ctx.App.Out, ctx.App.Err, packageName, args))
	}
	return cmd
}

// document prints the public declarations; an argument that names a
// directory selects it, any other filters the listing by name.
func document(stdout, stderr io.Writer, packageName string, args []string) int {
	dir, name := ".", ""
	for _, arg := range args {
		if info, err := os.Stat(arg); err == nil && info.IsDir() {
			dir = arg
			continue
		}
		name = arg
	}
	var snapshots []packageapi.Snapshot
	if packageName != "" {
		one, err := compiler.New().WithPackageName(packageName).WithPackageDir(dir).APISnapshot("0.0.0").Get()
		if err != nil {
			fmt.Fprintf(stderr, "oak doc: %v\n", err)
			return 1
		}
		snapshots = append(snapshots, one)
	} else {
		module, err := compiler.ModuleAPISnapshot(dir, "0.0.0")
		if err != nil {
			fmt.Fprintf(stderr, "oak doc: %v\n", err)
			return 1
		}
		paths := make([]string, 0, len(module.Packages))
		for path := range module.Packages {
			paths = append(paths, path)
		}
		sort.Strings(paths)
		for _, path := range paths {
			snapshots = append(snapshots, module.Packages[path])
		}
	}
	shown := 0
	for _, snapshot := range snapshots {
		names := make([]string, 0, len(snapshot.Exports))
		for exported := range snapshot.Exports {
			if name == "" || exported == name || strings.HasSuffix(exported, "::"+name) {
				names = append(names, exported)
			}
		}
		if len(names) == 0 {
			continue
		}
		sort.Strings(names)
		fmt.Fprintf(stdout, "package %s\n", snapshot.Package)
		for _, exported := range names {
			export := snapshot.Exports[exported]
			switch export.Kind {
			case "function", "method":
				fmt.Fprintf(stdout, "    pub %s: %s\n", exported, export.Type)
			case "value":
				fmt.Fprintf(stdout, "    pub %s: %s\n", exported, export.Type)
			case "opaque type":
				fmt.Fprintf(stdout, "    pub(opaque) %s: type\n", exported)
			default:
				fmt.Fprintf(stdout, "    pub %s: type = %s\n", exported, export.Type)
			}
			shown++
		}
		fmt.Fprintln(stdout)
	}
	if shown == 0 {
		if name != "" {
			fmt.Fprintf(stderr, "oak doc: no public declaration named %q\n", name)
		} else {
			fmt.Fprintln(stdout, "(no public declarations)")
		}
		return 1
	}
	return 0
}
