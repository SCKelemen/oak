// Package modcmd implements `oak mod`, the module tooling
// (docs/spec/82-package-semver.md sections 6-8, docs/spec/83-modules.md
// section 4, docs/spec/115-tooling.md). The compiler itself never fetches;
// every input here is a local file except the archives `oak mod download`
// retrieves.
package modcmd

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/internal/cliapp"
)

// NewCommand returns the `oak mod` group. Like every clix group it has no
// handler of its own: `oak mod` alone shows the subcommands.
func NewCommand() *clix.Command {
	return clix.NewGroup("mod", "module maintenance: init, download, tidy, edit, graph, why, vendor, verify, api, diff, bump, compat, pack, upgrade, try",
		newInitCommand(),
		newDownloadCommand(),
		newTidyCommand(),
		newEditCommand(),
		newVendorCommand(),
		newVerifyCommand(),
		newGraphCommand(),
		newWhyCommand(),
		newAPICommand(),
		newDiffCommand("diff", "classify the API change since a snapshot", false),
		newDiffCommand("bump", "enforce the exact version the API change requires", true),
		newCompatCommand(),
		newPackCommand(),
		newUpgradeCommand(),
		newTryCommand(),
	)
}

// dirArgument registers the optional module directory every subcommand
// takes by position (default ".").
func dirArgument(cmd *clix.Command, dir *string, usage string) {
	cmd.Flags.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "dir", Usage: usage, Positional: true},
		Default:     ".",
		Value:       dir,
	})
}

// requiredArgument registers a positional argument the subcommand cannot
// run without.
func requiredArgument(cmd *clix.Command, name, usage string, value *string) {
	cmd.Flags.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: name, Usage: usage, Positional: true, Required: true},
		Value:       value,
	})
}

func newInitCommand() *clix.Command {
	cmd := clix.NewCommand("init")
	cmd.Short = "create oak.mod for a new module"
	cmd.Usage = "oak mod init <module-path> [dir]"
	var path, dir string
	requiredArgument(cmd, "module-path", "import path of the new module; its first segment needs a dot", &path)
	dirArgument(cmd, &dir, "directory to create oak.mod in")
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(initModule(ctx.App.Out, ctx.App.Err, path, dir))
	}
	return cmd
}

func newDownloadCommand() *clix.Command {
	cmd := clix.NewCommand("download")
	cmd.Short = "fetch pinned requirements into $OAKMODCACHE, verifying digests and carried api.json"
	cmd.Usage = "oak mod download [dir]"
	var dir string
	dirArgument(cmd, &dir, "module directory")
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(download(ctx, ctx.App.Out, ctx.App.Err, dir))
	}
	return cmd
}

func newTidyCommand() *clix.Command {
	cmd := clix.NewCommand("tidy")
	cmd.Short = "reconcile require directives with imports"
	cmd.Usage = "oak mod tidy [-w] [dir]"
	var dir string
	var write bool
	cmd.Flags.BoolVar(clix.BoolVarOptions{
		FlagOptions: clix.FlagOptions{Name: "write", Short: "w", Usage: "rewrite oak.mod"},
		Value:       &write,
	})
	dirArgument(cmd, &dir, "module directory")
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(tidy(ctx.App.Out, ctx.App.Err, dir, write))
	}
	return cmd
}

func newEditCommand() *clix.Command {
	cmd := clix.NewCommand("edit")
	cmd.Short = "rewrite oak.mod directives"
	cmd.Usage = "oak mod edit [--require p@v] [--droprequire p] [--replace p=>dir] [--dropreplace p] [--module-version v] [--profile p] [dir]"
	cmd.Long = "Each flag may repeat; the edits apply in command-line order, and the result must parse before oak.mod is rewritten. A pinned requirement (a require line with an archive URL and digest) keeps its line when --require names the version it states and is refused at another version; only --droprequire drops a pin, and it says so."
	var dir string
	var edits []edit
	for _, f := range []struct{ name, usage string }{
		{"require", "<path@version> add the requirement path@version, or set the version of an unpinned one"},
		{"droprequire", "<path> drop the require (and replace) of a path"},
		{"replace", "<path=>dir> set a replace path=>dir"},
		{"dropreplace", "<path> drop the replace of a path"},
		{"module-version", "<version> set the module's version directive"},
		{"profile", "<name> set the discipline profile directive"},
	} {
		cmd.Flags.Var(clix.VarOptions{
			FlagOptions: clix.FlagOptions{Name: f.name, Usage: f.usage},
			Value:       &editValue{kind: f.name, edits: &edits},
		})
	}
	dirArgument(cmd, &dir, "module directory")
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(editManifest(ctx.App.Out, ctx.App.Err, dir, edits))
	}
	return cmd
}

func newVendorCommand() *clix.Command {
	cmd := clix.NewCommand("vendor")
	cmd.Short = "copy dependencies into vendor/ (builds then need no cache)"
	cmd.Usage = "oak mod vendor [dir]"
	var dir string
	dirArgument(cmd, &dir, "module directory")
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(vendor(ctx.App.Out, ctx.App.Err, dir))
	}
	return cmd
}

func newVerifyCommand() *clix.Command {
	cmd := clix.NewCommand("verify")
	cmd.Short = "check cached dependencies against their download records"
	cmd.Usage = "oak mod verify [dir]"
	var dir string
	dirArgument(cmd, &dir, "module directory")
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(verify(ctx.App.Out, ctx.App.Err, dir))
	}
	return cmd
}

func newGraphCommand() *clix.Command {
	cmd := clix.NewCommand("graph")
	cmd.Short = "print the module requirement graph"
	cmd.Usage = "oak mod graph [dir]"
	var dir string
	dirArgument(cmd, &dir, "module directory")
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(graph(ctx.App.Out, ctx.App.Err, dir))
	}
	return cmd
}

func newWhyCommand() *clix.Command {
	cmd := clix.NewCommand("why")
	cmd.Short = "show which packages import a path"
	cmd.Usage = "oak mod why <import-path> [dir]"
	var target, dir string
	requiredArgument(cmd, "import-path", "the package or module path to explain", &target)
	dirArgument(cmd, &dir, "module directory")
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(why(ctx.App.Out, ctx.App.Err, target, dir))
	}
	return cmd
}

func newAPICommand() *clix.Command {
	cmd := clix.NewCommand("api")
	cmd.Short = "print an API snapshot (JSON)"
	cmd.Usage = "oak mod api [dir] | oak mod api --package P [--package-version V] <dir|file.oak>"
	var dir, packageName, packageVersion string
	cmd.Flags.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "package", Usage: "<path> snapshot one package under this import path"},
		Value:       &packageName,
	})
	cmd.Flags.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "package-version", Usage: "<version> version to record in a single-package snapshot (default 0.0.0)"},
		Value:       &packageVersion,
	})
	dirArgument(cmd, &dir, "module directory, or with --package a package directory or source file")
	cmd.Run = func(ctx *clix.Context) error {
		if packageName != "" {
			return cliapp.Status(apiPackage(ctx.App.Out, ctx.App.Err, packageName, packageVersion, dir))
		}
		return cliapp.Status(api(ctx.App.Out, ctx.App.Err, dir))
	}
	return cmd
}

func newDiffCommand(name, short string, enforce bool) *clix.Command {
	cmd := clix.NewCommand(name)
	cmd.Short = short
	cmd.Usage = fmt.Sprintf("oak mod %s previous.json [dir|current.json]", name)
	var previous, current string
	requiredArgument(cmd, "previous", "the earlier module or package snapshot", &previous)
	cmd.Flags.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "current", Usage: "the module directory, or a second snapshot file whose version is the declared candidate", Positional: true},
		Default:     ".",
		Value:       &current,
	})
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(diff(ctx.App.Out, ctx.App.Err, previous, current, enforce))
	}
	return cmd
}

func newCompatCommand() *clix.Command {
	cmd := clix.NewCommand("compat")
	cmd.Short = "check sealed imports against a dependency's snapshot"
	cmd.Usage = "oak mod compat dep-api.json [dir]"
	var snapshot, dir string
	requiredArgument(cmd, "snapshot", "the dependency's API snapshot", &snapshot)
	dirArgument(cmd, &dir, "module directory")
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(compat(ctx.App.Out, ctx.App.Err, snapshot, dir))
	}
	return cmd
}

func newPackCommand() *clix.Command {
	cmd := clix.NewCommand("pack")
	cmd.Short = "build the module archive carrying api.json and print its require line"
	cmd.Usage = "oak mod pack [-o out.tar.gz] [--previous prev.json] [--url location] [dir]"
	var dir, output, previous, location string
	cmd.Flags.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "output", Short: "o", Usage: "<file> archive to write (default <name>-<version>.tar.gz)"},
		Value:       &output,
	})
	cmd.Flags.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "previous", Usage: "<file> previous snapshot; the exact bump is enforced before packing"},
		Value:       &previous,
	})
	cmd.Flags.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "url", Usage: "<url> HTTPS location to print in the require line (default <url>, a placeholder)"},
		Default:     "<url>",
		Value:       &location,
	})
	dirArgument(cmd, &dir, "module directory")
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(pack(ctx.App.Out, ctx.App.Err, dir, output, previous, location))
	}
	return cmd
}

func newUpgradeCommand() *clix.Command {
	cmd := clix.NewCommand("upgrade")
	cmd.Short = "pick the highest candidate version whose snapshot satisfies the module's sealed imports"
	cmd.Usage = "oak mod upgrade [--dir dir] dep-api.json..."
	var dir string
	var snapshots []string
	cmd.Flags.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "dir", Usage: "<dir> module directory (default .)"},
		Default:     ".",
		Value:       &dir,
	})
	cmd.Flags.ArgsVar(clix.ArgsVarOptions{Name: "snapshots", Usage: "candidate snapshots of one dependency", Value: &snapshots})
	cmd.Run = func(ctx *clix.Context) error {
		if len(snapshots) == 0 {
			return clix.UsageErrorf("usage: %s", cmd.Usage)
		}
		return cliapp.Status(upgrade(ctx.App.Out, ctx.App.Err, dir, snapshots))
	}
	return cmd
}

func newTryCommand() *clix.Command {
	cmd := clix.NewCommand("try")
	cmd.Short = "build every package with a dependency replaced by a local candidate: decides unsealed imports"
	cmd.Usage = "oak mod try [--dir dir] path candidate-dir"
	var dir, path, candidate string
	cmd.Flags.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "dir", Usage: "<dir> module directory (default .)"},
		Default:     ".",
		Value:       &dir,
	})
	requiredArgument(cmd, "path", "module path of the dependency to replace", &path)
	requiredArgument(cmd, "candidate", "directory holding the candidate", &candidate)
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(try(ctx.App.Out, ctx.App.Err, dir, path, candidate))
	}
	return cmd
}

// edit is one `oak mod edit` change, in command-line order.
type edit struct{ kind, a, b string }

// editValue is the clix value of one `oak mod edit` flag. Every flag
// appends to one shared list, so edits apply in the order they were
// written, across flags, as the directives they rewrite interact
// (--droprequire after --require removes what --require added).
type editValue struct {
	kind  string
	edits *[]edit
}

func (v *editValue) Set(value string) error {
	e := edit{kind: v.kind, a: value}
	switch v.kind {
	case "require":
		path, version, ok := strings.Cut(value, "@")
		if !ok {
			return fmt.Errorf("want path@version, got %q", value)
		}
		e.a, e.b = path, version
	case "replace":
		path, target, ok := strings.Cut(value, "=>")
		if !ok {
			return fmt.Errorf("want path=>dir, got %q", value)
		}
		e.a, e.b = strings.TrimSpace(path), strings.TrimSpace(target)
	}
	*v.edits = append(*v.edits, e)
	return nil
}

func (v *editValue) String() string { return "" }

// Reset empties the shared list before another run of the same app, as
// clix requires of a value whose Set accumulates.
func (v *editValue) Reset() { *v.edits = nil }
