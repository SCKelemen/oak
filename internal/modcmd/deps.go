package modcmd

// The subcommands about a module's dependencies: `download`, `vendor`,
// `verify`, `graph`, and `why`.

import (
	"context"
	"fmt"
	"io"
	"os"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/modules"
)

// download fetches the pinned requirements into $OAKMODCACHE, verifying
// digests and the api.json each archive carries; the only subcommand that
// touches the network.
func download(ctx context.Context, stdout, stderr io.Writer, dir string) int {
	manifest, err := readManifest(dir)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod: %v\n", err)
		return 1
	}
	fetcher := &modules.Fetcher{
		Cache:  os.Getenv("OAKMODCACHE"),
		Log:    func(format string, args ...interface{}) { fmt.Fprintf(stdout, format+"\n", args...) },
		Verify: compiler.VerifyArchiveAPI,
	}
	if err := fetcher.Download(ctx, manifest); err != nil {
		fmt.Fprintf(stderr, "oak mod: %v\n", err)
		return 1
	}
	return 0
}

// vendor copies the module's dependencies into vendor/.
func vendor(stdout, stderr io.Writer, dir string) int {
	vendored, err := compiler.Vendor(dir)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod vendor: %v\n", err)
		return 1
	}
	for _, module := range vendored {
		fmt.Fprintf(stdout, "vendored %s %s (%d files) from %s\n", module.Path, module.Version, module.Files, module.Source)
	}
	if len(vendored) == 0 {
		fmt.Fprintln(stdout, "nothing to vendor")
	}
	return 0
}

// verify checks cached requirements against their download records.
func verify(stdout, stderr io.Writer, dir string) int {
	manifest, err := readManifest(dir)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod verify: %v\n", err)
		return 1
	}
	cache := os.Getenv("OAKMODCACHE")
	if cache == "" {
		fmt.Fprintln(stderr, "oak mod verify: OAKMODCACHE is not set; nothing to verify")
		return 1
	}
	results := modules.VerifyCache(cache, manifest)
	status := 0
	for _, result := range results {
		if result.State == "ok" {
			continue
		}
		status = 1
		fmt.Fprintf(stdout, "%s %s: %s", result.Path, result.Version, result.State)
		if result.Detail != "" {
			fmt.Fprintf(stdout, " (%s)", result.Detail)
		}
		fmt.Fprintln(stdout)
	}
	if status == 0 {
		fmt.Fprintf(stdout, "all %d cached module(s) verified\n", len(results))
	}
	return status
}

// graph prints the requirement graph reachable from the module: one
// `module requirement@version` line per edge, root first, from the
// manifests the loader locates (replace directives and the module cache).
func graph(stdout, stderr io.Writer, dir string) int {
	manifest, err := readManifest(dir)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod graph: %v\n", err)
		return 1
	}
	edges, err := compiler.RequirementGraph(dir)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod graph: %v\n", err)
		return 1
	}
	printed := map[string]bool{}
	var visit func(path string)
	visit = func(path string) {
		if printed[path] {
			return
		}
		printed[path] = true
		for _, requirement := range edges[path] {
			fmt.Fprintf(stdout, "%s %s@%s\n", path, requirement.Path, requirement.Version)
		}
		for _, requirement := range edges[path] {
			visit(requirement.Path)
		}
	}
	visit(manifest.Path)
	return 0
}

// why shows, for an import path, which packages of the module import it,
// as import chains from a module package to the target.
func why(stdout, stderr io.Writer, target, dir string) int {
	manifest, packages, err := compiler.ModulePackages(dir)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod why: %v\n", err)
		return 1
	}
	// A generic package is no root of a build: its imports are read where
	// a package of the module imports it with arguments, as the imports of
	// that instance (docs/spec/115-tooling.md section 1, "Generic
	// packages").
	generic, err := compiler.GenericPackages(dir)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod why: %v\n", err)
		return 1
	}
	pkgargs.SayGenericLeftOut(stderr, "oak mod why", generic)
	paths := make([]string, 0, len(packages))
	for path := range packages {
		if _, left := generic[path]; left {
			continue
		}
		paths = append(paths, path)
	}
	sort.Strings(paths)
	found := false
	for _, path := range paths {
		tree, err := compiler.New().WithPackageDir(packages[path]).Parse().Get()
		if err != nil {
			fmt.Fprintf(stderr, "oak mod why: %s: %v\n", path, err)
			return 1
		}
		chain := importChain(tree.Modules.Imports, path, target)
		if chain == nil {
			continue
		}
		found = true
		fmt.Fprintf(stdout, "# %s\n%s\n", path, strings.Join(chain, "\n"))
	}
	if !found {
		fmt.Fprintf(stdout, "(no package of %s imports %s)\n", manifest.Path, target)
		return 1
	}
	return 0
}

// importChain finds a shortest import chain from `from` to any package that
// is the target, has it as a module-path prefix, or is an instance of it:
// an import of a generic package with arguments is an import of that
// package, and the edge names the instance, `path@arguments`
// (docs/spec/83-modules.md sections 6.7 and 7). Without the last, `oak mod
// why` said of a generic package that no package imports it where one
// imports it with arguments.
func importChain(edges map[string][]string, from, target string) []string {
	type node struct {
		path string
		via  []string
	}
	matches := func(path string) bool {
		return path == target || modules.HasPathPrefix(path, target) || strings.HasPrefix(path, target+"@")
	}
	queue := []node{{from, []string{from}}}
	seen := map[string]bool{from: true}
	for len(queue) != 0 {
		current := queue[0]
		queue = queue[1:]
		if matches(current.path) && current.path != from {
			return current.via
		}
		for _, next := range edges[current.path] {
			if seen[next] {
				continue
			}
			seen[next] = true
			queue = append(queue, node{next, append(append([]string(nil), current.via...), next)})
		}
	}
	return nil
}
