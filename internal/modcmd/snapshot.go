package modcmd

// The subcommands over API snapshots (docs/spec/82-package-semver.md
// sections 6-8): `api`, `diff`, `bump`, `compat`, `pack`, `upgrade`, and
// `try`.

import (
	"archive/tar"
	"bytes"
	"compress/gzip"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path"
	"path/filepath"
	"strings"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/outpath"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/packageapi"
)

// sayGenericLeftOut names, on standard error, the generic packages of the
// module at dir: the packages a subcommand that builds each package of the
// module as a root leaves out (docs/spec/115-tooling.md section 1,
// "Generic packages"). The compiler's entry points leave the same packages
// out (compiler.GenericPackages); the line is the command's to say. A
// module that cannot be read gets no line here, and the subcommand reports
// it as it reads the module itself. A subcommand that makes a snapshot is
// told what the snapshot left out (compiler.ModuleAPISnapshotOf) and does
// not ask here.
func sayGenericLeftOut(stderr io.Writer, command, dir string) {
	if _, packages, err := compiler.ModulePackages(dir); err == nil {
		pkgargs.SayGenericLeftOut(stderr, command, compiler.GenericPackages(packages))
	}
}

// api prints the module's API snapshot at its declared version.
func api(stdout, stderr io.Writer, dir string) int {
	manifest, err := readManifest(dir)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod: %v\n", err)
		return 1
	}
	version := manifest.Version
	if version == "" {
		version = "0.0.0"
	}
	snapshot, generic, err := compiler.ModuleAPISnapshotOf(dir, version, nil)
	pkgargs.SayGenericLeftOut(stderr, "oak mod api", generic)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod: %v\n", err)
		return 1
	}
	encoder := json.NewEncoder(stdout)
	encoder.SetEscapeHTML(false)
	encoder.SetIndent("", "  ")
	if err := encoder.Encode(snapshot); err != nil {
		fmt.Fprintf(stderr, "oak mod: %v\n", err)
		return 1
	}
	return 0
}

// apiPackage snapshots a single package — a directory built through the
// module loader or one source file — the former `oak-api` tool.
func apiPackage(stdout, stderr io.Writer, name, version, target string) int {
	if version == "" {
		version = "0.0.0"
	}
	// A directory, or a file as the root package of one file
	// (internal/pkgargs), as `oak build` and `oak vet` take either.
	comp, err := pkgargs.Compilation(target)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod api: %v\n", err)
		return 1
	}
	snapshot, err := comp.WithPackageName(name).APISnapshot(version).Get()
	if err != nil {
		fmt.Fprintf(stderr, "oak mod api: %v\n", err)
		return 1
	}
	encoder := json.NewEncoder(stdout)
	encoder.SetEscapeHTML(false)
	encoder.SetIndent("", "  ")
	if err := encoder.Encode(snapshot); err != nil {
		fmt.Fprintf(stderr, "oak mod api: %v\n", err)
		return 1
	}
	return 0
}

// diff classifies the API change since the previous snapshot; with
// enforce (`oak mod bump`) the declared version must be exactly the one
// the change requires.
func diff(stdout, stderr io.Writer, previousPath, dir string, enforce bool) int {
	previous, err := compiler.ReadModuleSnapshot(previousPath)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod: %v\n", err)
		return 1
	}
	// The current API is the module at dir, or a second snapshot file (the
	// former `oak-semver` form); with a file, its version is the declared
	// candidate.
	var current packageapi.ModuleSnapshot
	declared := ""
	if info, statErr := os.Stat(dir); statErr == nil && !info.IsDir() {
		current, err = compiler.ReadModuleSnapshot(dir)
		if err != nil {
			fmt.Fprintf(stderr, "oak mod: %v\n", err)
			return 1
		}
		declared = current.Version
	} else {
		manifest, err := readManifest(dir)
		if err != nil {
			fmt.Fprintf(stderr, "oak mod: %v\n", err)
			return 1
		}
		declared = manifest.Version
		candidate := declared
		if candidate == "" {
			candidate = previous.Version
		}
		command := "oak mod diff"
		if enforce {
			command = "oak mod bump"
		}
		var generic map[string]string
		current, generic, err = compiler.ModuleAPISnapshotOf(dir, candidate, nil)
		pkgargs.SayGenericLeftOut(stderr, command, generic)
		if err != nil {
			fmt.Fprintf(stderr, "oak mod: %v\n", err)
			return 1
		}
	}
	required, report, err := packageapi.RequiredVersion(previous, current)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod: %v\n", err)
		return 1
	}
	for _, pkg := range report.Packages {
		if pkg.Reason != "" {
			fmt.Fprintf(stdout, "%s: %s (%s)\n", pkg.Package, pkg.Reason, pkg.Level)
		}
		for _, change := range pkg.Changes {
			fmt.Fprintf(stdout, "%s: %s: %s (%s)\n", pkg.Package, change.Name, change.Reason, change.Level)
		}
	}
	fmt.Fprintf(stdout, "required change: %s; required version: %s\n", report.Required, required)
	if !enforce {
		return 0
	}
	if declared == "" {
		fmt.Fprintf(stderr, "oak mod bump: add `version %s` to %s\n", required, modules.ManifestFile)
		return 1
	}
	if _, err := packageapi.EnforceModule(previous, current); err != nil {
		fmt.Fprintf(stderr, "oak mod bump: %v\n", err)
		return 1
	}
	fmt.Fprintf(stdout, "version %s is the exact required bump\n", declared)
	return 0
}

// compat checks the module's sealed imports against a dependency's
// snapshot.
func compat(stdout, stderr io.Writer, snapshotPath, dir string) int {
	snapshot, err := compiler.ReadModuleSnapshot(snapshotPath)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod: %v\n", err)
		return 1
	}
	sayGenericLeftOut(stderr, "oak mod compat", dir)
	problems, err := compiler.CheckSealedCompatibility(dir, snapshot)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod: %v\n", err)
		return 1
	}
	for _, problem := range problems {
		fmt.Fprintln(stdout, problem.String())
	}
	if len(problems) != 0 {
		fmt.Fprintf(stdout, "%d sealed member(s) incompatible with %s %s\n", len(problems), snapshot.Module, snapshot.Version)
		return 1
	}
	fmt.Fprintf(stdout, "every sealed import of %s is satisfied by %s\n", snapshot.Module, snapshot.Version)
	return 0
}

// pack builds the archive `oak mod download` consumes
// (docs/spec/82-package-semver.md section 7): the module's files under one
// `<name>-<version>/` wrapper plus api.json, the snapshot at the manifest's
// `version`. With --previous the exact-bump rule is enforced first, so an
// archive whose version lies about its API change is never produced.
func pack(stdout, stderr io.Writer, dir, output, previousPath, location string) int {
	manifest, err := readManifest(dir)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod pack: %v\n", err)
		return 1
	}
	if manifest.Version == "" {
		fmt.Fprintf(stderr, "oak mod pack: %s declares no `version`; a packed module must name the version it publishes\n", modules.ManifestFile)
		return 1
	}
	if len(manifest.Replaces) > 0 {
		fmt.Fprintf(stderr, "oak mod pack: %s contains local `replace` directive(s); drop them before packing so the archive is installable\n", modules.ManifestFile)
		return 1
	}
	if location != "<url>" {
		if err := modules.ValidateLocation(location); err != nil {
			fmt.Fprintf(stderr, "oak mod pack: %v\n", err)
			return 1
		}
	}
	snapshot, generic, err := compiler.ModuleAPISnapshotOf(dir, manifest.Version, nil)
	pkgargs.SayGenericLeftOut(stderr, "oak mod pack", generic)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod pack: %v\n", err)
		return 1
	}
	if previousPath != "" {
		previous, err := compiler.ReadModuleSnapshot(previousPath)
		if err != nil {
			fmt.Fprintf(stderr, "oak mod pack: %v\n", err)
			return 1
		}
		if _, err := packageapi.EnforceModule(previous, snapshot); err != nil {
			fmt.Fprintf(stderr, "oak mod pack: %v\n", err)
			return 1
		}
	}
	apiJSON, err := json.MarshalIndent(snapshot, "", "  ")
	if err != nil {
		fmt.Fprintf(stderr, "oak mod pack: %v\n", err)
		return 1
	}
	wrapper := path.Base(manifest.Path) + "-" + manifest.Version
	archive, digest, err := modules.Pack(dir, wrapper, apiJSON)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod pack: %v\n", err)
		return 1
	}
	// The archive is not written over a source or a manifest it holds, nor
	// over the snapshot it was compared with (internal/outpath).
	read, err := packedSources(dir, wrapper, archive)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod pack: %v\n", err)
		return 1
	}
	read.AddNamed("--previous", previousPath)
	written := outpath.Flag("-o", output)
	if output == "" {
		output = wrapper + ".tar.gz"
		written = outpath.Default(output)
	}
	if err := read.Check(written); err != nil {
		fmt.Fprintln(stderr, err)
		return 1
	}
	if err := os.WriteFile(output, archive, 0o644); err != nil {
		fmt.Fprintf(stderr, "oak mod pack: %v\n", err)
		return 1
	}
	fmt.Fprintf(stdout, "wrote %s (%d bytes, %d packages)\n", output, len(archive), len(snapshot.Packages))
	fmt.Fprintf(stdout, "require %s %s %s %s\n", manifest.Path, manifest.Version, location, digest)
	return 0
}

// packedSources is what `oak mod pack` read of the module as a program:
// the manifests and the sources among the files the archive holds, each
// at its place under dir. The archive is asked, so the answer is what
// modules.Pack read whatever its rules for a tree are. Every other regular
// file of the tree is in the archive too, the archive of an earlier run
// among them when it lies in the tree; those are carried, not compiled,
// and are not entered: the second `oak mod pack` in a directory replaces
// the archive of the first.
func packedSources(dir, wrapper string, archive []byte) (*outpath.Inputs, error) {
	read := &outpath.Inputs{}
	unzipped, err := gzip.NewReader(bytes.NewReader(archive))
	if err != nil {
		return nil, err
	}
	members := tar.NewReader(unzipped)
	for {
		header, err := members.Next()
		if err == io.EOF {
			return read, nil
		}
		if err != nil {
			return nil, err
		}
		name, inside := strings.CutPrefix(header.Name, wrapper+"/")
		if !inside || header.Typeflag != tar.TypeReg {
			continue
		}
		file := filepath.Join(dir, filepath.FromSlash(name))
		switch {
		case path.Base(name) == modules.ManifestFile:
			read.Add(outpath.Manifest, file)
		case strings.HasSuffix(name, ".oak") || strings.HasSuffix(name, ".oakasm"):
			read.Add(outpath.Source, file)
		}
	}
}

// upgrade picks, among candidate snapshots of one dependency, the highest
// version whose API satisfies every sealed import of the module
// (docs/spec/82-package-semver.md section 8). Every input is a local file.
func upgrade(stdout, stderr io.Writer, dir string, files []string) int {
	candidates := make([]packageapi.ModuleSnapshot, 0, len(files))
	for _, file := range files {
		snapshot, err := compiler.ReadModuleSnapshot(file)
		if err != nil {
			fmt.Fprintf(stderr, "oak mod upgrade: %v\n", err)
			return 1
		}
		candidates = append(candidates, snapshot)
	}
	sayGenericLeftOut(stderr, "oak mod upgrade", dir)
	best, results, err := compiler.HighestCompatible(dir, candidates)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod upgrade: %v\n", err)
		return 1
	}
	for _, result := range results {
		if len(result.Problems) == 0 {
			fmt.Fprintf(stdout, "%s %s: compatible\n", result.Snapshot.Module, result.Snapshot.Version)
			continue
		}
		fmt.Fprintf(stdout, "%s %s: %d incompatible sealed member(s)\n", result.Snapshot.Module, result.Snapshot.Version, len(result.Problems))
		for _, problem := range result.Problems {
			fmt.Fprintf(stdout, "  %s\n", problem)
		}
	}
	if best == nil {
		fmt.Fprintf(stderr, "oak mod upgrade: no candidate satisfies the module's sealed imports\n")
		return 1
	}
	fmt.Fprintf(stdout, "require %s %s\n", best.Module, best.Version)
	return 0
}

// try decides the unsealed imports of a module against a local candidate
// of a dependency by building (docs/spec/82-package-semver.md section 8).
func try(stdout, stderr io.Writer, dir, modulePath, candidate string) int {
	sayGenericLeftOut(stderr, "oak mod try", dir)
	results, err := compiler.TryReplacement(dir, modulePath, candidate)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod try: %v\n", err)
		return 1
	}
	failed := 0
	for _, result := range results {
		if result.Err == nil {
			fmt.Fprintf(stdout, "%s: compatible\n", result.Package)
			continue
		}
		failed++
		fmt.Fprintf(stdout, "%s: incompatible\n  %s\n", result.Package, strings.ReplaceAll(strings.TrimSpace(result.Err.Error()), "\n", "\n  "))
	}
	if failed != 0 {
		fmt.Fprintf(stdout, "%d of %d package(s) do not build against %s\n", failed, len(results), candidate)
		return 1
	}
	fmt.Fprintf(stdout, "every package builds against %s\n", candidate)
	return 0
}
