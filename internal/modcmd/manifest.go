package modcmd

// The subcommands that create or rewrite oak.mod: `init`, `edit`, and
// `tidy`. They edit the manifest line by line, through a temporary file
// and a rename, and the result must parse before it is written.

import (
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/fileutil"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/packageapi"
)

// readManifest reads and parses dir's oak.mod.
func readManifest(dir string) (modules.Manifest, error) {
	text, err := os.ReadFile(filepath.Join(dir, modules.ManifestFile))
	if err != nil {
		return modules.Manifest{}, err
	}
	return modules.ParseManifest(string(text))
}

// initModule creates oak.mod for a new module; it never overwrites one.
func initModule(stdout, stderr io.Writer, path, dir string) int {
	if err := modules.ValidateImportPath(path); err != nil {
		fmt.Fprintf(stderr, "oak mod init: %v\n", err)
		return 1
	}
	if modules.IsStandardLibraryPath(path) {
		fmt.Fprintf(stderr, "oak mod init: module path %q is reserved for the standard library (first segment needs a dot)\n", path)
		return 1
	}
	manifest := filepath.Join(dir, modules.ManifestFile)
	if _, err := os.Stat(manifest); err == nil {
		fmt.Fprintf(stderr, "oak mod init: %s already exists\n", manifest)
		return 1
	}
	text := fmt.Sprintf("module %s\noak 0.1.0\n", path)
	if _, err := modules.ParseManifest(text); err != nil {
		fmt.Fprintf(stderr, "oak mod init: %v\n", err)
		return 1
	}
	if err := os.WriteFile(manifest, []byte(text), 0o644); err != nil {
		fmt.Fprintf(stderr, "oak mod init: %v\n", err)
		return 1
	}
	fmt.Fprintf(stdout, "created %s: module %s\n", manifest, path)
	return 0
}

// editManifest applies `oak mod edit`'s changes in order: --require p@v
// adds or replaces a require, --droprequire p removes one (and its
// replace), --replace p=>dir sets a replace, --dropreplace p removes one,
// --module-version v and --profile p set those directives.
func editManifest(stdout, stderr io.Writer, dir string, edits []edit) int {
	if len(edits) == 0 {
		fmt.Fprintln(stderr, "oak mod edit: nothing to do")
		return 2
	}
	manifestPath := filepath.Join(dir, modules.ManifestFile)
	text, err := os.ReadFile(manifestPath)
	if err != nil {
		fmt.Fprintf(stderr, "oak mod edit: %v\n", err)
		return 1
	}
	lines := strings.Split(strings.TrimRight(string(text), "\n"), "\n")
	for _, e := range edits {
		switch e.kind {
		case "require":
			if _, err := packageapi.ParseVersion(e.b); err != nil {
				fmt.Fprintf(stderr, "oak mod edit: %v\n", err)
				return 1
			}
			lines = setRequireDirective(lines, e.a, e.b)
		case "droprequire":
			lines = dropDirective(lines, "require", e.a)
			lines = dropDirective(lines, "replace", e.a)
		case "replace":
			lines = setDirective(lines, "replace", e.a, fmt.Sprintf("replace %s => %s", e.a, e.b))
		case "dropreplace":
			lines = dropDirective(lines, "replace", e.a)
		case "module-version":
			lines = setDirective(lines, "version", "", "version "+e.a)
		case "profile":
			lines = setDirective(lines, "profile", "", "profile "+e.a)
		}
	}
	rewritten := strings.Join(lines, "\n") + "\n"
	if _, err := modules.ParseManifest(rewritten); err != nil {
		fmt.Fprintf(stderr, "oak mod edit: the edited manifest does not parse: %v\n", err)
		return 1
	}
	if err := fileutil.Replace(manifestPath, rewritten); err != nil {
		fmt.Fprintf(stderr, "oak mod edit: %v\n", err)
		return 1
	}
	fmt.Fprintf(stdout, "rewrote %s\n", manifestPath)
	return 0
}

// setRequireDirective updates or appends `require path version`, preserving
// an existing pinned URL and digest when the version is unchanged.
func setRequireDirective(lines []string, path, version string) []string {
	for i, existing := range lines {
		fields := strings.Fields(existing)
		if len(fields) >= 3 && fields[0] == "require" && fields[1] == path {
			if fields[2] == version && len(fields) == 5 {
				return lines
			}
			lines[i] = fmt.Sprintf("require %s %s", path, version)
			return lines
		}
	}
	return append(lines, fmt.Sprintf("require %s %s", path, version))
}

// setDirective replaces the line `directive key ...` (or the only
// `directive ...` line when key is "") with line, appending when absent.
func setDirective(lines []string, directive, key, line string) []string {
	for i, existing := range lines {
		fields := strings.Fields(existing)
		if len(fields) == 0 || fields[0] != directive {
			continue
		}
		if key == "" || (len(fields) > 1 && fields[1] == key) {
			lines[i] = line
			return lines
		}
	}
	return append(lines, line)
}

// dropDirective removes every `directive key ...` line.
func dropDirective(lines []string, directive, key string) []string {
	var kept []string
	for _, existing := range lines {
		fields := strings.Fields(existing)
		if len(fields) > 1 && fields[0] == directive && fields[1] == key {
			continue
		}
		kept = append(kept, existing)
	}
	return kept
}

// tidy reconciles require directives with the module's imports
// (docs/spec/83-modules.md section 4.5). Without --write it reports; with
// it it rewrites oak.mod, dropping unused requires and adding the missing
// ones the module cache ($OAKMODCACHE) can provide.
func tidy(stdout, stderr io.Writer, dir string, write bool) int {
	report, err := compiler.Tidy(dir, os.Getenv("OAKMODCACHE"))
	if err != nil {
		fmt.Fprintf(stderr, "oak mod tidy: %v\n", err)
		return 1
	}
	for _, path := range report.Unused {
		fmt.Fprintf(stdout, "unused: require %s (no package imports from it)\n", path)
	}
	for _, missing := range report.Missing {
		version := missing.Version
		if version == "" {
			version = "<version unknown>"
		}
		fmt.Fprintf(stdout, "missing: require %s %s (imported: %s)\n", missing.Path, version, strings.Join(missing.Imports, ", "))
	}
	for _, path := range report.Uncovered {
		fmt.Fprintf(stdout, "uncovered: import %q matches no require or replace; add the module that provides it\n", path)
	}
	if report.Clean() {
		fmt.Fprintln(stdout, "oak.mod is tidy")
		return 0
	}
	if !write {
		fmt.Fprintln(stdout, "run `oak mod tidy --write` to rewrite oak.mod")
		return 1
	}
	if err := compiler.TidyWrite(dir, report); err != nil {
		fmt.Fprintf(stderr, "oak mod tidy: %v\n", err)
		return 1
	}
	fmt.Fprintf(stdout, "rewrote %s\n", filepath.Join(dir, modules.ManifestFile))
	unresolved := len(report.Uncovered)
	for _, missing := range report.Missing {
		if missing.Version == "" {
			unresolved++
		}
	}
	if unresolved != 0 {
		fmt.Fprintf(stdout, "%d requirement(s) still need a version or module path by hand\n", unresolved)
		return 1
	}
	return 0
}
