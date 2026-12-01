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
	"unicode"
	"unicode/utf16"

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

// manifestLine is one line of oak.mod while `oak mod edit` rewrites it: its
// text, and its number in the file as read (0 for a line an edit wrote), so
// that an edit that is refused names the line it is about.
type manifestLine struct {
	text   string
	number int
}

// editManifest applies `oak mod edit`'s changes in order: --require p@v
// adds a require or sets the version of an unpinned one, --droprequire p
// removes one (and its replace), --replace p=>dir sets a replace,
// --dropreplace p removes one, --module-version v and --profile p set
// those directives.
//
// No edit drops the pin of a requirement (its archive URL and digest,
// docs/spec/83-modules.md section 4.4) without saying so: --require
// leaves a line that already states the version as it is and refuses
// another version of a pinned line, and --droprequire, which is asked to
// remove the line, reports the pin that went with it.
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
	var lines []manifestLine
	for i, line := range strings.Split(strings.TrimRight(string(text), "\n"), "\n") {
		lines = append(lines, manifestLine{text: line, number: i + 1})
	}
	var notes []string
	for _, e := range edits {
		switch e.kind {
		case "require":
			if _, err := packageapi.ParseVersion(e.b); err != nil {
				fmt.Fprintf(stderr, "oak mod edit: %v\n", err)
				return 1
			}
			var pinned *manifestLine
			lines, pinned = setRequireDirective(lines, e.a, e.b)
			if pinned != nil {
				fmt.Fprintf(stderr, "oak mod edit: %s\n", pinnedRequireRefusal(manifestPath, *pinned, lines, e.a, e.b))
				return 1
			}
		case "droprequire":
			var dropped []manifestLine
			lines, dropped = dropDirective(lines, "require", e.a)
			for _, line := range dropped {
				if fields := modules.DirectiveFields(line.text); len(fields) > 3 {
					notes = append(notes, fmt.Sprintf("dropped require %s %s with its pin: %s", fields[1], fields[2], strings.Join(fields[3:], " ")))
				}
			}
			lines, _ = dropDirective(lines, "replace", e.a)
		case "replace":
			lines = setDirective(lines, "replace", e.a, fmt.Sprintf("replace %s => %s", e.a, e.b))
		case "dropreplace":
			lines, _ = dropDirective(lines, "replace", e.a)
		case "module-version":
			lines = setDirective(lines, "version", "", "version "+e.a)
		case "profile":
			lines = setDirective(lines, "profile", "", "profile "+e.a)
		}
	}
	texts := make([]string, len(lines))
	for i, line := range lines {
		texts[i] = line.text
	}
	rewritten := strings.Join(texts, "\n") + "\n"
	if _, err := modules.ParseManifest(rewritten); err != nil {
		fmt.Fprintf(stderr, "oak mod edit: the edited manifest does not parse: %v\n", err)
		return 1
	}
	if err := fileutil.Replace(manifestPath, rewritten); err != nil {
		fmt.Fprintf(stderr, "oak mod edit: %v\n", err)
		return 1
	}
	for _, note := range notes {
		fmt.Fprintln(stdout, note)
	}
	fmt.Fprintf(stdout, "rewrote %s\n", manifestPath)
	return 0
}

// setRequireDirective applies --require path@version to the lines of a
// manifest. A line that already requires the path at that version stays
// as it is, with its pin and its comment; the versions are compared as
// the manifest parser reads them, not as text. At another version a line
// that states a path and a version and nothing more has its version set.
// A pinned line (five fields, docs/spec/83-modules.md section 4.4) is not
// rewritten: its digest is of the archive of the version it states, so
// the pin can be neither kept nor guessed, and a requirement that lost
// its pin would be accepted from wherever the cache was filled. That line
// is returned for the refusal; what the edit should do instead is not
// settled (docs/spec/115-tooling.md section 2). A line with any other
// number of fields is left for the parse of the result to refuse. Without
// a line for the path one is appended.
func setRequireDirective(lines []manifestLine, path, version string) ([]manifestLine, *manifestLine) {
	wanted, _ := packageapi.ParseVersion(version)
	for i, existing := range lines {
		fields := modules.DirectiveFields(existing.text)
		if len(fields) < 3 || fields[0] != "require" || fields[1] != path {
			continue
		}
		stated, err := packageapi.ParseVersion(fields[2])
		switch {
		case err == nil && stated == wanted:
			// Already required at this version: nothing to set.
		case len(fields) == 3:
			lines[i] = manifestLine{text: fmt.Sprintf("require %s %s", path, version)}
		case len(fields) == 5:
			return lines, &lines[i]
		}
		return lines, nil
	}
	return append(lines, manifestLine{text: fmt.Sprintf("require %s %s", path, version)}), nil
}

// pinnedRequireRefusal is what `oak mod edit --require path@version` says
// about the pinned line it does not rewrite: the place of the directive in
// oak.mod, as a line and a UTF-16 column
// (docs/spec/15-diagnostics.md section 10), and the two things the author
// of the edit can mean, each with the way to say it. Nothing is written
// when an edit is refused.
func pinnedRequireRefusal(manifestPath string, pinned manifestLine, lines []manifestLine, path, version string) string {
	fields := modules.DirectiveFields(pinned.text)
	indent := pinned.text[:len(pinned.text)-len(strings.TrimLeftFunc(pinned.text, unicode.IsSpace))]
	column := len(utf16.Encode([]rune(indent))) + 1
	unpinned := "drop the requirement first"
	for _, line := range lines {
		if other := modules.DirectiveFields(line.text); len(other) > 1 && other[0] == "replace" && other[1] == path {
			unpinned += ", which drops its replace too, and state that again with --replace"
			break
		}
	}
	return fmt.Sprintf("%s:%d:%d: require %s %s carries the location and digest of its archive, which cannot pin %s; --require does not drop a pin\n"+
		"  to pin %s, replace the line with the one `oak mod pack` printed for that version:\n"+
		"    require %s %s <url> sha256:<64 hex digits>\n"+
		"  to require %s without a pin, %s:\n"+
		"    --droprequire %s --require %s@%s",
		manifestPath, pinned.number, column, path, fields[2], version,
		version, path, version,
		version, unpinned, path, path, version)
}

// setDirective replaces the line `directive key ...` (or the only
// `directive ...` line when key is "") with line, appending when absent.
func setDirective(lines []manifestLine, directive, key, line string) []manifestLine {
	for i, existing := range lines {
		fields := strings.Fields(existing.text)
		if len(fields) == 0 || fields[0] != directive {
			continue
		}
		if key == "" || (len(fields) > 1 && fields[1] == key) {
			lines[i] = manifestLine{text: line}
			return lines
		}
	}
	return append(lines, manifestLine{text: line})
}

// dropDirective removes every `directive key ...` line and returns the
// lines it removed beside those it kept.
func dropDirective(lines []manifestLine, directive, key string) (kept, dropped []manifestLine) {
	for _, existing := range lines {
		fields := strings.Fields(existing.text)
		if len(fields) > 1 && fields[0] == directive && fields[1] == key {
			dropped = append(dropped, existing)
			continue
		}
		kept = append(kept, existing)
	}
	return kept, dropped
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
