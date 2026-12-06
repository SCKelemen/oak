package checkedagain_test

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/checkedagain"
	"github.com/SCKelemen/oak/internal/ice"
)

const (
	// envOut names a file that takes one line for each row of the table:
	// its name, and what `oak vet` and a build's front end and emitter
	// say of the program and of its twin. With it set the test counts and
	// does not fail, so the table can be read on a compiler that does not
	// hold it.
	envOut = "OAK_CHECKEDAGAIN_OUT"
	// envKeep names a directory that takes each row's program and its
	// twin, for the commands.
	envKeep = "OAK_CHECKEDAGAIN_KEEP"
)

var codeOf = regexp.MustCompile(`OAK-[A-Z][0-9]+`)

// firstLine is the first line of an error that names a code, without the
// directory.
func firstLine(err error, dir string) string {
	first := ""
	for _, line := range strings.Split(err.Error(), "\n") {
		line = strings.Join(strings.Fields(line), " ")
		if line == "" {
			continue
		}
		if first == "" {
			first = line
		}
		if codeOf.MatchString(line) {
			first = line
			break
		}
	}
	return strings.ReplaceAll(first, dir+string(filepath.Separator), "")
}

// writeModule writes a row at the place package as the module it is: the
// file that names the module, the file of the root, and the one file of
// the package the root imports, in its directory.
func writeModule(dir, root, imported string) error {
	if err := os.MkdirAll(filepath.Join(dir, checkedagain.Imported), 0o755); err != nil {
		return err
	}
	files := map[string]string{
		"oak.mod":  "module " + checkedagain.Module + "\noak 0.1.0\n",
		"main.oak": root,
		filepath.Join(checkedagain.Imported, checkedagain.Imported+".oak"): imported,
	}
	for name, text := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			return err
		}
	}
	return nil
}

// verdict is what a build's front end and emitter say of one program:
// "ok"; "refused: " and the first error, which is the one `oak vet` gives
// where the check both make refuses the program; or "internal: " and the
// compiler's own failure, which is what the check after a rewrite ends in
// when it refuses. With imported, the program is the root of a module
// and imported the package it imports.
func verdict(dir, source, imported string) (said string) {
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			said = "internal: " + strings.ReplaceAll(strings.Join(strings.Fields(fmt.Sprint(value)), " "), dir+string(filepath.Separator), "")
			ice.Resume(outer)
		}
	}()
	path := filepath.Join(dir, "main.oak")
	comp := compiler.New().WithFile(path, source)
	if imported != "" {
		// A directory of its own: a file given alone is the root package
		// of one file, and is not to stand beside a module's.
		module := filepath.Join(dir, "module")
		if err := writeModule(module, source, imported); err != nil {
			return "internal: " + err.Error()
		}
		comp = compiler.New().WithPackageDir(module)
	} else if err := os.WriteFile(path, []byte(source), 0o644); err != nil {
		return "internal: " + err.Error()
	}
	// The emitter's stage makes the check `oak vet` makes, held to what the
	// code generator lowers, then the rewrites and the check after them
	// (compiler/compilation.go), and then lowers and emits.
	if _, err := comp.EmitC().Get(); err != nil {
		return "refused: " + firstLine(err, dir)
	}
	return "ok"
}

// TestABuildChecksEveryRowAgainAsItWasChecked holds the table
// (docs/spec/90-backend.md section 16a): every program of it is accepted
// by a build's front end, the check after its rewrites included, and
// emitted, as its twin is, whatever the first check took out of the tree
// or wrote into it, in every place and with every rewrite, the standard
// library's own among them. And the forms that only a check writes are no
// programs: each is refused where it is written, with its code.
func TestABuildChecksEveryRowAgainAsItWasChecked(t *testing.T) {
	rows := checkedagain.Rows()
	keep := os.Getenv(envKeep)
	out := os.Getenv(envOut)
	dir := t.TempDir()
	type line struct {
		row           checkedagain.Row
		program, twin string
	}
	lines := make([]line, len(rows))
	counts := map[string]int{}
	for i, row := range rows {
		if keep != "" {
			name := strings.ReplaceAll(row.Name, ".", "--")
			switch {
			case row.Package != "":
				// A module is kept as a directory, and its twin as another.
				if err := writeModule(filepath.Join(keep, name), row.Source, row.Package); err != nil {
					t.Fatal(err)
				}
				if err := writeModule(filepath.Join(keep, name+".twin"), row.Twin, row.TwinPackage); err != nil {
					t.Fatal(err)
				}
			default:
				if err := os.WriteFile(filepath.Join(keep, name+".oak"), []byte(row.Source), 0o644); err != nil {
					t.Fatal(err)
				}
				if row.Twin != "" {
					if err := os.WriteFile(filepath.Join(keep, name+".twin.oak"), []byte(row.Twin), 0o644); err != nil {
						t.Fatal(err)
					}
				}
			}
		}
		lines[i] = line{row: row, program: verdict(dir, row.Source, row.Package)}
		if row.Refused != "" {
			if strings.HasPrefix(lines[i].program, "refused: ") && strings.Contains(lines[i].program, row.Refused) {
				counts["a form only a check writes, refused where it is written"]++
				continue
			}
			counts["a form only a check writes, NOT refused with its code"]++
			if out == "" {
				t.Errorf("%s: want a refusal with %s, got %s\n%s", row.Name, row.Refused, lines[i].program, row.Source)
			}
			continue
		}
		lines[i].twin = verdict(dir, row.Twin, row.TwinPackage)
		switch {
		case lines[i].program == "ok" && lines[i].twin == "ok":
			counts["accepted, as its twin"]++
		case lines[i].twin != "ok":
			counts["the TWIN is not accepted"]++
			if out == "" {
				t.Errorf("%s: the twin is not accepted: %s\n%s", row.Name, lines[i].twin, row.Twin)
			}
		case strings.HasPrefix(lines[i].program, "internal: "):
			counts["REFUSED by the compiler's own failure where the twin is accepted"]++
			if out == "" {
				t.Errorf("%s: %s\n%s", row.Name, lines[i].program, row.Source)
			}
		default:
			counts["REFUSED where the twin is accepted"]++
			if out == "" {
				t.Errorf("%s: %s\n%s", row.Name, lines[i].program, row.Source)
			}
		}
	}
	classes := make([]string, 0, len(counts))
	for class := range counts {
		classes = append(classes, class)
	}
	sort.Strings(classes)
	for _, class := range classes {
		t.Logf("%4d rows: %s", counts[class], class)
	}
	if out != "" {
		var text strings.Builder
		for _, l := range lines {
			fmt.Fprintf(&text, "%s\t%s\t%s\n", l.row.Name, l.program, l.twin)
		}
		if err := os.WriteFile(out, []byte(text.String()), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}
