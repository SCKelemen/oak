package instanceorder_test

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/internal/instanceorder"
)

const (
	// envOut names a file that takes one line for each row of the table:
	// its name and what a build's front end and emitter say of it. With it
	// set the test counts and does not fail, so the table can be read on a
	// compiler that does not hold it.
	envOut = "OAK_INSTANCEORDER_OUT"
	// envKeep names a directory that takes each row's program, a file or
	// a module's directory under the row's name, for the commands.
	envKeep = "OAK_INSTANCEORDER_KEEP"
)

var codeOf = regexp.MustCompile(`OAK-[A-Z][0-9]+`)

// write writes a row's files under dir and says what to hand a command:
// the one file, or the module's directory.
func write(dir string, row instanceorder.Row) (string, error) {
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return "", err
	}
	for name, text := range row.Files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			return "", err
		}
	}
	if _, one := row.Files["main.oak"]; one {
		return filepath.Join(dir, "main.oak"), nil
	}
	return dir, nil
}

// emitted is what a build's front end and emitter say of one row, "ok" or
// the codes and the first line of the refusal, and the C they emit. The
// emitter's stage makes the check `oak vet` makes, held to what the code
// generator lowers.
func emitted(dir string, row instanceorder.Row) (said, c string) {
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			said = "internal: " + strings.Join(strings.Fields(fmt.Sprint(value)), " ")
			ice.Resume(outer)
		}
	}()
	// A directory of its own for each row: a file given alone is the root
	// package of one file, and is not to stand beside a module's.
	target, err := write(filepath.Join(dir, row.Name), row)
	if err != nil {
		return "internal: " + err.Error(), ""
	}
	comp := compiler.New().WithPackageDir(target)
	if source, one := row.Files["main.oak"]; one {
		comp = compiler.New().WithFile(target, source)
	}
	c, err = comp.EmitC().Get()
	if err != nil {
		first := strings.Join(strings.Fields(strings.SplitN(err.Error(), "\n", 2)[0]), " ")
		for _, line := range strings.Split(err.Error(), "\n") {
			if codeOf.MatchString(line) {
				first = strings.Join(strings.Fields(line), " ")
				break
			}
		}
		return "refused: " + strings.Join(codeOf.FindAllString(err.Error(), 4), ",") + " " + strings.ReplaceAll(first, dir+string(filepath.Separator), ""), ""
	}
	return "ok", c
}

// lines is an emitted C text as the set of its lines, without the
// comments that name a line of the source: declarations in another order
// stand on other lines, and emit the same program.
func lines(c string) string {
	var kept []string
	for _, line := range strings.Split(c, "\n") {
		if !strings.HasPrefix(line, "// @source:") {
			kept = append(kept, line)
		}
	}
	sort.Strings(kept)
	return strings.Join(kept, "\n")
}

// TestAnInstanceIsReadAsItIsInEveryOrderOfItsDeclarations holds the
// table (docs/spec/20-types.md section 12.1): a build's front end accepts
// every program in every order of its declarations, of the declarations
// of a module of the file and of the files of its package, and emits for
// each the lines it emits for the group's canonical order. The lines are
// the built program: what a row gives where it is built, every other
// order of it gives.
func TestAnInstanceIsReadAsItIsInEveryOrderOfItsDeclarations(t *testing.T) {
	rows := instanceorder.Rows()
	keep := os.Getenv(envKeep)
	out := os.Getenv(envOut)
	dir := t.TempDir()
	said := map[string]string{}
	text := map[string]string{}
	for _, row := range rows {
		if keep != "" {
			if _, err := write(filepath.Join(keep, row.Name), row); err != nil {
				t.Fatal(err)
			}
		}
		verdict, c := emitted(dir, row)
		said[row.Name], text[row.Name] = verdict, lines(c)
	}
	counts := map[string]int{}
	names, groups := instanceorder.Groups(rows)
	for _, name := range names {
		group := groups[name]
		var canonical instanceorder.Row
		refused := 0
		for _, row := range group {
			if row.Order == row.Canonical {
				canonical = row
			}
			if said[row.Name] != "ok" {
				refused++
			}
		}
		switch {
		case said[canonical.Name] != "ok":
			counts["groups REFUSED in their canonical order"]++
			if out == "" {
				t.Errorf("%s: refused in its canonical order: %s\n%s", canonical.Name, said[canonical.Name], source(canonical))
			}
			continue
		case refused != 0:
			counts["groups accepted in some orders and REFUSED in others"]++
		default:
			counts["groups accepted in every order"]++
		}
		differ := 0
		for _, row := range group {
			switch {
			case said[row.Name] != "ok":
				counts["rows REFUSED where the canonical order is accepted"]++
				if out == "" {
					t.Errorf("%s: %s, and the same program is accepted in the order %s\n%s", row.Name, said[row.Name], row.Canonical, source(row))
				}
			case text[row.Name] != text[canonical.Name]:
				differ++
				if out == "" {
					t.Errorf("%s: the emitted C is not the lines emitted for the order %s\n%s", row.Name, row.Canonical, source(row))
				}
			default:
				counts["rows accepted, with the C of the canonical order"]++
			}
		}
		if differ != 0 {
			counts["groups whose emitted C DIFFERS by the order"]++
		}
	}
	classes := make([]string, 0, len(counts))
	for class := range counts {
		classes = append(classes, class)
	}
	sort.Strings(classes)
	for _, class := range classes {
		t.Logf("%5d %s", counts[class], class)
	}
	if out != "" {
		var report strings.Builder
		for _, row := range rows {
			fmt.Fprintf(&report, "%s\t%s\n", row.Name, said[row.Name])
		}
		if err := os.WriteFile(out, []byte(report.String()), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}

// source is a row's program, its files in the order of their names, which
// is the order a package's files are read in.
func source(row instanceorder.Row) string {
	var names []string
	for name := range row.Files {
		if name != "oak.mod" {
			names = append(names, name)
		}
	}
	sort.Strings(names)
	var out strings.Builder
	for _, name := range names {
		if len(names) > 1 {
			out.WriteString("-- " + name + "\n")
		}
		out.WriteString(row.Files[name])
	}
	return out.String()
}
