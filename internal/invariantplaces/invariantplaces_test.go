package invariantplaces

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The rows are what their names say: one of each name, each a program of
// a root file and a manifest, with the protocol declared where the row
// says the language server shows its lens. The two halves of a row are
// one program but for the bound of the protocol's step.
func TestRows(t *testing.T) {
	broken, kept := Rows(true), Rows(false)
	if len(broken) != 22 || len(kept) != len(broken) {
		t.Fatalf("%d rows broken and %d kept, want 22 of each", len(broken), len(kept))
	}
	seen := map[string]bool{}
	for i, row := range broken {
		if seen[row.Name] {
			t.Errorf("%s: named twice", row.Name)
		}
		seen[row.Name] = true
		for _, file := range []string{"main.oak", "oak.mod", row.Document} {
			if row.Files[file] == "" {
				t.Errorf("%s: no file %s", row.Name, file)
			}
		}
		if lines := strings.Split(row.Files[row.Document], "\n"); row.Line < 1 || row.Line > len(lines) || !strings.Contains(lines[row.Line-1], "Gate: protocol = {") {
			t.Errorf("%s: line %d of %s does not declare the protocol", row.Name, row.Line, row.Document)
		}
		if row.Checks != row.Reads {
			t.Errorf("%s: checks %v and reads %v: a row's own program holds the theorem as the invariant, or does not check", row.Name, row.Checks, row.Reads)
		}
		other := kept[i]
		if other.Name != row.Name || other.Target != row.Target || other.Protocol != row.Protocol || len(other.Files) != len(row.Files) {
			t.Errorf("%s: the kept half is %s, %s %s, %d files", row.Name, other.Name, other.Target, other.Protocol, len(other.Files))
			continue
		}
		for name, text := range row.Files {
			if want := strings.ReplaceAll(text, "data.n < u8(5)", "data.n < u8(3)"); other.Files[name] != want {
				t.Errorf("%s: %s of the kept half is not the broken half's with the step's bound at 3", row.Name, name)
			}
		}
	}
	checks := 0
	for _, row := range broken {
		if row.Checks {
			checks++
		}
	}
	if checks != 20 {
		t.Errorf("%d rows check, want 20: every row but the two that write the types with no qualifier and no import that binds them", checks)
	}
}

// TestWriteTheRows writes the rows under the directory that
// OAK_INVARIANTPLACES_DIR names, each half of a row in a directory of its
// own (`<row>/broken`, `<row>/kept`), with `rows.tsv`: the row, its
// program and protocol, the document and the line of the lens, and what
// the row says of the prover. It is for a run of the commands over the
// rows from outside the tree, and is skipped without the variable.
func TestWriteTheRows(t *testing.T) {
	dir := os.Getenv("OAK_INVARIANTPLACES_DIR")
	if dir == "" {
		t.Skip("OAK_INVARIANTPLACES_DIR names no directory")
	}
	var index strings.Builder
	for _, half := range []struct {
		name   string
		broken bool
	}{{"broken", true}, {"kept", false}} {
		for _, row := range Rows(half.broken) {
			for name, text := range row.Files {
				path := filepath.Join(dir, row.Name, half.name, filepath.FromSlash(name))
				if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			if !half.broken {
				continue
			}
			arguments := []string{fmt.Sprintf("%s %s %v", row.Target, row.Protocol, row.Reads)}
			for _, other := range row.Others {
				arguments = append(arguments, fmt.Sprintf("%s %s %v", other.Target, other.Protocol, other.Reads))
			}
			fmt.Fprintf(&index, "%s\t%s\t%v\t%s\t%d\t%v\t%s\n", row.Name, row.What, row.Checks, row.Document, row.Line, row.InPackage, strings.Join(arguments, "; "))
		}
	}
	if err := os.WriteFile(filepath.Join(dir, "rows.tsv"), []byte(index.String()), 0o644); err != nil {
		t.Fatal(err)
	}
}
