package pkgreach

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestCellsAreWellFormed holds the table to its own shape: a cell has one
// name, a program one role, and every program is a module with a root.
// The compiler's test of the rule reads the same table
// (compiler/package_reach_test.go).
func TestCellsAreWellFormed(t *testing.T) {
	names := map[string]bool{}
	programs := 0
	for _, cell := range Cells() {
		if cell.Kind == "" || cell.Position == "" {
			t.Errorf("a cell without a kind or a position: %+v", cell)
		}
		if names[cell.Name()] {
			t.Errorf("two cells are named %s", cell.Name())
		}
		names[cell.Name()] = true
		roles := map[string]bool{}
		for _, program := range cell.Programs {
			programs++
			switch program.Role {
			case "reach", "own", "absent", "control":
			default:
				t.Errorf("%s: unknown role %q", cell.Name(), program.Role)
			}
			if roles[program.Role] {
				t.Errorf("%s: two programs of the role %s", cell.Name(), program.Role)
			}
			roles[program.Role] = true
			if program.Files["oak.mod"] != Manifest || program.Files["main.oak"] == "" {
				t.Errorf("%s/%s: no manifest or no root file", cell.Name(), program.Role)
			}
			if program.Role == "absent" && (program.Builds || program.Code != "") {
				t.Errorf("%s: the absent program states an outcome of its own", cell.Name())
			}
			if program.Role == "reach" && program.Builds {
				t.Errorf("%s: a reach that builds is a control", cell.Name())
			}
			for path, text := range program.Files {
				if strings.Contains(text, "\t") || !strings.HasSuffix(text, "\n") {
					t.Errorf("%s/%s/%s: a tab, or no final newline", cell.Name(), program.Role, path)
				}
			}
		}
		if roles["reach"] && !roles["absent"] {
			if reach, _ := cell.Program("reach"); reach.Code == "" {
				t.Errorf("%s: a reach with neither a code nor an absent program to be held to", cell.Name())
			}
		}
	}
	if len(names) < 60 || programs < 120 {
		t.Errorf("%d cells and %d programs: the table lost some", len(names), programs)
	}
}

// TestWriteDirectories writes every program as a module directory under
// OAK_PACKAGE_REACH_DIR, as <cell>/<role>/, so that the oak command can be
// run on them by hand: `oak vet`, `oak build`, `oak build --native`,
// `oak prove` and, for a test build, `oak test`. It is skipped without the
// variable.
func TestWriteDirectories(t *testing.T) {
	root := os.Getenv("OAK_PACKAGE_REACH_DIR")
	if root == "" {
		t.Skip("OAK_PACKAGE_REACH_DIR is not set")
	}
	var index strings.Builder
	for _, cell := range Cells() {
		for _, program := range cell.Programs {
			dir := filepath.Join(root, filepath.FromSlash(cell.Name()), program.Role)
			for _, path := range program.Paths() {
				file := filepath.Join(dir, filepath.FromSlash(path))
				if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(file, []byte(program.Files[path]), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			want := "refused"
			if program.Builds {
				want = "builds 42"
			}
			if program.Code != "" {
				want += " " + program.Code
			}
			build := "build"
			if program.Tests {
				build = "test"
			}
			index.WriteString(strings.Join([]string{cell.Name() + "/" + program.Role, cell.Kind, cell.Position, program.Role, build, want, program.Left}, "\t") + "\n")
		}
	}
	if err := os.WriteFile(filepath.Join(root, "index.tsv"), []byte(index.String()), 0o644); err != nil {
		t.Fatal(err)
	}
}
