package pkgreach

import (
	"fmt"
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
			case "holds", "fails":
				if program.Theorem != program.Role || program.Holds != (program.Role == "holds") || !program.Builds {
					t.Errorf("%s/%s: the program is not what its role says", cell.Name(), program.Role)
				}
			default:
				t.Errorf("%s: unknown role %q", cell.Name(), program.Role)
			}
			if roles[program.Role] {
				t.Errorf("%s: two programs of the role %s", cell.Name(), program.Role)
			}
			roles[program.Role] = true
			if program.Files["main.oak"] == "" {
				t.Errorf("%s/%s: no root file", cell.Name(), program.Role)
			}
			if manifest, has := program.Files["oak.mod"]; program.Alone == has || (has && manifest != Manifest) {
				t.Errorf("%s/%s: a directory has the manifest, and a file given alone has none", cell.Name(), program.Role)
			}
			if program.Alone && len(program.Files) != 1 {
				t.Errorf("%s/%s: a file given alone is one file", cell.Name(), program.Role)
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
	if len(names) < 112 || programs < 220 {
		t.Errorf("%d cells and %d programs: the table lost some", len(names), programs)
	}
	// Every row of the spliced library's names has its twenty programs:
	// three kinds of declaration and a function of either kind called by
	// uniform call syntax, a file alone and a directory, a true theorem
	// and a false one. A row of the testing library has three more, the
	// test builds of a package whose own file declares the name.
	want := 0
	for _, row := range SplicedNames() {
		want += 10
		if row.Import == "testing" {
			want += 3
		}
	}
	if cells := len(spliced()); cells != want {
		t.Errorf("%d rows of spliced names and %d cells, want %d", len(SplicedNames()), cells, want)
	}
}

// TestWriteDirectories writes every program as a module directory under
// OAK_PACKAGE_REACH_DIR, as <cell>/<role>/, so that the oak command can be
// run on them by hand: `oak vet`, `oak build`, `oak build --native`,
// `oak prove` and, for a test build, `oak test`. The index beside them has
// a line for each: the directory, the kind, the position, the role, the
// command that builds it, what is owed, what is left, what to give the
// command (`.` or `main.oak`), and the theorem a prover is asked about
// with whether it holds. It is skipped without the variable.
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
				want = fmt.Sprintf("builds %d", program.Value)
			}
			if program.Code != "" {
				want += " " + program.Code
			}
			build := "build"
			if program.Tests {
				build = "test"
			}
			// No field is empty: a shell that splits a line at tabs drops
			// an empty one.
			left, target, theorem := "-", ".", "answer"
			if program.Left != "" {
				left = program.Left
			}
			if program.Alone {
				target = "main.oak"
			}
			if program.Theorem != "" {
				theorem = program.Theorem + " false"
				if program.Holds {
					theorem = program.Theorem + " true"
				}
			}
			index.WriteString(strings.Join([]string{cell.Name() + "/" + program.Role, cell.Kind, cell.Position, program.Role, build, want, left, target, theorem}, "\t") + "\n")
		}
	}
	if err := os.WriteFile(filepath.Join(root, "index.tsv"), []byte(index.String()), 0o644); err != nil {
		t.Fatal(err)
	}
}
