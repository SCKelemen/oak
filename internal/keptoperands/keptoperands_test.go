package keptoperands

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// TestRowsAreDistinct holds the table to one row for each rewrite, form,
// operand, position and type, each with a program of its own.
func TestRowsAreDistinct(t *testing.T) {
	rows := Rows()
	if len(rows) == 0 {
		t.Fatal("no rows")
	}
	passes := map[string]int{}
	short := 0
	for _, row := range rows {
		passes[row.Pass]++
		if row.Core {
			short++
		}
		if want := strings.Join([]string{row.Pass, row.Rule, row.Form, row.Kept, row.Position, row.Type}, "."); row.Name != want {
			t.Errorf("%s: not named by its columns, %s", row.Name, want)
		}
	}
	for _, pass := range []string{"integer", "float", "bool", "inline"} {
		if passes[pass] == 0 {
			t.Errorf("no row of the pass %s", pass)
		}
	}
	if short == 0 || short*8 > len(rows) {
		t.Errorf("the short table has %d of %d rows", short, len(rows))
	}
	traps, grouped := 0, 0
	for _, row := range rows {
		if row.Traps {
			traps++
		}
		if row.Group != "" {
			grouped++
		}
	}
	if traps == 0 || grouped == 0 {
		t.Errorf("%d rows stop in a trap and %d give a type's name to a refinement; the table has both", traps, grouped)
	}
	t.Logf("%d rows (%v), %d of them in the short table, %d that stop in a trap, %d in a group of their own", len(rows), passes, short, traps, grouped)
}

// TestProgramStatesBothFunctions holds a row's program to its form: the
// subject, the twin, the exported function that compares them, the closed
// theorem that says they agree, and a main that returns Value.
func TestProgramStatesBothFunctions(t *testing.T) {
	for _, row := range CoreRows() {
		source := row.Program()
		for _, want := range []string{"\npub a1: (", "\nt1: theorem () { a1(", "\nmain: (): i32 {\n  r: i32 = 42\n", "// " + row.Name + "\n"} {
			if !strings.Contains("\n"+source, want) {
				t.Fatalf("%s: the program lacks %q:\n%s", row.Name, want, source)
			}
		}
		// The subject is a function, or a generic one over a parameter
		// that is spelled like a builtin type; the twin of a row that
		// stops is its subject under another name.
		for _, function := range []string{"sub1", "twin1"} {
			if !strings.Contains("\n"+source, "\n"+function+": (") && !strings.Contains("\n"+source, "\n"+function+"[") {
				t.Fatalf("%s: the program lacks %s:\n%s", row.Name, function, source)
			}
		}
		if strings.ContainsAny(source, "$§") {
			t.Fatalf("%s: a placeholder is left in the program:\n%s", row.Name, source)
		}
	}
}

// TestSourceNumbersItsRows holds a program of several rows to one set of
// functions for each, under the row's number.
func TestSourceNumbersItsRows(t *testing.T) {
	rows := CoreRows()
	if len(rows) < 3 {
		t.Fatal("the short table has fewer than three rows")
	}
	source := Source(rows[:3])
	for number := 1; number <= 3; number++ {
		for _, want := range []string{fmt.Sprintf("\nsub%d: (", number), fmt.Sprintf("\ntwin%d: (", number), fmt.Sprintf("\n%s: theorem () {", Theorem(number)), fmt.Sprintf(" ? r | %d\n", number)} {
			if !strings.Contains(source, want) {
				t.Errorf("the program of three rows lacks %q", want)
			}
		}
	}
	if strings.Count(source, "\nmain: (): i32 {") != 1 {
		t.Error("the program of three rows does not have one main")
	}
}

// TestWriteBatches writes programs of several rows each under the
// directory that OAK_KEPTOPERANDS_KEEP names, as the file that
// OAK_KEPTOPERANDS_BATCHES names lists them: one line for each row, the
// name of its program, a tab and the name of the row, in the order the
// rows are numbered in. It is skipped without the two variables.
func TestWriteBatches(t *testing.T) {
	dir, list := os.Getenv("OAK_KEPTOPERANDS_KEEP"), os.Getenv("OAK_KEPTOPERANDS_BATCHES")
	if dir == "" || list == "" {
		t.Skip("OAK_KEPTOPERANDS_KEEP and OAK_KEPTOPERANDS_BATCHES name no directory and no list")
	}
	text, err := os.ReadFile(list)
	if err != nil {
		t.Fatal(err)
	}
	byName := map[string]Row{}
	for _, row := range Rows() {
		byName[row.Name] = row
	}
	var order []string
	batches := map[string][]Row{}
	for _, line := range strings.Split(strings.TrimSpace(string(text)), "\n") {
		batch, name, found := strings.Cut(line, "\t")
		row, known := byName[name]
		if !found || !known {
			t.Fatalf("%s: the line %q names no row", list, line)
		}
		if len(batches[batch]) == 0 {
			order = append(order, batch)
		} else if first := batches[batch][0]; first.Group != row.Group || first.Traps || row.Traps {
			t.Fatalf("%s: %s and %s share no program: a row that stops in a trap stands alone, and a row shares a program with rows of its group", list, first.Name, row.Name)
		}
		batches[batch] = append(batches[batch], row)
	}
	if err := os.MkdirAll(filepath.Join(dir, "batches"), 0o755); err != nil {
		t.Fatal(err)
	}
	for _, batch := range order {
		if err := os.WriteFile(filepath.Join(dir, "batches", batch+".oak"), []byte(Source(batches[batch])), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	t.Logf("wrote %d programs to %s", len(order), filepath.Join(dir, "batches"))
}

// TestWriteRows writes every row's program under the directory that
// OAK_KEPTOPERANDS_KEEP names, or the rows that OAK_KEPTOPERANDS_ROWS
// matches, with a list of the rows and their columns, for a run of the
// lanes from outside the tree. It is skipped without the first variable,
// and where OAK_KEPTOPERANDS_BATCHES asks for programs of several rows
// instead.
func TestWriteRows(t *testing.T) {
	dir := os.Getenv("OAK_KEPTOPERANDS_KEEP")
	if dir == "" || os.Getenv("OAK_KEPTOPERANDS_BATCHES") != "" {
		t.Skip("OAK_KEPTOPERANDS_KEEP names no directory, or OAK_KEPTOPERANDS_BATCHES names a list")
	}
	if err := os.MkdirAll(filepath.Join(dir, "rows"), 0o755); err != nil {
		t.Fatal(err)
	}
	// OAK_KEPTOPERANDS_ROWS is a regular expression: only the rows whose
	// names it matches are written.
	only := regexp.MustCompile(os.Getenv("OAK_KEPTOPERANDS_ROWS"))
	var list strings.Builder
	var rows []Row
	for _, row := range Rows() {
		if only.MatchString(row.Name) {
			rows = append(rows, row)
		}
	}
	for _, row := range rows {
		if err := os.WriteFile(filepath.Join(dir, "rows", row.Name+".oak"), []byte(row.Program()), 0o644); err != nil {
			t.Fatal(err)
		}
		short := ""
		if row.Core {
			short = "short"
		}
		traps := ""
		if row.Traps {
			traps = "traps"
		}
		fmt.Fprintf(&list, "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n", row.Name, row.Pass, row.Rule, row.Form, row.Kept, row.Position, row.Type, short, row.Group, traps)
	}
	if err := os.WriteFile(filepath.Join(dir, "rows.tsv"), []byte(list.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	t.Logf("wrote %d rows to %s", len(rows), dir)
}
