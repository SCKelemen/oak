package keptoperands

import (
	"fmt"
	"os"
	"path/filepath"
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
	t.Logf("%d rows (%v), %d of them in the short table", len(rows), passes, short)
}

// TestProgramStatesBothFunctions holds a row's program to its form: the
// subject, the twin, the exported function that compares them, the closed
// theorem that says they agree, and a main that returns Value.
func TestProgramStatesBothFunctions(t *testing.T) {
	for _, row := range CoreRows() {
		source := row.Program()
		for _, want := range []string{"\nf1: (", "\ng1: (", "\npub a1: (", "\nt1: theorem () { a1(", "\nmain: (): i32 {\n  r: i32 = 42\n", "// " + row.Name + "\n"} {
			if !strings.Contains("\n"+source, want) {
				t.Fatalf("%s: the program lacks %q:\n%s", row.Name, want, source)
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
		for _, want := range []string{fmt.Sprintf("\nf%d: (", number), fmt.Sprintf("\ng%d: (", number), fmt.Sprintf("\n%s: theorem () {", Theorem(number)), fmt.Sprintf(" ? r | %d\n", number)} {
			if !strings.Contains(source, want) {
				t.Errorf("the program of three rows lacks %q", want)
			}
		}
	}
	if strings.Count(source, "\nmain: (): i32 {") != 1 {
		t.Error("the program of three rows does not have one main")
	}
}

// TestWriteRows writes every row's program under the directory that
// OAK_KEPTOPERANDS_KEEP names, with a list of the rows and their columns,
// for a run of the lanes from outside the tree. It is skipped without the
// variable.
func TestWriteRows(t *testing.T) {
	dir := os.Getenv("OAK_KEPTOPERANDS_KEEP")
	if dir == "" {
		t.Skip("OAK_KEPTOPERANDS_KEEP names no directory")
	}
	if err := os.MkdirAll(filepath.Join(dir, "rows"), 0o755); err != nil {
		t.Fatal(err)
	}
	var list strings.Builder
	rows := Rows()
	for _, row := range rows {
		if err := os.WriteFile(filepath.Join(dir, "rows", row.Name+".oak"), []byte(row.Program()), 0o644); err != nil {
			t.Fatal(err)
		}
		short := ""
		if row.Core {
			short = "short"
		}
		fmt.Fprintf(&list, "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n", row.Name, row.Pass, row.Rule, row.Form, row.Kept, row.Position, row.Type, short)
	}
	if err := os.WriteFile(filepath.Join(dir, "rows.tsv"), []byte(list.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	t.Logf("wrote %d rows to %s", len(rows), dir)
}
