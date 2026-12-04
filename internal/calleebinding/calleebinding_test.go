package calleebinding

import (
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

// The table has a row for every spelling under every kind of declaration.
func TestRowsCoverEverySpellingAndKind(t *testing.T) {
	rows := Rows()
	spellings, kinds := map[string]int{}, map[Kind]int{}
	families := map[string]map[string]bool{}
	for _, row := range rows {
		spellings[row.Spelling.Name+row.Spelling.Form]++
		kinds[row.Kind]++
		if families[row.Spelling.Family] == nil {
			families[row.Spelling.Family] = map[string]bool{}
		}
		families[row.Spelling.Family][row.Spelling.Name+row.Spelling.Form] = true
	}
	for _, spelling := range Spellings() {
		if spellings[spelling.Name+spelling.Form] == 0 {
			t.Errorf("%s has no row", spelling.Name+spelling.Form)
		}
	}
	for _, kind := range Kinds() {
		if kinds[kind] == 0 {
			t.Errorf("no row declares %s", kind)
		}
		if KindDescriptions[kind] == "" {
			t.Errorf("%s has no description", kind)
		}
	}
	for family, names := range families {
		t.Logf("%s: %d spellings", family, len(names))
	}
	t.Logf("%d rows of %d spellings under %d kinds of declaration", len(rows), len(spellings), len(kinds))
}

// TestWritePrograms writes the programs of the table for the commands to
// run. OAK_CALLEE_BINDING_LIST names a file of lines `program<TAB>row
// id<TAB>expected`, and OAK_CALLEE_BINDING_WRITE the directory the programs
// go to: a program of one row is the row's own, whose main returns what
// the row gives, and a program of several returns how many of its rows did
// not give the value expected of them.
func TestWritePrograms(t *testing.T) {
	list, dir := os.Getenv("OAK_CALLEE_BINDING_LIST"), os.Getenv("OAK_CALLEE_BINDING_WRITE")
	if list == "" || dir == "" {
		t.Skip("set OAK_CALLEE_BINDING_LIST and OAK_CALLEE_BINDING_WRITE to write the programs of the table")
	}
	byID := map[string]Row{}
	for _, row := range Rows() {
		byID[row.ID()] = row
	}
	text, err := os.ReadFile(list)
	if err != nil {
		t.Fatal(err)
	}
	type batch struct {
		rows     []Row
		expected []int
	}
	batches := map[string]*batch{}
	var order []string
	for _, line := range strings.Split(strings.TrimSpace(string(text)), "\n") {
		cells := strings.Split(line, "\t")
		if len(cells) != 3 {
			t.Fatalf("a line of %s has %d cells, want 3: %q", list, len(cells), line)
		}
		row, known := byID[cells[1]]
		if !known {
			t.Fatalf("%s names the row %q, which the table lacks", list, cells[1])
		}
		if batches[cells[0]] == nil {
			batches[cells[0]] = &batch{}
			order = append(order, cells[0])
		}
		expected, _ := strconv.Atoi(cells[2])
		b := batches[cells[0]]
		if !Compatible(b.rows, row) {
			t.Fatalf("%s: the row %s cannot stand in one program with the rows before it", cells[0], cells[1])
		}
		b.rows, b.expected = append(b.rows, row), append(b.expected, expected)
	}
	for _, name := range order {
		b := batches[name]
		source := Program(b.rows, b.expected)
		if len(b.rows) == 1 {
			source = b.rows[0].Source(AsWritten)
		}
		if err := os.WriteFile(filepath.Join(dir, name+".oak"), []byte(source), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	t.Logf("%d programs written to %s", len(order), dir)
}
