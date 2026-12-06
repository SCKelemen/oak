package instanceorder

import (
	"strings"
	"testing"
)

// TestRowsStandBesideTheirReorderedTwins holds the table to its own
// shape: a row has one name, in lower case, since a row's program is kept
// in a file and a file system need not tell the case of a letter; a group
// is one program in at least two orders, its canonical order among them
// and the order with the holder first; and the rows of a group differ in
// the order of their declarations, or of their files, and in nothing
// else.
func TestRowsStandBesideTheirReorderedTwins(t *testing.T) {
	rows := Rows()
	names := map[string]bool{}
	for _, row := range rows {
		if row.Name != strings.ToLower(row.Name) || strings.ContainsAny(row.Name, " /") {
			t.Errorf("%s: a row's name is in lower case, without a space or a slash", row.Name)
		}
		if names[row.Name] {
			t.Errorf("%s: named twice", row.Name)
		}
		names[row.Name] = true
		if row.Name != row.Group()+"."+row.Order {
			t.Errorf("%s: the name is the kind, the place, the mode and the order", row.Name)
		}
		_, one := row.Files["main.oak"]
		_, module := row.Files["oak.mod"]
		if one == module || (one && len(row.Files) != 1) || (module && len(row.Files) != 3) {
			t.Errorf("%s: a row is one file, or the two files of a module's root package", row.Name)
		}
	}
	groupNames, groups := Groups(rows)
	for _, name := range groupNames {
		group := groups[name]
		if len(group) < 2 {
			t.Errorf("%s: a group is a program in more than one order", name)
		}
		canonical, holderFirst := 0, 0
		lines := map[string]bool{}
		for _, row := range group {
			if row.Canonical != group[0].Canonical || row.Gives != group[0].Gives {
				t.Errorf("%s: the rows of a group state one canonical order and one value", row.Name)
			}
			if row.Order == row.Canonical {
				canonical++
			}
			if row.HolderFirst() {
				holderFirst++
			}
			lines[sortedLines(row)] = true
		}
		if canonical != 1 || holderFirst != 1 {
			t.Errorf("%s: %d rows in the canonical order and %d with the holder first, want one of each", name, canonical, holderFirst)
		}
		if len(lines) != 1 && group[0].Place != "files" {
			t.Errorf("%s: the rows of a group are the same lines in another order", name)
		}
	}
	if len(groupNames) < 100 {
		t.Errorf("%d groups: the table held 141 when this was written", len(groupNames))
	}
}

// sortedLines is a row's program as the set of its lines.
func sortedLines(row Row) string {
	var lines []string
	for _, text := range row.Files {
		lines = append(lines, strings.Split(text, "\n")...)
	}
	for i := range lines {
		for j := i + 1; j < len(lines); j++ {
			if lines[j] < lines[i] {
				lines[i], lines[j] = lines[j], lines[i]
			}
		}
	}
	return strings.Join(lines, "\n")
}
