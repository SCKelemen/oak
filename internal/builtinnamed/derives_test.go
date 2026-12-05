package builtinnamed

import (
	"strings"
	"testing"
)

// TestDeriveRowsAreNamedOnceAndDifferFromTheirReadingsByTheDeclaration
// holds the derive table to its own description: a row has one name, its
// reading is its program with the declaration under a name of its own,
// and neither program uses the declaration, so the first line of the
// program (the second of a formatter, which imports the library first) is
// all that names it.
func TestDeriveRowsAreNamedOnceAndDifferFromTheirReadingsByTheDeclaration(t *testing.T) {
	seen := map[string]bool{}
	rows := DeriveRows()
	for _, row := range rows {
		if seen[row.Name] {
			t.Errorf("%s is the name of two rows", row.Name)
		}
		seen[row.Name] = true
		own := Own(row.Spelling)
		if len(row.Named) != len(row.Reading) {
			t.Errorf("%s: the reading has another length than its row, so its lines and columns are not the row's", row.Name)
			continue
		}
		named := strings.Split(row.Named, "\n")
		reading := strings.Split(row.Reading, "\n")
		differ := 0
		for i := range named {
			if named[i] == reading[i] {
				continue
			}
			differ++
			if !strings.HasPrefix(named[i], row.Spelling+": type = ") || !strings.HasPrefix(reading[i], own+": type = ") {
				t.Errorf("%s: line %d differs and is not the declaration: %q, %q", row.Name, i+1, named[i], reading[i])
			}
		}
		if differ != 1 {
			t.Errorf("%s: %d lines of the reading differ from the row's, and the declaration is one line", row.Name, differ)
		}
		if strings.Count(row.Reading, own) != 1 {
			t.Errorf("%s: the reading writes %s %d times, and the declaration alone names it", row.Name, own, strings.Count(row.Reading, own))
		}
	}
	if len(rows) < 1000 {
		t.Errorf("the derive table has %d rows, fewer than its positions, derives, spellings and kinds give", len(rows))
	}
}
