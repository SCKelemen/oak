package builtinnamed

import (
	"strings"
	"testing"
)

// TestRowsAreNamedOnceAndDifferFromTheirTwinsByTheName holds the table to
// its own description: a row has one name, and its twin is its program
// with the name of the declaration replaced.
func TestRowsAreNamedOnceAndDifferFromTheirTwinsByTheName(t *testing.T) {
	seen := map[string]bool{}
	rows := Rows()
	for _, row := range rows {
		if seen[row.Name] {
			t.Errorf("%s is the name of two rows", row.Name)
		}
		seen[row.Name] = true
		if row.Named == row.Twin {
			t.Errorf("%s: the twin is the row's own program", row.Name)
		}
		if len(row.Named) != len(row.Twin) {
			t.Errorf("%s: the twin has another length than its row, so its lines and columns are not the row's", row.Name)
		}
		if !strings.Contains(row.Twin, Own(row.Spelling)) || !strings.Contains(row.Reading, Own(row.Spelling)) {
			t.Errorf("%s: the twin or the reading does not write %s", row.Name, Own(row.Spelling))
		}
		if len(row.Named) != len(row.Reading) {
			t.Errorf("%s: the reading has another length than its row", row.Name)
		}
		if row.Form == AsBuiltin && row.Position != "conversion" && row.Reading != row.Twin {
			t.Errorf("%s: a row written for the builtin is read otherwise than its twin", row.Name)
		}
		if row.Form == AsDeclared && row.Kind != Parameter {
			if got := strings.ReplaceAll(row.Twin, Own(row.Spelling), row.Spelling); got != row.Named {
				t.Errorf("%s: the twin with its name replaced is not the row:\n%s\n---\n%s", row.Name, got, row.Named)
			}
		}
	}
	if len(rows) < 1500 {
		t.Errorf("the table has %d rows, fewer than its kinds, spellings, positions and forms give", len(rows))
	}
}
