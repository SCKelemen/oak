package builtinnamed

import "testing"

// TestModuleRowsAreNamedOnceAndStandBesideATwinOfTheSameShape holds the
// module table to its own description: a row has one name, and its twin
// is the same module, file for file and as long, with the declaration
// under a name of its own, so that a refusal of the twin is placed where
// the row's is.
func TestModuleRowsAreNamedOnceAndStandBesideATwinOfTheSameShape(t *testing.T) {
	seen := map[string]bool{}
	rows := append(ModuleRows(), ModuleCycleRows()...)
	for _, row := range rows {
		if seen[row.Name] {
			t.Errorf("%s is the name of two rows", row.Name)
		}
		seen[row.Name] = true
		if len(row.Named) != len(row.Twin) {
			t.Errorf("%s: the twin has %d files and the row %d", row.Name, len(row.Twin), len(row.Named))
			continue
		}
		differ := false
		for name, text := range row.Named {
			twin, has := row.Twin[name]
			if !has {
				t.Errorf("%s: the twin has no file %s", row.Name, name)
				continue
			}
			if len(twin) != len(text) {
				t.Errorf("%s: %s of the twin has another length than the row's, so its lines and columns are not the row's", row.Name, name)
			}
			if twin != text {
				differ = true
			}
		}
		if !differ {
			t.Errorf("%s: the twin is the row's own module", row.Name)
		}
	}
	if len(rows) < 5000 {
		t.Errorf("the module table has %d rows, fewer than its placements, kinds, spellings and positions give", len(rows))
	}
}
