package checkedagain

import (
	"strings"
	"testing"
)

// TestRowsAreNamedOnceAndStateATwin holds the table to its own shape: a
// row has one name, in lower case, since a row's program is kept in a
// file and a file system need not tell the case of a letter; it states a
// twin that is another text, or the code it is refused with; every kind
// stands with every rewrite a program writes, and some with the library's.
func TestRowsAreNamedOnceAndStateATwin(t *testing.T) {
	rows := Rows()
	names := map[string]bool{}
	rewrites := map[string]map[string]bool{}
	for _, row := range rows {
		if row.Name != strings.ToLower(row.Name) || strings.ContainsAny(row.Name, " /") {
			t.Errorf("%s: a row's name is in lower case, without a space or a slash", row.Name)
		}
		if names[row.Name] {
			t.Errorf("%s: named twice", row.Name)
		}
		names[row.Name] = true
		if row.Name != row.Kind+"."+row.Place+"."+row.Rewrite {
			t.Errorf("%s: the name is the kind, the place and the rewrite", row.Name)
		}
		if row.Refused != "" {
			if row.Twin != "" {
				t.Errorf("%s: a row that is no program has no twin", row.Name)
			}
			continue
		}
		if row.Twin == "" || (row.Twin == row.Source && row.TwinPackage == row.Package) {
			t.Errorf("%s: the twin is the program written another way", row.Name)
		}
		if (row.Place == "package") != (row.Package != "") || (row.Package != "") != (row.TwinPackage != "") {
			t.Errorf("%s: a row at the place package, and no other, states the package it imports and its twin's", row.Name)
		}
		if rewrites[row.Kind] == nil {
			rewrites[row.Kind] = map[string]bool{}
		}
		rewrites[row.Kind][row.Rewrite] = true
	}
	library := 0
	for kind, seen := range rewrites {
		for _, rewrite := range Rewrites {
			switch {
			case rewrite == "library" && seen[rewrite]:
				library++
			case rewrite != "library" && !seen[rewrite]:
				t.Errorf("%s: no row with the rewrite %s", kind, rewrite)
			}
		}
	}
	if library == 0 {
		t.Error("no row has the standard library as its only rewrite")
	}
}
