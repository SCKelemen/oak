package compiler

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/instanceorder"
)

// An instance of a generic type is the type it is under every order of
// the declarations that make it: a package has one scope, and the order
// of its declarations and of its files is free
// (docs/spec/83-modules.md section 2). The table is
// internal/instanceorder: each program in every order of its top-level
// declarations, of the declarations of a module of the file, and of the
// two files of a package. Its own test holds that every order is accepted
// and emits the lines of the canonical order; this one builds the two
// ends of each group, the canonical order and the order with the holder
// first, and runs them: each gives what the program states.
//
// `oak vet` refused a program whose holder, a record's field, a sum's
// payload or an element, stood above a generic refinement that a generic
// record's field hands a parameter to, and accepted it with the refinement
// declared first (typechecker/refinement_templates.go, declareWhereNamed).
func TestAnInstanceGivesItsValueInEveryOrderOfItsDeclarations(t *testing.T) {
	built := 0
	for _, row := range instanceorder.Rows() {
		if row.Order != row.Canonical && !row.HolderFirst() {
			continue
		}
		built++
		t.Run(row.Name, func(t *testing.T) {
			t.Parallel()
			root := writeModule(t, row.Files)
			comp := New().WithPackageDir(root)
			if source, one := row.Files["main.oak"]; one {
				// A file given to a command is the root package of one
				// file (internal/pkgargs).
				comp = New().WithFile(filepath.Join(root, "main.oak"), source)
			}
			name := "instanceorder_" + strings.NewReplacer(".", "_", "-", "_").Replace(row.Name)
			if _, code, abnormal := buildAndRunFrom(t, name, comp); abnormal || code != row.Gives {
				t.Errorf("built to exit=(%d, abnormal=%v), want %d, which the order %s of the same program gives\n%s",
					code, abnormal, row.Gives, row.Canonical, instanceOrderSource(row))
			}
		})
	}
	if built < 200 {
		t.Errorf("%d programs built: the table held 141 groups, two orders of each, when this was written", built)
	}
}

// instanceOrderSource is a row's program, its files in the order of their
// names, which is the order a package's files are read in.
func instanceOrderSource(row instanceorder.Row) string {
	return declarationOrderSource(row.Files)
}
