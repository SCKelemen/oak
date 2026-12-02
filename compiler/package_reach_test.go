package compiler

import (
	"errors"
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/pkgreach"
)

// A package names nothing of the package that imports it
// (docs/spec/83-modules.md section 3.4).
//
// The program the checker reads is one flat tree, and the root package's
// members stand in it under the names the program gave them. A name that
// another package wrote and did not bind was left as written and met the
// root's: an imported package called the root's function, read and wrote
// its binding, named its types, its interface and its tag schema, and a
// variant named by its label alone took a sum type from anywhere in the
// program. The programs are generated (internal/pkgreach): for each kind
// of declaration and each position that names one, the program where only
// the root declares it is refused exactly as the program where nobody
// does, and the program where the package has its own builds and gives
// what its own gives, whatever the root declares under the name.

// packageReachErrors compiles a generated program as `oak vet` checks it,
// and returns its errors, each as its code, its file in the module, its
// position and its text. A program that is accepted has none.
func packageReachErrors(t *testing.T, program pkgreach.Program) []string {
	t.Helper()
	root := writeModule(t, program.Files)
	_, err := New().WithPackageDir(root).WithTestFiles(program.Tests).WithCodegenChecks().Check().Get()
	if err == nil {
		return nil
	}
	var refusal *DiagnosticError
	if !errors.As(err, &refusal) {
		t.Fatalf("the program failed without diagnostics: %v", err)
	}
	// The directory is the test's, and it is spelled two ways where the
	// temporary directory is a link.
	resolved, _ := filepath.EvalSymlinks(root)
	var out []string
	for _, d := range refusal.Diagnostics {
		if d == nil || d.Severity != diagnostic.SeverityError {
			continue
		}
		file := d.File
		for _, prefix := range []string{root, resolved} {
			if prefix != "" {
				file = strings.TrimPrefix(file, prefix+string(filepath.Separator))
			}
		}
		title := d.Title
		for _, prefix := range []string{root, resolved} {
			if prefix != "" {
				title = strings.ReplaceAll(title, prefix+string(filepath.Separator), "")
			}
		}
		out = append(out, fmt.Sprintf("%s %s:%d:%d %s", d.Code, filepath.ToSlash(file), d.Range.Start.Line+1, d.Range.Start.Character+1, title))
	}
	if len(out) == 0 {
		t.Fatalf("the program was refused without an error: %v", err)
	}
	return out
}

func TestAPackageNamesNothingOfItsImporter(t *testing.T) {
	for _, cell := range pkgreach.Cells() {
		cell := cell
		t.Run(cell.Name(), func(t *testing.T) {
			// What the package gets when nobody declares the name.
			var absent []string
			if program, has := cell.Program("absent"); has {
				absent = packageReachErrors(t, program)
				if len(absent) == 0 {
					t.Fatalf("the program in which nobody declares the name was accepted")
				}
			}
			for _, program := range cell.Programs {
				program := program
				if program.Role == "absent" {
					continue
				}
				t.Run(program.Role, func(t *testing.T) {
					if program.Left != "" {
						// Reported, and held to nothing: the table says
						// what the compiler still does and who repairs it.
						t.Logf("left: %s", program.Left)
						return
					}
					errs := packageReachErrors(t, program)
					if program.Builds {
						if len(errs) != 0 {
							t.Fatalf("refused:\n  %s", strings.Join(errs, "\n  "))
						}
						comp := func() Compilation { return New().WithPackageDir(writeModule(t, program.Files)) }
						checkOnEveryLane(t, "reach", comp, int64(program.Value), program.CompiledOnly)
						return
					}
					if len(errs) == 0 {
						t.Fatalf("accepted: the package names a declaration it neither declares nor imports")
					}
					if program.Code != "" && !strings.HasPrefix(errs[0], program.Code+" ") {
						t.Errorf("refused with\n  %s\nwant %s first", strings.Join(errs, "\n  "), program.Code)
					}
					if absent != nil && strings.Join(errs, "\n") != strings.Join(absent, "\n") {
						t.Errorf("refused with\n  %s\nwhere nobody declares the name the package gets\n  %s", strings.Join(errs, "\n  "), strings.Join(absent, "\n  "))
					}
				})
			}
		})
	}
}
