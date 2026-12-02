package compiler

import (
	"errors"
	"fmt"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/pkgreach"
	"github.com/SCKelemen/oak/stdlib"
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

// The spliced bootstrap library is the other package beside the root in
// the flat program (section 9), and the rule holds for it from the other
// side: a float intrinsic it calls and a compiler-known library it names a
// member of are the language's, whatever the program declares under the
// name. A program that declared `is_nan` was what the testing library's
// test_ulp_distance_f64 called. Those programs are a file given alone and
// a directory, each with a true theorem and a false twin.

// packageReachCompilation is a generated program as a command is given
// it: a package directory, or its one file alone.
func packageReachCompilation(t *testing.T, program pkgreach.Program) (comp Compilation, root string) {
	t.Helper()
	if program.Alone {
		return New().WithSource("main.oak", program.Files["main.oak"]), ""
	}
	root = writeModule(t, program.Files)
	return New().WithPackageDir(root).WithTestFiles(program.Tests), root
}

// packageReachErrors compiles a generated program as `oak vet` checks it,
// and returns its errors, each as its code, its file in the module, its
// position and its text. A program that is accepted has none.
func packageReachErrors(t *testing.T, program pkgreach.Program) []string {
	t.Helper()
	comp, root := packageReachCompilation(t, program)
	_, err := comp.WithCodegenChecks().Check().Get()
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
						if program.Role == "fails" {
							// The twin with the false theorem is the same
							// program to every lane that runs it.
							return
						}
						comp := func() Compilation {
							comp, _ := packageReachCompilation(t, program)
							return comp.WithTestFiles(false)
						}
						if !program.HostLinked {
							checkOnEveryLane(t, "reach", comp, int64(program.Value), program.CompiledOnly)
							return
						}
						// The program imports the testing library, whose
						// host only `oak test` links into a native build.
						if got := interpretCheckedCompilation(t, comp()); got != int64(program.Value) {
							t.Errorf("interpreted %d, want %d", got, program.Value)
						}
						if _, code, abnormal := buildAndRunFrom(t, "reach", comp()); abnormal || code != program.Value {
							t.Errorf("compiled exit=(%d, abnormal=%v), want %d", code, abnormal, program.Value)
						}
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

// The rows of the spliced library's names (pkgreach.SplicedNames) are
// every name the spliced texts take from the language: each float
// intrinsic one of them calls, and each compiler-known library one of them
// names a member of. A library file that starts to use another has no row
// yet, and no program holds the rule for it.
func TestSplicedLibraryNamesHaveTheirRows(t *testing.T) {
	used := map[string]string{}
	for _, splice := range []struct {
		imports string
		prelude string
		testing bool
	}{
		{"std", stdlib.SpliceFull, false},
		{"std", stdlib.SpliceCore, false},
		{"testing", stdlib.SpliceNone, true},
	} {
		lib, err := New().WithSource(splicedLibraryFile, stdlib.Spliced(splice.prelude, splice.testing).Text()).Parse().Get()
		if err != nil {
			t.Fatal(err)
		}
		for name := range languageNamesUsed(lib.Root, stepsAside) {
			used[name+" by import("+splice.imports+")"] = name
		}
	}
	rows := map[string]bool{}
	for _, row := range pkgreach.SplicedNames() {
		rows[row.Name+" by import("+row.Import+")"] = true
		if !stepsAside(row.Name) {
			t.Errorf("%s is neither a float intrinsic nor a compiler-known library", row.Name)
		}
	}
	var missing, stale []string
	for use := range used {
		if !rows[use] {
			missing = append(missing, use)
		}
	}
	for row := range rows {
		if _, isUsed := used[row]; !isUsed {
			stale = append(stale, row)
		}
	}
	sort.Strings(missing)
	sort.Strings(stale)
	if len(missing) != 0 {
		t.Errorf("the spliced library takes these from the language and they have no row in internal/pkgreach (spliced.go): %s", strings.Join(missing, "; "))
	}
	if len(stale) != 0 {
		t.Errorf("no spliced file uses these any more, and their rows hold nothing: %s", strings.Join(stale, "; "))
	}
}
