package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/regressions"
	"github.com/SCKelemen/oak/typechecker"
)

// The check a build makes again, held to every program the tree has
// (docs/spec/90-backend.md section 16a).
//
// A build checks the program again, with another checker, after a rewrite
// of the optimizer. The first check has changed the tree by then, and the
// second is told what the tree no longer says in one place
// (typechecker/checked_program.go). Whether it is told enough shows only
// in a program that holds a form the first check takes out of the tree or
// writes into it, beside a rewrite: four such forms stopped every build
// of a program `oak vet` accepts, and the tests of the tree held none of
// them beside a rewrite.
//
// So the test below makes the second check for every program, rewritten
// or not (Compilation.checkedAgain). A form a later change takes out of
// the tree without handing it on stops here as soon as a program of the
// corpus holds it.
//
// The test has no list of exceptions and is not to gain one. A program
// it stops at is a program no build can make beside a rewrite, and the
// standard library's own identities are rewrites: the case is right, and
// the repair is in the checker (whatACaseOwes).

// envCheckedAgainOut names a file that takes one line for each program:
// its path and what the second check said. With it set the test counts
// and does not fail.
const envCheckedAgainOut = "OAK_CHECKEDAGAIN_CORPUS_OUT"

// whatACaseOwes is what the test says to whoever meets it with a new
// case: where the repair is, and that the case is not what is wrong.
const whatACaseOwes = `
The program is accepted by the first check, and the check a build makes
again after a rewrite does not read it as the first did. Every build of
it stops with the compiler's own failure (OAK-I0001) as soon as one
rewrite of the optimizer fires anywhere in it, and importing the
standard library is enough. The line above names the place and the code.
What to do:
  - Find the form at that place: something the first check takes out of
    the tree (a template, a type written in brackets) or writes into it
    (a symbol, a type on a literal, a statement at the end), which the
    second check is not told or reads another way. The table of what is
    handed on is docs/spec/90-backend.md section 16a.
  - Repair the checker: a check that takes something out of the program
    keeps it in a table and hands the table on in
    typechecker.AdoptCheckedProgram (typechecker/checked_program.go);
    what it writes into the tree the second check must read as the first
    read the program.
  - Give the form a row in internal/checkedagain, beside its twin.
Do not change the case, leave it out of the differential or add a list of
exceptions to this test: it has none, by design.`

// refusedAt is the place and the code the compiler's own failure names:
// they stand at the end of a message that first lists every rewrite.
func refusedAt(said string) string {
	said = strings.TrimPrefix(said, "again: ")
	if at := strings.LastIndex(said, "refused at "); at >= 0 {
		return "the check a build makes again " + said[at:]
	}
	return said
}

// everyDeclaration is the record of a program in which every declaration
// counts as rewritten, so that the types of all of them are compared
// (rewrittenProgram.movedTypes).
func everyDeclaration(program *ast.Program) *rewrittenProgram {
	all := &rewrittenProgram{}
	for _, statement := range program.Statements {
		if statement != nil {
			all.note(statement, "", "", "")
		}
	}
	return all
}

// checkedAgain builds the front end of one program with the second check
// forced, and says what came of it: "ok"; "refused: " and the first error
// of a check or a gate of the program as written, which is no matter of
// the second check; or "again: " and the compiler's own failure. moved is
// the expressions of a machine type that the second check types otherwise
// than the first, each as its place and the two types.
func checkedAgain(comp Compilation) (said string, moved []string) {
	comp.options.InlineHelpers = true
	comp.checkedAgain = func(program *ast.Program, first, second *typechecker.TypeChecker) {
		for _, m := range everyDeclaration(program).movedTypes(first, second) {
			at := diagnostic.NodeToRange(m.expression).Start
			moved = append(moved, fmt.Sprintf("%d:%d was %s and is %s", at.Line+1, at.Character+1, spelledType(m.before), spelledType(m.after)))
		}
	}
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			said = "again: " + strings.Join(strings.Fields(fmt.Sprint(value)), " ")
			ice.Resume(outer)
		}
	}()
	if _, err := comp.Lower().Get(); err != nil {
		if strings.Contains(err.Error(), "OAK-I0001") {
			// The compiler's own failure, however it reaches the caller.
			return "again: " + strings.Join(strings.Fields(err.Error()), " "), nil
		}
		return "refused: " + firstErrorLine(err), nil
	}
	return "ok", moved
}

// TestEveryCorpusProgramIsCheckedAgainAsItWasChecked holds the check a
// build makes again to the programs of the tree: every case of the corpus
// and every program of the result differential that the tree records as
// built is accepted by that check, and every expression of a machine type
// in it has there the type the first check gave it.
func TestEveryCorpusProgramIsCheckedAgainAsItWasChecked(t *testing.T) {
	const root = "../regressions"
	programs, err := regressions.DifferentialPrograms(root)
	if err != nil {
		t.Fatal(err)
	}
	recorded, err := os.ReadFile(filepath.Join(root, regressions.ExpectedFile))
	if err != nil {
		t.Fatal(err)
	}
	expected, err := regressions.ParseExpected(recorded)
	if err != nil {
		t.Fatal(err)
	}
	const again = "accepted again, every expression typed as it was"
	out := os.Getenv(envCheckedAgainOut)
	var lines []string
	counts := map[string]int{}
	typedOtherwise := 0
	for _, program := range programs {
		// A program the tree records as built is one a build's front end
		// accepts; the others are refused before the second check.
		if result, known := expected.Result(program); !known || result.Status != regressions.StatusBuilt {
			continue
		}
		path := filepath.Join(root, filepath.FromSlash(program))
		source, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		// A file given to a command is the root package of one file
		// (internal/pkgargs).
		said, moved := checkedAgain(New().WithFile(path, string(source)))
		typedOtherwise += len(moved)
		lines = append(lines, fmt.Sprintf("%s\t%s\t%d", program, said, len(moved)))
		switch {
		case said == "ok" && len(moved) == 0:
			counts[again]++
		case said == "ok":
			counts["accepted again, with an expression TYPED OTHERWISE"]++
			if out == "" {
				t.Errorf("%s: the second check types %d expressions otherwise than the first: %s%s", program, len(moved), strings.Join(moved[:min(len(moved), 3)], "; "), whatACaseOwes)
			}
		case strings.HasPrefix(said, "again: "):
			counts["REFUSED by the check a build makes again"]++
			if out == "" {
				t.Errorf("%s: %s%s\nThe compiler said: %s", program, refusedAt(said), whatACaseOwes, strings.TrimPrefix(said, "again: "))
			}
		default:
			// The file records what the commands do on the host it names;
			// a program this host's front end refuses as written says
			// nothing of the second check.
			counts["refused as written on this host"]++
		}
	}
	classes := make([]string, 0, len(counts))
	for class := range counts {
		classes = append(classes, class)
	}
	sort.Strings(classes)
	for _, class := range classes {
		t.Logf("%4d programs: %s", counts[class], class)
	}
	t.Logf("%d expressions of a machine type are typed otherwise by the second check", typedOtherwise)
	if out != "" {
		if err := os.WriteFile(out, []byte(strings.Join(lines, "\n")+"\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		return
	}
	if counts[again] < 800 {
		t.Errorf("the second check accepted %d programs, and the tree held 951 that build when this was written: %v", counts[again], counts)
	}
}
