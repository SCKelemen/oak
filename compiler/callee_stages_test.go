package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/internal/calleebinding"
	"github.com/SCKelemen/oak/typechecker"
)

// stageFacts is what the stages behind the checker say of one program,
// without building anything: what `oak vet` reads, what the interpreter
// gives, and the C the program's functions are emitted as.
type stageFacts struct {
	// vet is "accepted", or "refused" with the phase and the codes.
	vet string
	// recorded are the codes of what `oak vet` lists for a program it
	// accepts, sorted: the recorded assumptions and the reports, of the
	// borrow checker, the discipline analysis and the effect analysis.
	recorded string
	// interpreted is what the interpreter gives for the row, or what
	// stopped it.
	interpreted string
	// emitted is the emitted C, or the refusal of the code generator.
	emitted string
}

func (f stageFacts) String() string {
	return fmt.Sprintf("oak vet: %s; recorded: %s; interpreted: %s", f.vet, f.recorded, f.interpreted)
}

// stageFactsOf asks the compiler about one program.
func stageFactsOf(dir, source string) stageFacts {
	var facts stageFacts
	comp := calleeCompilation(dir, source)
	vetted, err := guarded(func() (*SemanticModel, error) { return comp.WithCodegenChecks().SemanticModel().Get() })
	facts.vet, facts.recorded = "accepted", "-"
	if err != nil {
		facts.vet = calleeRefusal(err)
	} else {
		seen := map[string]bool{}
		var codes []string
		for _, d := range vetted.Diagnostics {
			if d != nil && d.Code != "" && !seen[string(d.Code)] {
				seen[string(d.Code)] = true
				codes = append(codes, string(d.Code))
			}
		}
		sort.Strings(codes)
		if len(codes) != 0 {
			facts.recorded = strings.Join(codes, " ")
		}
	}
	checked, checkErr := guarded(func() (*SemanticModel, error) { return comp.Check().Get() })
	if checkErr != nil {
		facts.interpreted = calleeRefusal(checkErr)
	} else {
		facts.interpreted = interpretRow(checked)
	}
	emitted, err := guarded(func() (string, error) { return calleeCompilation(dir, source).EmitC().Get() })
	if err != nil {
		facts.emitted = calleeRefusal(err)
	} else {
		facts.emitted = strings.ReplaceAll(emitted, dir, "")
	}
	return facts
}

// loaderSpelling are the two builtins that lower to the library's UTF-8
// validator.
var loaderSpelling = map[string]bool{"is_valid_utf8": true, "str_from_utf8": true}

// stageException names the stage before the checker whose reading of a
// row's spelling may show in the row and not in its twin: "" for a row
// that is held whole.
func stageException(row calleebinding.Row, reading string) string {
	switch {
	case reading == "declared" && loaderSpelling[row.Spelling.Name]:
		// The loader brings the library's UTF-8 package for a program
		// that spells one of the two builtins that lower to its
		// validator, whatever the name is bound to (compiler/modules.go,
		// reachesUtf8Builtin): it runs before any checker and reads the
		// syntax. Where the row spells the name and its twin does not,
		// the row holds the package, lists what `oak vet` records of it,
		// and emits it.
		return "the loader's"
	case reading == "builtin" && (row.Kind == calleebinding.LocalScalar || row.Kind == calleebinding.ParamScalar):
		// The source inliner runs before any checker, and takes no
		// function that calls a name it binds for a helper, whatever the
		// binding holds (discipline.DeclaredHelperShape): the row's
		// function is called where its twin's is copied into the caller.
		// Both give the value the other table holds.
		return "the inliner's"
	}
	return ""
}

// rowFunction finds the places the C of a row names one of the row's
// functions before an opening parenthesis: its declaration, its
// definition and its calls. A function that is copied into its callers is
// declared and defined all the same, so of a row and its twin the one
// whose function is called holds more of them.
var rowFunction = regexp.MustCompile(`\boak_(row|inner)[0-9]+\(`)

// sameStages reports whether a row and its twin are one program to the
// stages behind the checker: the same verdict of `oak vet`, the same
// recorded assumptions, the same value in the interpreter, and the same C
// for the program's functions up to the twin's name, which holds what the
// analyses hand the backend (the loops and the helpers the discipline
// analysis finds, the frames the borrow checker lets a tail call reuse).
// Every fact is compared for every row. exception names the stage before
// the checker that a row may show (stageException): the loader's package
// is in the row's records and in its C; the inliner's choice is in its C
// alone, and only as a function of the row that is called more often than
// in the twin. excepted reports a row that differs from its twin in that
// and in nothing else; what is "" for it, and for a row that is its twin
// whole.
func sameStages(row, twin stageFacts, exception string) (what string, excepted bool) {
	switch {
	case row.vet != twin.vet:
		return "`oak vet` does not say the same of the two", false
	case row.interpreted != twin.interpreted:
		return "the interpreter does not give the two the same", false
	case row.recorded != twin.recorded:
		if exception != "the loader's" {
			return "`oak vet` does not record the same for the two", false
		}
		excepted = true
	}
	switch {
	case strings.HasPrefix(row.emitted, "refused") || strings.HasPrefix(twin.emitted, "refused"):
		if row.emitted != twin.emitted {
			return "the code generator does not refuse the two alike", false
		}
	case !sameUpToTheTwinsName(programC(row.emitted), programC(twin.emitted)):
		switch {
		case exception == "the loader's":
		case exception == "the inliner's" && len(rowFunction.FindAllString(programC(row.emitted), -1)) > len(rowFunction.FindAllString(programC(twin.emitted), -1)):
			// The row's function is called where the twin's is copied.
		default:
			return "the emitted C of the two is not one program up to the twin's name", false
		}
		excepted = true
	}
	return "", excepted
}

// programC is the part of an emitted unit that holds the program's
// functions: their forward declarations, with the linkage of each, and
// their definitions. What stands before them is the runtime's and the
// program's types, which no stage behind the checker shapes; the emitter
// chooses the runtime's parts by the names a program spells, a refinement
// named `f32` among them.
func programC(code string) string {
	if at := strings.Index(code, "/* forward declarations"); at >= 0 {
		return code[at:]
	}
	return code
}

// sameUpToTheTwinsName reports whether the emitted C of a row and of its
// twin are one program up to the name the twin declares: the same tokens,
// but that where the twin's C holds a name made of the twin's spelling
// the row's holds a name of its own. The comparison of
// TestACallMeansWhatTheCheckerBoundIt maps every name of one text to one
// name of the other, which a row whose declaration is spelled like a name
// of the runtime's cannot meet: there the row's C holds one name where
// the twin's holds two.
func sameUpToTheTwinsName(row, twin string) bool {
	left, right := cTokens(row), cTokens(twin)
	if len(left) != len(right) {
		return false
	}
	for i := range left {
		if left[i] == right[i] {
			continue
		}
		if !strings.Contains(right[i], calleebinding.Twin) || !cName.MatchString(strings.TrimPrefix(left[i], ".")) {
			return false
		}
	}
	return true
}

// A stage behind the checker reads a call as the checker bound it
// (docs/spec/83-modules.md section 3.4, library request D76).
//
// The rows are those of internal/calleebinding: a name the checker gives a
// meaning in a call without a declaration, called where the program
// declares something under that name. TestACallMeansWhatTheCheckerBoundIt
// holds the interpreter's value and the emitted C of the function that
// holds the call to the checker's binding. This test holds the stages
// between the checker and the emitter: the borrow checker, the discipline
// analysis, the effect analysis, the claims and the layout checks, which
// say what they found through `oak vet`, and through the C of every
// function of the program.
//
// Each row has two twins. One declares the row's declaration under a name
// of its own, so that its call can only be the builtin's; the other spells
// the callee that way too, so that its call can only be the declaration's.
// The rule: a row is read as the twin the checker's binding names. `oak
// vet` accepts both or refuses both in the same phase with the same codes,
// lists the same recorded assumptions for both, the interpreter gives both
// the same value, and the functions of both are the same C up to the
// twin's name.
//
// Before the stages read the binding, a refinement declared under `view`,
// `span` or `subslice` was refused by the borrow checker as a borrow of
// its operand, and one under `str_bytes` or `str_from_utf8` as a string
// view without a binding, where the same refinement under a name of its
// own is accepted and constructed on every lane: forty rows.
//
// Two stages run before the checker and have no binding to read: the
// loader, and the source inliner. Every fact of every row is compared; a
// row that differs from its twin by what one of them does with its
// spelling, and in nothing else, is counted (stageException).
//
// OAK_CALLEE_STAGES_OUT names a file to write the rows to, one line a
// row; OAK_CALLEE_STAGES_ROWS, a regular expression, keeps the rows whose
// name matches; OAK_CALLEE_STAGES_DUMP names a directory to write each
// row's program and the C of the row and of its twin to.
func TestAStageReadsACallAsTheCheckerBoundIt(t *testing.T) {
	rows := calleebinding.Rows()
	if pattern := os.Getenv("OAK_CALLEE_STAGES_ROWS"); pattern != "" {
		match := regexp.MustCompile(pattern)
		var kept []calleebinding.Row
		for _, row := range rows {
			if match.MatchString(row.ID()) {
				kept = append(kept, row)
			}
		}
		rows = kept
	}
	type result struct {
		binding, reading, exception, what string
		// excepted: the row differs from its twin by its exception alone.
		excepted  bool
		row, twin stageFacts
	}
	results := make([]result, len(rows))
	eachRow(t, len(rows), func(i int, dir string) {
		row := rows[i]
		var r result
		source := row.Source(calleebinding.AsWritten)
		r.row = stageFactsOf(dir, source)
		// What the checker bound the row's call to, read off the typed
		// program before any stage behind the checker has said anything:
		// a row one of them refuses has a binding all the same.
		r.binding = "-"
		typed := calleeCompilation(dir, source)
		typed.typedObserver = func(program *ast.Program, _ *typechecker.TypeChecker) {
			r.binding = bindingsOf(program, row.Spelling.Name)
		}
		_, _ = guarded(func() (*SemanticModel, error) { return typed.Check().Get() })
		switch r.binding {
		case "intrinsic":
			r.reading = "builtin"
			r.twin = stageFactsOf(dir, row.Source(calleebinding.BuiltinTwin))
		case "value", "package", "self", "refinement":
			r.reading = "declared"
			r.twin = stageFactsOf(dir, row.Source(calleebinding.DeclaredTwin))
		}
		if r.reading == "" {
			// The front end refuses the row, or the checker rewrote its
			// call to another callee: the other table holds those.
			r.what = "no reading"
		} else {
			r.exception = stageException(row, r.reading)
			r.what, r.excepted = sameStages(r.row, r.twin, r.exception)
		}
		if dump := os.Getenv("OAK_CALLEE_STAGES_DUMP"); dump != "" {
			name := filepath.Join(dump, strings.NewReplacer("/", "__", "[", "_", "]", "_").Replace(row.ID()))
			_ = os.WriteFile(name+".oak", []byte(source), 0o644)
			_ = os.WriteFile(name+".c", []byte(r.row.emitted), 0o644)
			_ = os.WriteFile(name+".twin.c", []byte(r.twin.emitted), 0o644)
		}
		// The C is compared and not kept: a table of rows holds it twice.
		r.row.emitted, r.twin.emitted = "", ""
		results[i] = r
	})
	if out := os.Getenv("OAK_CALLEE_STAGES_OUT"); out != "" {
		var lines strings.Builder
		for i, row := range rows {
			r := results[i]
			what := r.what
			if what == "" {
				what = "same"
				if r.excepted {
					what = "same but for " + r.exception
				}
			}
			fmt.Fprintf(&lines, "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n", row.ID(), row.Spelling.Family, r.binding, what,
				r.row.vet, r.row.recorded, r.row.interpreted, r.twin.vet, r.twin.recorded, r.twin.interpreted)
		}
		if err := os.WriteFile(out, []byte(lines.String()), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	counts := map[string]int{}
	for i, row := range rows {
		r := results[i]
		if r.reading == "" {
			counts["no reading"]++
			continue
		}
		counts[r.reading]++
		if r.excepted {
			counts[r.exception]++
		}
		if r.what != "" {
			t.Errorf("%s: the checker bound the call to the %s, and the stages behind it do not read the row as that twin: %s\n  the row:  %s\n  the twin: %s\n%s",
				row.ID(), r.reading, r.what, r.row, r.twin, row.Source(calleebinding.AsWritten))
		}
	}
	if os.Getenv("OAK_CALLEE_STAGES_ROWS") != "" {
		return
	}
	// The table is the rule's evidence only while it holds both readings.
	for _, want := range []string{"builtin", "declared"} {
		if counts[want] < 1000 {
			t.Errorf("%d rows are read as the %s: the table no longer holds this reading in numbers", counts[want], want)
		}
	}
	t.Logf("%d rows: %v", len(rows), counts)
}
