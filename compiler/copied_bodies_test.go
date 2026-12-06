package compiler

import (
	"fmt"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/internal/copiedbodies"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// A build copies the body of a private leaf helper into its callers before
// the program is checked a second time (the source inliner,
// docs/spec/90-backend.md section 12), and `oak vet` reads the program as
// it is written. So a build says of a program what `oak vet` says of it
// only as long as the copy means what the call meant, to the checker and
// to every analysis behind it.
//
// A declaration does not keep its meaning in another body. A function
// declared in a body is a function of that body: a call of it is no tail
// call, and a cycle through it is refused (docs/spec/85-discipline.md
// section 2). An instance of a generic function that names the function
// around its declaration is a function of that body
// (docs/spec/20-types.md section 11.2). A generic function does not hold a
// declaration yet (OAK-T1007). The inliner copied a helper with the
// functions its body declared, and judged the helper a leaf by its own
// statements, whatever those functions call. So:
//
//   - `h` calls the helper `f`, `f` declares `g[T]`, and `g` calls `h` as
//     its last action: a cycle of tail calls of three package functions,
//     which `oak vet` accepts and a build lowers when `g` is declared at
//     package level. With `g` in `f`, the copy of `f` put `g` into `h`,
//     and every build refused the program `oak vet` accepts (OAK-D0101);
//   - with `g` calling `k` and `k` calling `h`, the copy travelled: `h`,
//     with `f` in it, was judged a leaf in its turn and copied into `k`,
//     where `g` names the function around it (OAK-D0101 again);
//   - with `h` a generic function with a constraint, the copy of any
//     declared function, one that calls nothing included, ended every
//     build on an internal error: OAK-T1007 for an expansion alone, or
//     instances of the copied `g` with no place in the body;
//   - where `oak vet` refuses the cycle itself, a build named other
//     functions in it, or stopped on the internal error instead.
//
// A helper whose body declares a function keeps its call
// (inlinableBodyWithScalarLocals). The table is internal/copiedbodies:
// what `f` declares, how the declared thing reaches the function that
// calls `f`, what kind of function that is, and the same program with the
// declaration at package level.

// copiedBodyVerdict is what a check says of a program: the phase and the
// diagnostics of a refusal, or the records of an accepted program, each
// with its code and its words, and with its place where places is set.
// The place is part of what the two checks of one program say: nothing is
// copied, so nothing is reported at another line. It is no part of what a
// program and its control say, whose declarations stand at other lines.
func copiedBodyVerdict(model *SemanticModel, err error, places bool) string {
	line := func(d *diagnostic.Diagnostic) string {
		if !places {
			return d.Code + " " + d.Message
		}
		return fmt.Sprintf("%s %d:%d %s", d.Code, d.Range.Start.Line+1, d.Range.Start.Character+1, d.Message)
	}
	if err != nil {
		refusal, coded := err.(*DiagnosticError)
		if !coded {
			first, _, _ := strings.Cut(err.Error(), "\n")
			return "refused: " + first
		}
		var said []string
		for _, d := range refusal.Diagnostics {
			said = append(said, line(d))
		}
		sort.Strings(said)
		return "refused in " + refusal.Phase + ": " + strings.Join(said, "; ")
	}
	var said []string
	for _, d := range model.Diagnostics {
		if d != nil && d.Severity == diagnostic.SeverityWarning {
			said = append(said, line(d))
		}
	}
	sort.Strings(said)
	return strings.TrimSpace("accepted " + strings.Join(said, "; "))
}

// copiedBodyCheck checks a program of the table as `oak vet` does, or as
// a build does, with the helpers expanded, and returns what the check
// says with the places of its diagnostics and without them. A panic of
// the pipeline is the internal error a command would print, and is the
// check's verdict.
func copiedBodyCheck(program copiedbodies.Program, expanded bool) (model *SemanticModel, verdict, words string) {
	defer func() {
		if r := recover(); r != nil {
			model, verdict = nil, "internal error: "+strings.Join(strings.Fields(fmt.Sprint(r)), " ")
			words = verdict
		}
	}()
	comp := New().WithSource(program.Name+".oak", program.Source).WithCodegenChecks()
	comp.options.InlineHelpers = expanded
	model, err := comp.Check().Get()
	return model, copiedBodyVerdict(model, err, true), copiedBodyVerdict(model, err, false)
}

// copiedBodyValue is what the interpreter gives the program's entry on a
// checked tree.
func copiedBodyValue(model *SemanticModel, entry string) (value string) {
	defer func() {
		if r := recover(); r != nil {
			value = "panic: " + fmt.Sprint(r)
		}
	}()
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if e, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		return "error: " + e.Message
	}
	result := evaluator.Eval(parser.New(layout.New(scanner.New(entry))).ParseProgram(), env)
	if result == nil {
		return "no value"
	}
	return result.Inspect()
}

// TestABuildSaysOfAHelpersDeclarationsWhatVetSays holds every program of
// the table to one answer from the check `oak vet` makes and the check a
// build makes: the same verdict, the same codes, words and places, the
// same records. A program that is accepted gives its value in the
// interpreter on both trees and has C emitted for it. And a program whose
// helper declares a generic function says what its control says, with
// the declaration at package level: an instance that reads nothing of the
// body is a function of the program either way.
func TestABuildSaysOfAHelpersDeclarationsWhatVetSays(t *testing.T) {
	programs := copiedbodies.Programs()
	written := map[string]string{}
	accepted, refused, copies := 0, 0, 0
	for _, program := range programs {
		asWritten, vet, words := copiedBodyCheck(program, false)
		asBuilt, build, _ := copiedBodyCheck(program, true)
		written[program.Name] = words
		if vet != build {
			t.Errorf("%s: `oak vet` and a build do not say the same of the program\n  the check as written:  %s\n  with helpers expanded: %s\n%s", program.Name, vet, build, program.Source)
			continue
		}
		if asWritten == nil {
			refused++
			continue
		}
		accepted++
		for tree, model := range map[string]*SemanticModel{"as written": asWritten, "with helpers expanded": asBuilt} {
			if got := copiedBodyValue(model, program.Entry); got != fmt.Sprint(program.Result) {
				t.Errorf("%s: the interpreter gives %s for %s on the tree %s, and the source gives %d\n%s", program.Name, got, program.Entry, tree, program.Result, program.Source)
			}
		}
		if _, err := New().WithSource(program.Name+".oak", program.Source).EmitC().Get(); err != nil {
			t.Errorf("%s: `oak vet` accepts the program and no C is emitted for it: %v\n%s", program.Name, err, program.Source)
		}
		// The helper is `f`. One that declares something keeps its call:
		// only a control, whose `f` calls a function of the package and
		// nothing else, may be a leaf.
		if n := inlinedCalls(asBuilt, "f"); n != 0 {
			copies += n
			if program.Place == copiedbodies.PlaceBody {
				t.Errorf("%s: f declares something in its body and a build expands %d of its calls\n%s", program.Name, n, program.Source)
			}
		}
	}
	// A generic function declared in a body, in the function that calls
	// it, is what the same generic function of the package is
	// (docs/spec/20-types.md section 11.2): the declared thing of these
	// programs reads nothing of the body of `f`.
	same := 0
	for _, program := range programs {
		if program.Place != copiedbodies.PlaceBody {
			continue
		}
		switch program.Declared {
		case copiedbodies.DeclaredGeneric, copiedbodies.DeclaredConstrained:
		default:
			continue
		}
		if written[program.Name] != written[program.Control] {
			t.Errorf("%s: the program and its control, with the declaration at package level, are not given one answer\n  in the body:      %s\n  at package level: %s\n%s", program.Name, written[program.Name], written[program.Control], program.Source)
			continue
		}
		same++
	}
	if accepted == 0 || refused == 0 || same == 0 || copies == 0 {
		t.Errorf("the table shows nothing: %d programs accepted, %d refused, %d given their control's answer, %d expansions of a control's helper", accepted, refused, same, copies)
	}
	t.Logf("%d programs: %d accepted and %d refused by both checks alike; %d with a generic function in the helper's body are given their control's answer; %d expansions of a helper, each in a control", len(programs), accepted, refused, same, copies)
}
