package compiler

import (
	"fmt"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/internal/bodyscopes"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// The rule against shadowing is asked of a function where it is declared
// (docs/spec/83-modules.md section 3.4), whatever the form of the
// function: one that is not generic, a generic function with a constraint
// or without, one with an extensible-record parameter, called or not, in
// a body or at package level (requests note, D82).

// bodyScopeReading is what one check says of a program of the table.
type bodyScopeReading struct {
	accepted bool
	// lines are the diagnostics of the refusal: code and words, without
	// the place, in order.
	lines []string
	// said is the refusal with the places.
	said string
	// value is what `main()` gives in the interpreter, on the tree the
	// check read.
	value string
}

func (r bodyScopeReading) holds(code string) bool {
	for _, line := range r.lines {
		if strings.HasPrefix(line, code+" ") {
			return true
		}
	}
	return false
}

// wordsOf returns the words of the first diagnostic of a code.
func (r bodyScopeReading) wordsOf(code string) string {
	for _, line := range r.lines {
		if strings.HasPrefix(line, code+" ") {
			return line
		}
	}
	return ""
}

func readBodyScope(t *testing.T, source string, asBuilt bool) bodyScopeReading {
	t.Helper()
	comp := New().WithSource("program.oak", source).WithCodegenChecks()
	comp.options.InlineHelpers = asBuilt
	model, err := comp.Check().Get()
	if err != nil {
		refusal, coded := err.(*DiagnosticError)
		if !coded {
			t.Fatalf("the check stopped on no diagnostic: %v", err)
		}
		var reading bodyScopeReading
		var placed []string
		for _, d := range refusal.Diagnostics {
			if d == nil || d.Severity != diagnostic.SeverityError {
				continue
			}
			reading.lines = append(reading.lines, d.Code+" "+d.Message)
			placed = append(placed, fmt.Sprintf("%s %s at %d:%d", d.Code, d.Message, d.Range.Start.Line+1, d.Range.Start.Character+1))
		}
		sort.Strings(reading.lines)
		sort.Strings(placed)
		reading.said = "refused in " + refusal.Phase + ": " + strings.Join(placed, "; ")
		return reading
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	value := "no value"
	if failure, failed := evaluator.Eval(model.Tree.Root, env).(*object.Error); failed {
		value = "error: " + failure.Message
	} else if result := evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env); result != nil {
		value = result.Inspect()
	}
	return bodyScopeReading{accepted: true, said: "accepted", value: value}
}

// TestAFunctionOfEveryFormIsHeldToItsScope reads the table of
// internal/bodyscopes as `oak vet` reads a program and as a build does.
//
// The two checks say one thing of every program, and one that is accepted
// gives its value on both trees and emits C. A parameter or a local that
// repeats a name in scope is OAK-T1003 in every form of the function, with
// the words the function that is not generic is refused with, and the
// control whose binder has a name of its own is accepted. A binder the
// language lets repeat a name (the binder of an arm, a parameter of a
// literal, the name of a function declared in a body) is given the answer
// of the function that is not generic in every form, and a type parameter
// one answer in every generic form: which answer is not this test's.
func TestAFunctionOfEveryFormIsHeldToItsScope(t *testing.T) {
	programs := bodyscopes.Programs()
	readings := map[string]bodyScopeReading{}
	accepted, refused := 0, 0
	for _, program := range programs {
		vet := readBodyScope(t, program.Source, false)
		build := readBodyScope(t, program.Source, true)
		readings[program.Name] = vet
		if vet.said != build.said {
			t.Errorf("%s: `oak vet` and a build say two things:\n  %s\n  %s", program.Name, vet.said, build.said)
			continue
		}
		if !vet.accepted {
			refused++
			continue
		}
		accepted++
		if want := fmt.Sprint(program.Value); vet.value != want || build.value != want {
			t.Errorf("%s: gives %s as written and %s as a build reads it, not %s", program.Name, vet.value, build.value, want)
		}
		if _, err := New().WithSource("program.oak", program.Source).EmitC().Get(); err != nil {
			t.Errorf("%s: accepted, and no C is emitted: %v", program.Name, err)
		}
	}

	generic := func(form string) bool {
		return !strings.HasPrefix(form, bodyscopes.FormFunction)
	}
	called := func(form string) bool {
		return !strings.HasPrefix(form, bodyscopes.FormNeverCalled)
	}
	// functionOf is the same binder and name in the function that is not
	// generic, at the place of the form.
	functionOf := func(program bodyscopes.Program) (bodyScopeReading, bool) {
		form := bodyscopes.FormFunction
		if strings.HasSuffix(program.Form, "-of-the-package") {
			form += "-of-the-package"
		}
		reading, listed := readings[strings.Join([]string{program.Binder, program.Outer, form}, ".")]
		return reading, listed
	}
	held := 0
	for _, program := range programs {
		reading := readings[program.Name]
		function, hasFunction := functionOf(program)
		switch program.Binder {
		case bodyscopes.BinderParameter, bodyscopes.BinderLocal, bodyscopes.BinderInnerParameter:
			// A generic function does not hold a declaration yet: its
			// specialization is refused for the function declared in it,
			// whatever that function's parameter is called.
			carriesNone := program.Binder == bodyscopes.BinderInnerParameter && generic(program.Form) && called(program.Form)
			if carriesNone != reading.holds("OAK-T1007") {
				t.Errorf("%s: OAK-T1007: %t: %s", program.Name, reading.holds("OAK-T1007"), reading.said)
			}
			if program.Control {
				if reading.accepted == carriesNone {
					t.Errorf("%s: the binder has a name of its own: %s", program.Name, reading.said)
				}
				continue
			}
			if !generic(program.Form) {
				// The function that is not generic is the measure. Its one
				// answer that is not OAK-T1003: a parameter spelled like
				// the function, whose name is the function in its body.
				if reading.accepted {
					t.Errorf("%s: the function that is not generic is accepted", program.Name)
				}
				continue
			}
			if program.Outer == bodyscopes.OuterOwnLocal {
				// What the body of a template declares is in scope for
				// what follows it there, and that is read where an
				// instance is checked. A function declared in a generic
				// function is refused there before its parameter is
				// read (OAK-T1007, above), so the parameter of one that
				// repeats a local of the template is refused for the
				// declaration, and in a template that nothing calls it
				// is not read at all.
				if reading.accepted == called(program.Form) {
					t.Errorf("%s: %s", program.Name, reading.said)
				}
				continue
			}
			held++
			if !reading.holds("OAK-T1003") {
				t.Errorf("%s: a %s that repeats %s is not OAK-T1003: %s", program.Name, program.Binder, program.Repeated, reading.said)
				continue
			}
			if want := function.wordsOf("OAK-T1003"); hasFunction && want != "" && reading.wordsOf("OAK-T1003") != want {
				t.Errorf("%s: refused in other words than the function that is not generic:\n  %s\n  %s", program.Name, reading.wordsOf("OAK-T1003"), want)
			}
		case bodyscopes.BinderArm, bodyscopes.BinderLiteral, bodyscopes.BinderName, bodyscopes.BinderNone:
			if !hasFunction {
				t.Errorf("%s: the table has no function that is not generic beside it", program.Name)
				continue
			}
			// A form that nothing calls is told what is said of the
			// declaration, and not what is said of a call.
			if reading.accepted != function.accepted || !eachAmong(codesOfLines(reading.lines), codesOfLines(function.lines)) {
				t.Errorf("%s: the form is told another thing than the function that is not generic:\n  %s\n  %s", program.Name, reading.said, function.said)
			}
		case bodyscopes.BinderTypeParameter:
			first := readings[strings.Join([]string{program.Binder, program.Outer, bodyscopes.FormTemplate}, ".")]
			if reading.accepted != first.accepted || strings.Join(codesOfLines(reading.lines), " ") != strings.Join(codesOfLines(first.lines), " ") {
				t.Errorf("%s: the form is told another thing than the generic function without a constraint:\n  %s\n  %s", program.Name, reading.said, first.said)
			}
		default:
			t.Errorf("%s: a binder the test does not know", program.Name)
		}
	}
	if held == 0 {
		t.Errorf("no generic form of the table repeats a name with a parameter or a local: the test shows nothing")
	}
	t.Logf("%d programs: %d accepted, each with its value on both trees and C emitted, and %d refused by both checks alike; %d generic forms whose parameter or local repeats a name are OAK-T1003", len(programs), accepted, refused, held)
}

// eachAmong reports whether every one of some codes is among others.
func eachAmong(some, others []string) bool {
	for _, code := range some {
		found := false
		for _, other := range others {
			found = found || code == other
		}
		if !found {
			return false
		}
	}
	return true
}

// codesOfLines returns the codes of diagnostics written as "code words",
// each once, in order.
func codesOfLines(lines []string) []string {
	var codes []string
	seen := map[string]bool{}
	for _, line := range lines {
		code, _, _ := strings.Cut(line, " ")
		if !seen[code] {
			seen[code] = true
			codes = append(codes, code)
		}
	}
	sort.Strings(codes)
	return codes
}
