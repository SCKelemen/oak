// Package bodyscopes generates the table of the scope rules a function
// declared inside a body is held to (docs/notes/library-language-requests-2026-11.md,
// D82): a binder of the function that repeats a name of the scope around
// it, for each kind of binder, each kind of name and each form of the
// function, beside the same function with a name nothing else has.
package bodyscopes

import (
	"fmt"
	"strings"
)

// The binders of a function declared inside a body.
const (
	BinderParameter      = "parameter"
	BinderLocal          = "local"
	BinderInnerParameter = "parameter-of-a-function-in-it"
	BinderArm            = "binder-of-an-arm"
	BinderLiteral        = "parameter-of-a-literal"
	BinderName           = "name-of-the-function"
	BinderTypeParameter  = "type-parameter"
	// BinderNone is no binder: the function reads a name of the function
	// around it, which is the capture rule's to judge.
	BinderNone = "reads-a-binding-around"
)

// The names a binder can repeat.
const (
	OuterParameter    = "parameter-around"
	OuterLocal        = "local-around"
	OuterVariable     = "variable-of-the-package"
	OuterFunction     = "function-of-the-package"
	OuterEnclosing    = "function-around"
	OuterBodyFunction = "function-of-the-body"
	OuterSelf         = "function-itself"
	OuterOwnParameter = "parameter-of-the-function"
	OuterOwnLocal     = "local-of-the-function"
	OuterType         = "type-of-the-package"
	// OuterBodyFunctionAround is the function the function is declared
	// in, where that one is itself declared in a body: a function the
	// package does not hold. OuterNothingNested is the control of that
	// placement.
	OuterBodyFunctionAround = "function-of-a-body-around"
	OuterNothingNested      = "nothing-in-a-function-of-a-body"
	OuterRefinement         = "refinement-of-the-package"
	OuterTypeParameter      = "type-parameter-around"
	OuterNothing            = "nothing"
)

// The forms of the function.
const (
	FormFunction    = "function"
	FormTemplate    = "template"
	FormBound       = "template-that-reads-the-body"
	FormConstrained = "constrained"
	FormNeverCalled = "template-never-called"
	FormRow         = "row-template"
)

var (
	Binders = []string{BinderParameter, BinderLocal, BinderInnerParameter, BinderArm, BinderLiteral, BinderName}
	Outers  = []string{OuterParameter, OuterLocal, OuterVariable, OuterFunction, OuterEnclosing, OuterBodyFunction, OuterSelf}
	Forms   = []string{FormFunction, FormTemplate, FormBound, FormConstrained, FormNeverCalled, FormRow}
)

// Program is one program of the table. Every program that is accepted
// gives Value: the binder holds 2 where it is read, and each name it can
// repeat holds another number or is a function.
type Program struct {
	Name                string
	Binder, Outer, Form string
	// Control says that the binder takes a name nothing else has.
	Control bool
	// Repeated is the name the binder takes.
	Repeated string
	Source   string
	Value    int
}

// outerName is the spelling of each name of the scope around the function.
var outerName = map[string]string{
	OuterParameter:          "n",
	OuterLocal:              "k",
	OuterVariable:           "limit",
	OuterFunction:           "twice",
	OuterEnclosing:          "f",
	OuterBodyFunction:       "h",
	OuterSelf:               "g",
	OuterOwnParameter:       "p",
	OuterOwnLocal:           "z",
	OuterType:               "Has",
	OuterBodyFunctionAround: "around",
	OuterNothingNested:      "fresh",
	OuterRefinement:         "Small",
	OuterTypeParameter:      "T",
	OuterNothing:            "fresh",
}

// head is what a form writes after the function's name, and the type of
// the function's first parameter in that form.
func head(form string) (typeParams, first string) {
	switch form {
	case FormTemplate, FormBound, FormNeverCalled:
		return "[T]", "T"
	case FormConstrained:
		return "[T: Shape]", "T"
	case FormRow:
		return "", "{ r | v: u32 }"
	}
	return "", "Has"
}

func program(binder, outer, form string) Program {
	name := outerName[outer]
	typeParams, first := head(form)
	// What a function that reads the body adds: a call of a function the
	// body declares above it, which yields 0.
	reads := ""
	if form == FormBound {
		reads = " + j(u32(0))"
	}
	var decl []string
	call := "g(Has { v: 0 })"
	switch binder {
	case BinderParameter:
		decl = []string{fmt.Sprintf("  g%s: (p: %s, %s: u32): u32 = %s + 40%s", typeParams, first, name, name, reads)}
		call = "g(Has { v: 0 }, 2)"
	case BinderLocal:
		decl = []string{
			fmt.Sprintf("  g%s: (p: %s): u32 {", typeParams, first),
			fmt.Sprintf("    %s: u32 = 2", name),
			fmt.Sprintf("    %s + 40%s", name, reads),
			"  }",
		}
	case BinderInnerParameter:
		decl = []string{
			fmt.Sprintf("  g%s: (p: %s): u32 {", typeParams, first),
			fmt.Sprintf("    inner: (%s: u32): u32 = %s + 40", name, name),
			fmt.Sprintf("    inner(2)%s", reads),
			"  }",
		}
	case BinderArm:
		decl = []string{
			fmt.Sprintf("  g%s: (p: %s): u32 {", typeParams, first),
			"    o: Opt = .Some(u32(2))",
			"    r: u32 = o ?",
			fmt.Sprintf("      | .Some(%s) => %s + 40", name, name),
			"      | .None => u32(0)",
			fmt.Sprintf("    r%s", reads),
			"  }",
		}
	case BinderLiteral:
		decl = []string{
			fmt.Sprintf("  g%s: (p: %s): u32 {", typeParams, first),
			fmt.Sprintf("    add := fn(%s: u32): u32 = %s + 40", name, name),
			fmt.Sprintf("    add(2)%s", reads),
			"  }",
		}
	case BinderName:
		decl = []string{fmt.Sprintf("  %s%s: (p: %s): u32 = u32(42)%s", name, typeParams, first, reads)}
		call = name + "(Has { v: 0 })"
	case BinderNone:
		// The name holds 5 or 3 in the function around.
		add := map[string]string{"n": "37", "k": "39"}[name]
		decl = []string{fmt.Sprintf("  g%s: (p: %s): u32 = %s + %s%s", typeParams, first, name, add, reads)}
	case BinderTypeParameter:
		// The control's type parameter is spelled apart from the one of
		// the function around; a name of the scope is taken as it is.
		parameter := name
		if outer == OuterTypeParameter {
			parameter = "T"
		} else if outer == OuterNothing {
			parameter = "U"
		}
		name = parameter
		decl = []string{fmt.Sprintf("  g[%s]: (p: %s): u32 = u32(42)%s", parameter, parameter, reads)}
		if form == FormConstrained {
			decl = []string{fmt.Sprintf("  g[%s: Shape]: (p: %s): u32 = u32(42)%s", parameter, parameter, reads)}
		}
	}
	if outer == OuterOwnLocal {
		// The function declares the name above the binder.
		decl = append([]string{decl[0], "    z: u32 = 2"}, decl[1:]...)
	}
	result := "  " + call
	if form == FormNeverCalled {
		result = "  u32(42)"
	}
	lines := []string{
		"Shape: type = { v: u32 }",
		"Has: type = struct { v: u32 }",
		"Opt: type = | Some: u32 | None",
		"Small: type = u32 where value < 100",
		"limit: u32 = 9",
		"twice: (v: u32): u32 = v + v",
	}
	around := "f: (x: u32, n: u32): u32 {"
	entry := "f(7, 5)"
	if outer == OuterTypeParameter {
		around = "f[T]: (x: T, n: u32): u32 {"
		entry = "f(u32(7), 5)"
	}
	// The function around holds a loop, so that no build copies it into
	// its caller: the table is of the function where it is written.
	lines = append(lines, around,
		"  i: u32 = 0",
		"  while i < 1 {",
		"    i = i + 1",
		"  }",
		"  k: u32 = 3",
		"  h: (v: u32): u32 = v + 1",
		"  j: (v: u32): u32 = v",
	)
	lines = append(lines, decl...)
	lines = append(lines, result, "}", "main: (): i32 = i32_bits_u32("+entry+")", "")
	return Program{
		Name:     strings.Join([]string{binder, outer, form}, "."),
		Binder:   binder,
		Outer:    outer,
		Form:     form,
		Control:  outer == OuterNothing,
		Repeated: name,
		Source:   strings.Join(lines, "\n"),
		Value:    42,
	}
}

// nestedProgram declares the function in a function of the body of f, so
// that the function around it is one the instance of a template does not
// find in the package: a binder that repeats its name was refused in the
// function that is not generic and accepted in a template.
func nestedProgram(binder, outer, form string) Program {
	name := outerName[outer]
	typeParams, first := head(form)
	reads := ""
	if form == FormBound {
		reads = " + j(u32(0))"
	}
	var decl []string
	call := "g(Has { v: 0 })"
	switch binder {
	case BinderParameter:
		decl = []string{fmt.Sprintf("    g%s: (p: %s, %s: u32): u32 = %s + 40%s", typeParams, first, name, name, reads)}
		call = "g(Has { v: 0 }, 2)"
	case BinderLocal:
		decl = []string{
			fmt.Sprintf("    g%s: (p: %s): u32 {", typeParams, first),
			fmt.Sprintf("      %s: u32 = 2", name),
			fmt.Sprintf("      %s + 40%s", name, reads),
			"    }",
		}
	}
	result := "    " + call
	if form == FormNeverCalled {
		result = "    u32(42)"
	}
	lines := []string{
		"Shape: type = { v: u32 }",
		"Has: type = struct { v: u32 }",
		"f: (x: u32, n: u32): u32 {",
		"  i: u32 = 0",
		"  while i < 1 {",
		"    i = i + 1",
		"  }",
		"  j: (v: u32): u32 = v",
		"  around: (y: u32): u32 {",
	}
	lines = append(lines, decl...)
	lines = append(lines, result, "  }", "  around(n)", "}", "main: (): i32 = i32_bits_u32(f(7, 5))", "")
	return Program{
		Name:     strings.Join([]string{binder, outer, form}, "."),
		Binder:   binder,
		Outer:    outer,
		Form:     form,
		Control:  outer == OuterNothingNested,
		Repeated: name,
		Source:   strings.Join(lines, "\n"),
		Value:    42,
	}
}

// packageProgram is the function declared at package level, where the
// scope around it is the package: the control of the table for the place.
func packageProgram(binder, outer, form string) Program {
	name := outerName[outer]
	typeParams, first := head(form)
	var decl []string
	call := "g(Has { v: 0 })"
	switch binder {
	case BinderParameter:
		decl = []string{fmt.Sprintf("g%s: (p: %s, %s: u32): u32 = %s + 40", typeParams, first, name, name)}
		call = "g(Has { v: 0 }, 2)"
	case BinderLocal:
		decl = []string{
			fmt.Sprintf("g%s: (p: %s): u32 {", typeParams, first),
			fmt.Sprintf("  %s: u32 = 2", name),
			fmt.Sprintf("  %s + 40", name),
			"}",
		}
	}
	entry := call
	if form == FormNeverCalled {
		entry = "u32(42)"
	}
	lines := []string{
		"Shape: type = { v: u32 }",
		"Has: type = struct { v: u32 }",
		"limit: u32 = 9",
		"twice: (v: u32): u32 = v + v",
	}
	lines = append(lines, decl...)
	lines = append(lines, "main: (): i32 = i32_bits_u32("+entry+")", "")
	return Program{
		Name:     strings.Join([]string{binder, outer, form + "-of-the-package"}, "."),
		Binder:   binder,
		Outer:    outer,
		Form:     form + "-of-the-package",
		Control:  outer == OuterNothing,
		Repeated: name,
		Source:   strings.Join(lines, "\n"),
		Value:    42,
	}
}

// Programs returns the table: each binder that repeats each name, in each
// form of the function, and beside each binder and form the control whose
// binder has a name of its own. A type parameter is a binder of the forms
// that have one, and repeats the type parameter of the function around.
func Programs() []Program {
	var programs []Program
	for _, binder := range Binders {
		for _, form := range Forms {
			programs = append(programs, program(binder, OuterNothing, form))
			for _, outer := range Outers {
				if binder == BinderName && outer == OuterSelf {
					// The function's name is the name.
					continue
				}
				programs = append(programs, program(binder, outer, form))
			}
		}
	}
	// A binder inside the function that repeats one of the function's own
	// names: its parameter, or a local it declares above the binder.
	for _, form := range Forms {
		for _, binder := range []string{BinderLocal, BinderInnerParameter, BinderArm, BinderLiteral} {
			programs = append(programs, program(binder, OuterOwnParameter, form))
			if binder != BinderLocal {
				programs = append(programs, program(binder, OuterOwnLocal, form))
			}
		}
	}
	for _, form := range []string{FormTemplate, FormBound, FormConstrained, FormNeverCalled} {
		programs = append(programs, program(BinderTypeParameter, OuterNothing, form), program(BinderTypeParameter, OuterTypeParameter, form))
		// A type parameter under a name of the scope, in a function that
		// is not generic.
		for _, outer := range []string{OuterType, OuterParameter, OuterVariable, OuterFunction} {
			programs = append(programs, program(BinderTypeParameter, outer, form))
		}
	}
	// The function declared in a function of the body, with a binder
	// that repeats the function it is declared in.
	for _, form := range Forms {
		for _, binder := range []string{BinderParameter, BinderLocal} {
			programs = append(programs, nestedProgram(binder, OuterNothingNested, form), nestedProgram(binder, OuterBodyFunctionAround, form))
		}
	}
	// The same function at package level, where the names around it are
	// the package's.
	for _, form := range []string{FormFunction, FormTemplate, FormConstrained, FormNeverCalled, FormRow} {
		for _, binder := range []string{BinderParameter, BinderLocal} {
			for _, outer := range []string{OuterNothing, OuterVariable, OuterFunction} {
				programs = append(programs, packageProgram(binder, outer, form))
			}
		}
	}
	for _, form := range Forms {
		// The function's name under the name of a refinement, and a read
		// of a binding of the function around.
		programs = append(programs, program(BinderName, OuterRefinement, form))
		programs = append(programs, program(BinderNone, OuterParameter, form), program(BinderNone, OuterLocal, form))
	}
	return programs
}
