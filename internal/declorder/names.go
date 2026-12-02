package declorder

import (
	"slices"
	"strings"
)

// NameProgram is one generated program about what a name means in the body
// of a function declared inside a body, and its oracle: the same program
// with the body's declaration under a name of its own, and the function
// naming the declaration that the rule of scope gives it.
//
// The name of a declaration of a body is in scope from the declaration to
// the end of its block (docs/spec/10-syntax.md section 3). A function
// declared in that body after it names the body's declaration. One
// declared before it names what the name meant there: a function of the
// package, or nothing. The rule is the same for a generic function, whose
// body is read when an instance is made: the instance named whatever the
// body held by then, or the package's function where the body's hides it,
// and every lane returned the other function's value.
type NameProgram struct {
	Name           string
	Source, Oracle string
	// Value is what main returns where the program runs.
	Value int
	// Refused is the code every command refuses the program with, where
	// the name is not in scope in the function, and "" where it is.
	Refused string
	// Captures is the binding of the function around it that the function
	// reads, and OracleCaptures its name in the oracle: the two programs
	// are refused where code is generated (OAK-T0401) and run by a command
	// that generates none.
	Captures, OracleCaptures string
	// CompiledOnly says the program calls foreign code, which the
	// interpreter does not.
	CompiledOnly bool
}

// named is one kind of declaration a body can hold, under the name pick.
type named struct {
	name string
	// types are what the declaration and its call need of the package.
	types []string
	// body is the declaration, with `@` for its name, and call is what
	// the function writes to use it, an expression of type i32 that is 2
	// for the body's declaration.
	body, call string
	// plain and generic are the package's function of the same name, by
	// its kind, where the body's may stand beside one, and binding the
	// package's binding of that name where the body's may not: the call
	// is 1 for each.
	plain, generic, binding string
	// capture says the function that reads the declaration reads a
	// binding, and foreign that the declaration is foreign code.
	capture, foreign bool
}

var nameds = []named{
	{
		name:    "a function",
		body:    "@: (x: u8): i32 = i32(2)",
		call:    "@(u8(0))",
		plain:   "pick: (x: u8): i32 = i32(1)",
		generic: "pick[T]: (x: T): i32 = i32(1)",
	},
	{
		name:    "a generic function",
		body:    "@[T]: (x: T): i32 = i32(2)",
		call:    "@(u8(0))",
		plain:   "pick: (x: u8): i32 = i32(1)",
		generic: "pick[T]: (x: T): i32 = i32(1)",
	},
	{
		name:    "a constrained generic function",
		types:   []string{shapeXY, point},
		body:    "@[T: XY]: (x: T): i32 = i32(2)",
		call:    "@(P { x: 3, y: 4, tag: 7 })",
		plain:   "pick: (x: P): i32 = i32(1)",
		generic: "pick[T]: (x: T): i32 = i32(1)",
	},
	{
		// A local under the name of a binding of the package is no
		// program (docs/spec/83-modules.md section 3.4): the body's
		// binding stands alone, and the package's is the control.
		name:    "a binding",
		body:    "@: i32 = i32(2)",
		call:    "@",
		binding: "pick: i32 = i32(1)",
		capture: true,
	},
	{
		name:    "an extern binding",
		body:    `@: (v: c.Int): c.Int = c.extern("abs")`,
		call:    "i32(@(c.Int(-2)))",
		plain:   "pick: (v: c.Int): c.Int = c.Int(1)",
		foreign: true,
	},
}

// user is one kind of function declared inside a body that names the
// declaration: text writes it around the expression it returns, types are
// what it needs of the package, and setup and call are how the body calls
// it.
type user struct {
	name  string
	types []string
	text  func(expression string) string
	setup []string
	call  string
}

var users = []user{
	{
		name: "a function",
		text: func(expression string) string { return "use: (a: u16): i32 = " + expression },
		call: "use(u16(0))",
	},
	{
		name: "a generic function",
		text: func(expression string) string { return "use[T]: (a: T): i32 = " + expression },
		call: "use(u16(0))",
	},
	{
		// A function with a constraint is checked where it is declared,
		// against its contract, and again in each instance
		// (docs/spec/20-types.md section 11.2).
		name:  "a constrained function",
		types: []string{shapeXY, point},
		text:  func(expression string) string { return "use[T: XY]: (a: T): i32 = " + expression },
		setup: []string{aPointOfThePackage},
		call:  "use(p)",
	},
}

const aPointOfThePackage = "p: P = P { x: 3, y: 4, tag: 7 }"

// Where the body declares the name, seen from the function that names it.
const (
	notDeclared = iota
	declaredBefore
	declaredAfter
)

// nameProgram writes one program: the package's declaration of the name,
// if it has one, the body's before or after the function that names it,
// and the oracle when the name is in scope in that function.
func nameProgram(r user, n named, packaged, beside string, where int) NameProgram {
	name := r.name + " names " + n.name + "/"
	switch where {
	case declaredBefore:
		name += "declared before it"
	case declaredAfter:
		name += "declared after it"
	default:
		name += "of the package"
	}
	if where != notDeclared {
		name += "/" + beside
	}
	program := NameProgram{Name: name, CompiledOnly: n.foreign}

	// write is the program with the body's declaration under the given
	// name, and the function naming the given one.
	write := func(body, names string) string {
		out := join(r.types)
		for _, declared := range n.types {
			if !slices.Contains(out, declared) {
				out = append(out, declared)
			}
		}
		if packaged != "" {
			out = append(out, packaged)
		}
		if len(out) != 0 {
			out = append(out, "")
		}
		declaration := strings.ReplaceAll(n.body, "@", body)
		var statements []string
		if where == declaredBefore {
			statements = append(statements, declaration)
		}
		statements = append(statements, r.text(strings.ReplaceAll(n.call, "@", names)))
		if where == declaredAfter {
			statements = append(statements, declaration)
		}
		statements = append(statements, r.setup...)
		statements = append(statements, r.call)
		out = append(out, block("run: (): i32", statements...)...)
		out = append(out, "", "main: (): i32 = run()")
		return text(out) + "\n"
	}
	program.Source = write("pick", "pick")
	switch {
	case where == declaredBefore:
		// The body's declaration is in scope in the function.
		program.Value = 2
		program.Oracle = write("pick_2", "pick_2")
		if n.capture {
			program.Captures, program.OracleCaptures = "pick", "pick_2"
		}
	case packaged != "":
		// The body declares the name after the function, or not at all:
		// the function names the package's.
		program.Value = 1
		program.Oracle = write("pick_2", "pick")
	default:
		// The name is declared after the function and nowhere else.
		program.Refused = "OAK-T1001"
	}
	return program
}

// NamesInBodies returns the generated programs about names: each kind of
// function declared inside a body, naming each kind of declaration a body
// can hold, a function, a generic function with a constraint or without,
// a binding and an extern binding, declared before the function and after
// it, alone and beside a function of the package with the same name.
func NamesInBodies() []NameProgram {
	var programs []NameProgram
	for _, r := range users {
		for _, n := range nameds {
			for _, where := range []int{declaredBefore, declaredAfter} {
				programs = append(programs, nameProgram(r, n, "", "alone", where))
				if n.plain != "" {
					programs = append(programs, nameProgram(r, n, n.plain, "beside a package function", where))
				}
				if n.generic != "" {
					programs = append(programs, nameProgram(r, n, n.generic, "beside a generic package function", where))
				}
			}
			if n.binding != "" {
				// The control: a binding of the package is static
				// storage, which a function of a body reads on every lane.
				programs = append(programs, nameProgram(r, n, n.binding, "", notDeclared))
			}
		}
	}
	return programs
}
