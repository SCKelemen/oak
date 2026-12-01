// Package localdecls generates programs that declare a function of one
// name in more than one place, each beside its oracle: the same program
// with every declaration under a name of its own.
//
// A name stands for the declaration its scope gives it
// (docs/spec/10-syntax.md section 3, docs/spec/20-types.md section 11.2),
// so a program and its oracle are one program, and every lane must give
// them one result. The generic functions of a unit were kept by the name
// the program wrote, and a function declared inside a body replaced, or
// shared the instances of, another function of that name: every lane gave
// the wrong value, and no lane differed from another, so nothing that
// compares lanes could see it. Comparing with the oracle does.
package localdecls

import (
	"fmt"
	"strings"
)

// Program is one generated program and its oracle. Files and OracleFiles
// hold the sources by path: a program of one file has "main.oak" alone,
// and one with packages has its "oak.mod" too. Value is what main returns:
// each call adds the mark of the declaration the source says it calls,
// 1, 2 or 3, at a place of its own in base four.
type Program struct {
	Name               string
	Files, OracleFiles map[string]string
	Value              int
	// Module says the program stands in a module directory: it has
	// packages or module blocks.
	Module bool
}

// writer builds one text of a program: name gives the name of a
// declaration, which is the shared one or its own.
type writer struct {
	generic bool
	name    func(declaration int) string
}

// declare writes the declaration of the function with the given mark,
// taking a value of the named type first.
func (w writer) declare(declaration int, typ string) string {
	if w.generic {
		return fmt.Sprintf("%s[T]: (x: T, k: u32): u32 = k + u32(%d)", w.name(declaration), declaration+1)
	}
	return fmt.Sprintf("%s: (x: %s, k: u32): u32 = k + u32(%d)", w.name(declaration), typ, declaration+1)
}

// call writes a call of the declaration at the type, qualified where the
// declaration is a member.
func (w writer) call(qualifier string, declaration int, typ string) string {
	return fmt.Sprintf("%s%s(%s(0), u32(0))", qualifier, w.name(declaration), typ)
}

// shape writes the files of one program with a writer, and says what main
// returns.
type shape struct {
	name   string
	module bool
	files  func(w writer) map[string]string
	value  int
}

const manifest = "module example.com/localdecls\noak 0.1.0\n"

func lines(text ...string) string { return strings.Join(text, "\n") + "\n" }

// shapes lists the programs of one kind of function.
func shapes(generic bool) []shape {
	var out []shape
	add := func(name string, value int, text func(w writer) string) {
		out = append(out, shape{name: name, value: value, files: func(w writer) map[string]string {
			return map[string]string{"main.oak": text(w)}
		}})
	}
	bools := []bool{true, false}
	word := func(yes bool, a, b string) string {
		if yes {
			return a
		}
		return b
	}
	// second is the type the second declaration is called at.
	second := func(two bool) string { return word(two, "u64", "u32") }
	// used is the call of a declaration, or nothing where it is not
	// called, and mark what that adds.
	used := func(w writer, called bool, declaration int, typ string) string {
		if called {
			return w.call("", declaration, typ)
		}
		return "u32(0)"
	}
	mark := func(called bool, declaration int) int {
		if called {
			return declaration + 1
		}
		return 0
	}

	add("package", 1, func(w writer) string {
		return lines(w.declare(0, "u32"), "", "main: (): i32 = i32_bits_u32("+w.call("", 0, "u32")+")")
	})

	for _, called := range bools {
		for _, two := range bools {
			for _, first := range bools {
				variant := word(called, "called", "not called") + "/" + word(two, "two types", "one type") + "/" + word(first, "body first", "body last")
				typ := second(two)

				// The package declares one, and a body declares its own.
				inner := mark(called, 1)
				add("a body/"+variant, 1+4*inner, func(w writer) string {
					call := used(w, called, 1, typ)
					body := lines("inner: (): u32 {", "  "+w.declare(1, typ), "  "+call, "}")
					rest := lines(w.declare(0, "u32"), "", "outer: (): u32 = "+w.call("", 0, "u32"))
					main := "main: (): i32 = i32_bits_u32(outer() + inner() * u32(4))\n"
					if first {
						return body + "\n" + rest + "\n" + main
					}
					return rest + "\n" + body + "\n" + main
				})
				// The same with the body between the package's declaration
				// and the function that calls it: the order in which a
				// body's declaration was the last one kept under the name.
				if first {
					add("a body/"+word(called, "called", "not called")+"/"+word(two, "two types", "one type")+"/body between", 1+4*inner, func(w writer) string {
						call := used(w, called, 1, typ)
						return lines(w.declare(0, "u32"), "",
							"inner: (): u32 {", "  "+w.declare(1, typ), "  "+call, "}", "",
							"outer: (): u32 = "+w.call("", 0, "u32"), "",
							"main: (): i32 = i32_bits_u32(outer() + inner() * u32(4))")
					})
					add("a test body/"+word(called, "called", "not called")+"/"+word(two, "two types", "one type")+"/body between", 1+4*inner, func(w writer) string {
						call := used(w, called, 1, typ)
						return lines(w.declare(0, "u32"), "",
							"TestLocal: (): u32 {", "  "+w.declare(1, typ), "  "+call, "}", "",
							"outer: (): u32 = "+w.call("", 0, "u32"), "",
							"main: (): i32 = i32_bits_u32(outer() + TestLocal() * u32(4))")
					})
				}

				// Two bodies each declare their own.
				add("two bodies/"+variant, 1+4*inner, func(w writer) string {
					call := used(w, called, 1, typ)
					one := lines("first: (): u32 {", "  "+w.declare(0, "u32"), "  "+w.call("", 0, "u32"), "}")
					other := lines("second: (): u32 {", "  "+w.declare(1, typ), "  "+call, "}")
					main := "main: (): i32 = i32_bits_u32(first() + second() * u32(4))\n"
					if first {
						return other + "\n" + one + "\n" + main
					}
					return one + "\n" + other + "\n" + main
				})

				// The two arms of a conditional each declare their own.
				add("two arms/"+variant, 1+4*inner, func(w writer) string {
					call := used(w, called, 1, typ)
					one := lines("    "+w.declare(0, "u32"), "    "+w.call("", 0, "u32"))
					other := lines("    "+w.declare(1, typ), "    "+call)
					arms := "  flag ? {\n" + one + "  } | {\n" + other + "  }\n"
					if first {
						arms = "  flag ? {\n" + other + "  } | {\n" + one + "  }\n"
					}
					return "both: (flag: Bool): u32 {\n" + arms + "}\n\n" +
						fmt.Sprintf("main: (): i32 = i32_bits_u32(both(%t) + both(%t) * u32(4))\n", !first, first)
				})

				// The package declares one, and a test body its own.
				add("a test body/"+variant, 1+4*inner, func(w writer) string {
					call := used(w, called, 1, typ)
					body := lines("TestLocal: (): u32 {", "  "+w.declare(1, typ), "  "+call, "}")
					rest := lines(w.declare(0, "u32"), "", "outer: (): u32 = "+w.call("", 0, "u32"))
					main := "main: (): i32 = i32_bits_u32(outer() + TestLocal() * u32(4))\n"
					if first {
						return body + "\n" + rest + "\n" + main
					}
					return rest + "\n" + body + "\n" + main
				})
			}

			// A body declares one, and a function declared inside that
			// body declares its own; the package has a third.
			variant := word(called, "called", "not called") + "/" + word(two, "two types", "one type")
			typ := second(two)
			inner := mark(called, 1)
			add("a body inside a body/"+variant, 3+4*1+16*inner, func(w writer) string {
				call := used(w, called, 1, typ)
				return lines(
					w.declare(2, "u32"),
					"",
					"outer: (): u32 {",
					"  "+w.declare(0, "u32"),
					"  helper: (): u32 {",
					"    "+w.declare(1, typ),
					"    "+call,
					"  }",
					"  "+w.call("", 0, "u32")+" * u32(4) + helper() * u32(16)",
					"}",
					"",
					"main: (): i32 = i32_bits_u32("+w.call("", 2, "u32")+" + outer())",
				)
			})
		}
	}

	// Two packages and the root each declare one: right before this
	// change, since a package's members have names of their package.
	out = append(out, shape{name: "two packages", module: true, value: 1 + 4*2 + 16*3, files: func(w writer) map[string]string {
		return map[string]string{
			"oak.mod":         manifest,
			"left/left.oak":   lines("package left", "", "pub "+w.declare(0, "u32")),
			"right/right.oak": lines("package right", "", "pub "+w.declare(1, "u32")),
			"main.oak": lines("package main", "",
				`import("example.com/localdecls/left")`, `import("example.com/localdecls/right")`, "",
				w.declare(2, "u32"), "",
				"main: (): i32 = i32_bits_u32("+w.call("left.", 0, "u32")+" + "+w.call("right.", 1, "u32")+" * u32(4) + "+w.call("", 2, "u32")+" * u32(16))"),
		}
	}})
	// Two module blocks each declare one: right before this change too.
	out = append(out, shape{name: "two modules", module: true, value: 1 + 4*2, files: func(w writer) map[string]string {
		return map[string]string{
			"oak.mod": manifest,
			"main.oak": lines("package main", "",
				"module left {", "  pub "+w.declare(0, "u32"), "}", "",
				"module right {", "  pub "+w.declare(1, "u32"), "}", "",
				"main: (): i32 = i32_bits_u32("+w.call("left.", 0, "u32")+" + "+w.call("right.", 1, "u32")+" * u32(4))"),
		}
	}})
	return out
}

// Programs returns every generated program: each shape for a generic
// function and for one that is not.
func Programs() []Program {
	var programs []Program
	for _, generic := range []bool{true, false} {
		kind := "plain"
		if generic {
			kind = "generic"
		}
		shared := writer{generic: generic, name: func(int) string { return "pick" }}
		apart := writer{generic: generic, name: func(declaration int) string { return fmt.Sprintf("pick_%d", declaration) }}
		for _, s := range shapes(generic) {
			programs = append(programs, Program{
				Name:        kind + "/" + s.name,
				Files:       s.files(shared),
				OracleFiles: s.files(apart),
				Value:       s.value,
				Module:      s.module,
			})
		}
	}
	return programs
}
