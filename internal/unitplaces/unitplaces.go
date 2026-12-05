// Package unitplaces generates programs that hold the type `()` in every
// position a type is written, crossed with the ways a value of it is
// made, each beside its twin with a `u8` in the place of the `()`.
//
// "Unit has exactly one semantic value" (docs/spec/20-types.md section
// 2), and the compiled lanes have no storage for it: a binding of type
// `()` is refused where the program is checked (OAK-C0302,
// docs/spec/90-backend.md section 5b), a result of that type is C's
// `void`, and a payload of that type is a member that is not there. The
// other positions are what the table is for (library request D78): a
// parameter of type `()` was accepted by `oak vet` and stopped every
// build in the C compiler.
//
// Every program holds two functions over one position. `f` makes its
// value with a function that writes a global, so that a built program
// shows whether the value was made, once and in its order: main gives 42
// when the global holds the two marks in order and `f` gives its
// argument back. `p` makes the value with a function that writes
// nothing: the theorems and the session are over `p`, since a prover
// decides nothing about package state. The twin is the same text with
// `u8` for `()` and a value of that type where the unit value is made.
package unitplaces

import "strings"

// Theorem is a theorem of a program and whether it holds.
type Theorem struct {
	Name  string
	Holds bool
}

// Program is one row: a position, a way to make the value, the program
// with `()` and its twin with `u8`.
type Program struct {
	// Name is the position and the maker.
	Name, Position, Maker string
	// About says what the position is.
	About string
	// Unit is the program with `()`, Twin the same with `u8`. Each main
	// gives Value.
	Unit, Twin string
	Value      int
	// Pure and TwinPure are the two programs without the function that
	// writes a global, for a lane that takes no package state: main
	// reads p.
	Pure, TwinPure string
	// Session and TwinSession are the inputs of the interactive session:
	// the declarations `p` needs, each on a line of its own, then the
	// expressions whose answers are Answers.
	Session, TwinSession string
	Answers              []string
	// Test and TwinTest are the test files of the two programs, each for
	// a directory of its own beside a copy of the program without main.
	Test, TwinTest string
	// Theorems are the theorems of both programs, over `p`.
	Theorems []Theorem
}

// version is one of the two texts of a row: the type that stands in the
// position and how a value of it is spelled.
type version struct {
	U string
	// note is the declaration of the function that makes the value and
	// writes the global, quiet of the one that writes nothing, and zero a
	// value of the type that does nothing.
	note, quiet, zero string
	// block is a conditional whose arms are blocks, with the statement
	// each block holds.
	block func(statement4, statement5 string) string
}

var versions = []version{
	{
		U:     "()",
		note:  "note: (k: u32) { seen = seen * 10 + k }\n",
		quiet: "quiet: (k: u32) effects { } { }\n",
		zero:  "quiet(0)",
		block: func(a, b string) string { return "(k > 0 ? { " + a + " } | { " + b + " })" },
	},
	{
		U:     "u8",
		note:  "note: (k: u32): u8 { seen = seen * 10 + k; u8(0) }\n",
		quiet: "quiet: (k: u32): u8 effects { } = u8(0)\n",
		zero:  "u8(0)",
		block: func(a, b string) string { return "(k > 0 ? { " + a + "; u8(0) } | { " + b + "; u8(0) })" },
	},
}

// Makers are the ways a value of the type is made, in the table's order: a
// call of a function with no result, a conditional whose arms are blocks
// that end in a statement, a variable of the type, an arm of a conditional,
// and a match on a sum type whose arms are calls.
var Makers = []string{"call", "block", "variable", "arm", "match"}

// made is the expression that makes the value in a function, and the
// lines that stand before it. fn is the function that makes it (note or
// quiet) and loud says that it writes the global.
func (v version) made(maker, fn string, loud bool) (prefix []string, expression string) {
	switch maker {
	case "call":
		return nil, fn + "(4)"
	case "block":
		if loud {
			return nil, v.block("seen = seen * 10 + 4", "seen = seen * 10 + 5")
		}
		return nil, v.block("z: u32 = k", "z: u32 = k + 1")
	case "variable":
		return []string{"held: " + v.U + " = " + fn + "(4)"}, "held"
	case "match":
		return []string{"way: Way = .Hi"}, "(way ? | .Hi => " + fn + "(4) | .Lo => " + fn + "(5))"
	default:
		return nil, "(k > 0 ? " + fn + "(4) | " + fn + "(5))"
	}
}

// position is a place the type is written in: the declarations it needs
// and the lines of the function's body, which leave the function's value
// in r. made is the expression that makes the value, zero a second value
// of the type.
type position struct {
	name, about string
	decls       func(U string) string
	lines       func(U, made, zero string) []string
	// alone is a position that takes no maker: a declaration, with the
	// one row "declared".
	alone bool
}

func fixed(text string) func(string) string { return func(string) string { return text } }
func of(text string) func(string) string {
	return func(U string) string { return strings.ReplaceAll(text, "UNIT", U) }
}
func body(lines ...string) func(U, made, zero string) []string {
	return func(U, made, zero string) []string {
		out := make([]string, len(lines))
		for i, line := range lines {
			line = strings.ReplaceAll(line, "UNIT", U)
			line = strings.ReplaceAll(line, "MADE", made)
			out[i] = strings.ReplaceAll(line, "ZERO", zero)
		}
		return out
	}
}

// Positions are the positions of the table, in its order.
func positions() []position {
	return []position{
		{"parameter-first", "the first parameter of a function", of("g: (u: UNIT, k: u32): u32 = k\n"), body("r: u32 = g(MADE, k)"), false},
		{"parameter-last", "the last parameter of a function", of("g: (k: u32, u: UNIT): u32 = k\n"), body("r: u32 = g(k, MADE)"), false},
		{"parameter-only", "the only parameter of a function", of("g: (u: UNIT): u32 = 42\n"), body("r: u32 = g(MADE) + k - 42"), false},
		{"parameter-of-a-method", "a parameter of a method", of("Side: type = Near | Far\nfn (s: Side) take(u: UNIT, k: u32): u32 = k\n"), body("s: Side = .Near", "r: u32 = s.take(MADE, k)"), false},
		{"parameter-of-a-literal", "a parameter of a function literal", fixed(""), body("h := fn(u: UNIT, n: u32): u32 { n }", "r: u32 = h(MADE, k)"), false},
		{"parameter-of-a-generic", "the argument of a generic function, which binds its type parameter", fixed("keep[T]: (v: T, k: u32): u32 = k\n"), body("r: u32 = keep(MADE, k)"), false},
		{"type-argument-of-a-function", "a type argument of a function, written", fixed("keep[T]: (v: T, k: u32): u32 = k\n"), body("r: u32 = keep[UNIT](MADE, k)"), false},
		{"function-value-parameter", "a parameter of a function value", of("take: (u: UNIT, k: u32): u32 = k\n"), body("h: (UNIT, u32) -> u32 = take", "r: u32 = h(MADE, k)"), false},
		{"local-typed", "a local with a written type", fixed(""), body("u: UNIT = MADE", "r: u32 = k"), false},
		{"local-inferred", "a local without a written type", fixed(""), body("u := MADE", "r: u32 = k"), false},
		{"field", "a field of a record", of("Box: type = struct { u: UNIT, n: u32 }\n"), body("b := Box { u: MADE, n: k }", "r: u32 = b.n"), false},
		{"payload-only", "the only payload of a sum type", of("Opt: type = None | Some: UNIT\n"), body("o: Opt = .Some(MADE)", "r: u32 = o ? .Some(w) => k | .None => 0"), false},
		{"payload-of-several", "one payload of several", of("Three: type = | A: UNIT | B: u32 | C\n"), body("o: Three = .A(MADE)", "r: u32 = o ? | .A(w) => k | .B(n) => n | .C => 0"), false},
		{"payload-of-an-indexed-instance", "the payload of an instance of an indexed sum type", of("Ix[T]: type = | A: UNIT => Ix[u32] | B: Bool => Ix[Bool]\n"), body("o: Ix[u32] = .A(MADE)", "r: u32 = o ? .A(w) => k"), false},
		{"element-of-an-array", "an element of an array that is an argument", of("g: (a: [2]UNIT, k: u32): u32 = k\n"), body("r: u32 = g([MADE, ZERO], k)"), false},
		{"element-of-a-view", "an element of a view", of("g: (v: []UNIT, k: u32): u32 = k + len(v) - 2\n"), body("a: [2]UNIT = [MADE, ZERO]", "r: u32 = g(view(&a), k)"), false},
		{"element-of-a-span", "an element of a span", of("g: (s: [*]UNIT, k: u32): u32 = k + len(s) - 2\n"), body("a: [2]UNIT = [MADE, ZERO]", "r: u32 = g(span(&a), k)"), false},
		{"type-argument-of-a-record", "a type argument of a record", fixed("Cell[T]: type = struct { held: T, n: u32 }\n"), body("c: Cell[UNIT] = Cell { held: MADE, n: k }", "r: u32 = c.n"), false},
		{"type-argument-of-a-sum", "a type argument of a sum type", fixed("Got[T]: type = | Some: T | None\n"), body("o: Got[UNIT] = .Some(MADE)", "r: u32 = o ? .Some(w) => k | .None => 0"), false},
		{"scrutinee", "the value a match inspects", fixed(""), body("r: u32 = MADE ? _ => k"), false},
		{"arm", "the value of an arm of a conditional that is a statement", fixed(""), body("k > 1000 ? ZERO | MADE", "r: u32 = k"), false},
		{"operand-of-equality", "an operand of ==", fixed(""), body("r: u32 = (MADE == ZERO) ? k | 0"), false},
		{"value-of-a-try", "the value a try binds", of("Result[A, E]: type = | Ok: A | Err: E\nstep: (u: UNIT, k: u32): Result[u32, u32] {\n  w: UNIT = try wrap(u, k)\n  .Ok(k)\n}\nwrap: (u: UNIT, k: u32): Result[UNIT, u32] = k > 1000 ? .Err(k) | .Ok(u)\n"), body("r: u32 = step(MADE, k) ? | .Ok(v) => v | .Err(e) => 0"), false},
		{"value-of-a-try-discarded", "the value of a try that is discarded", of("Result[A, E]: type = | Ok: A | Err: E\nstep: (k: u32): Result[u32, u32] {\n  _ = try wrap(k)\n  .Ok(k)\n}\nwrap: (k: u32): Result[UNIT, u32] = k > 1000 ? .Err(k) | .Ok(ZEROVALUE)\n"), body("r: u32 = step(k) ? | .Ok(v) => v | .Err(e) => 0"), true},
		{"result", "the result of a function", of("g: (k: u32): UNIT = ZEROVALUE\n"), body("g(k)", "r: u32 = k"), true},
		{"function-value-result", "the result of a function value", of("g: (k: u32): UNIT = ZEROVALUE\n"), body("h: (u32) -> UNIT = g", "h(k)", "r: u32 = k"), true},
		{"global", "a global", of("stock: UNIT\n"), body("r: u32 = k"), true},
		{"parameter-of-an-extern", "a parameter of an extern", of("ext: (u: UNIT, n: c.Int): c.Int = c.extern(\"abs\")\n"), body("r: u32 = k"), true},
		{"parameter-of-a-kernel", "a parameter of a kernel", of("scale: (gid: u32, u: UNIT, y: [*]u32): () (kernel) = {\n  gid < len(y) ? { y[gid] = y[gid] + 1 }\n}\n"), body("r: u32 = k"), true},
		{"parameter-of-a-theorem", "a parameter of a theorem", of("law: theorem (u: UNIT) { 42 == 42 }\n"), body("r: u32 = k"), true},
		{"operand-of-size-of", "the operand of size_of", fixed(""), body("r: u32 = k + size_of[UNIT]() - size_of[UNIT]()"), true},
		{"base-of-a-refinement", "the base of a refinement", of("Tiny: type = UNIT where true\n"), body("r: u32 = k"), true},
	}
}

const theorems = "gives: theorem () { p(42) == 42 }\nmisses: theorem () { p(42) == 41 }\n"

// way is the sum type the maker "match" inspects.
const way = "Way: type = Hi | Lo\n"

// function is the text of a function over the position: name is f or p.
func function(name string, lines []string, marks bool) string {
	var b strings.Builder
	b.WriteString(name + ": (k: u32): u32 {\n")
	for _, line := range lines {
		b.WriteString("  " + line + "\n")
	}
	if marks {
		b.WriteString("  mark(2)\n")
	}
	b.WriteString("  r\n}\n")
	return b.String()
}

// text is the program of a position, a maker and a version, the input of
// its session, and its test file.
func text(v version, at position, maker string) (program, pure, session, test string) {
	decls := strings.ReplaceAll(at.decls(v.U), "ZEROVALUE", v.zero)
	loudPrefix, loud := v.made(maker, "note", true)
	quietPrefix, quiet := v.made(maker, "quiet", false)
	if at.alone {
		loudPrefix, quietPrefix = nil, nil
	}
	f := function("f", append(loudPrefix, at.lines(v.U, loud, v.zero)...), true)
	p := function("p", append(quietPrefix, at.lines(v.U, quiet, v.zero)...), false)
	head := "seen: u32 = 0\nmark: (k: u32) { seen = seen * 10 + k }\n" + v.note + v.quiet + way + decls
	program = head + f + p + theorems
	if at.alone {
		// No value is made by a function that writes: main reads p.
		program += "main: (): i32 = i32(u8_trunc_u32(p(42)))\n"
	} else {
		program += "main: (): i32 {\n  r: u32 = f(42)\n  i32(u8_trunc_u32(seen + r - 42))\n}\n"
	}
	// The session takes one declaration a line.
	flat := func(s string) string {
		var out []string
		for _, declaration := range splitDeclarations(s) {
			line := strings.Join(strings.Fields(strings.ReplaceAll(declaration, "\n", " ; ")), " ")
			line = strings.ReplaceAll(strings.ReplaceAll(line, "{ ; ", "{ "), " ; }", " }")
			out = append(out, line)
		}
		return strings.Join(out, "\n") + "\n"
	}
	pure = v.quiet + way + decls + p + theorems + "main: (): i32 = i32(u8_trunc_u32(p(42)))\n"
	session = flat(v.quiet+way+decls+p) + "p(42)\np(42) == 42\np(42) == 41\n"
	test = "import(testing)\n\nTestRow: (): () {\n  test_check(p(42) == 42, u32(1))\n}\n"
	return program, pure, session, test
}

// splitDeclarations cuts a text at the lines that begin a declaration.
func splitDeclarations(s string) []string {
	var out []string
	for _, line := range strings.Split(strings.TrimSuffix(s, "\n"), "\n") {
		if len(out) != 0 && (strings.HasPrefix(line, " ") || line == "}") {
			out[len(out)-1] += "\n" + line
			continue
		}
		out = append(out, line)
	}
	return out
}

// Programs are the rows of the table.
func Programs() []Program {
	var out []Program
	for _, at := range positions() {
		makers := Makers
		if at.alone {
			makers = []string{"declared"}
		}
		for _, maker := range makers {
			row := Program{Name: at.name + "." + maker, Position: at.name, Maker: maker, About: at.about, Value: 42,
				Answers: []string{"42", "true", "false"}, Theorems: []Theorem{{"gives", true}, {"misses", false}}}
			row.Unit, row.Pure, row.Session, row.Test = text(versions[0], at, maker)
			row.Twin, row.TwinPure, row.TwinSession, row.TwinTest = text(versions[1], at, maker)
			out = append(out, row)
		}
	}
	// A test takes no parameter of its own: the row is its test file.
	parameter := Program{Name: "parameter-of-a-test.declared", Position: "parameter-of-a-test", Maker: "declared", About: "a parameter of a test", Value: 42,
		Answers: []string{"42", "true", "false"}, Theorems: []Theorem{{"gives", true}, {"misses", false}}}
	alone := position{"parameter-of-a-test", "a parameter of a test", fixed(""), body("r: u32 = k"), true}
	parameter.Unit, parameter.Pure, parameter.Session, _ = text(versions[0], alone, "declared")
	parameter.Twin, parameter.TwinPure, parameter.TwinSession, _ = text(versions[1], alone, "declared")
	parameter.Test = "import(testing)\n\nTestRow: (u: ()): () {\n  test_check(p(42) == 42, u32(1))\n}\n"
	parameter.TwinTest = "import(testing)\n\nTestRow: (u: u8): () {\n  test_check(p(42) == 42, u32(1))\n}\n"
	return append(out, parameter)
}
