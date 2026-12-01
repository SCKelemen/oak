// Package declorder generates programs that call a generic function from
// each place the language puts its name in scope, each beside its oracle:
// the same program with the function declared first.
//
// A package has one scope (docs/spec/83-modules.md section 2), so what a
// call names does not depend on whether the declaration stands above or
// below it, in the same file or in another, and a function declared in a
// body is the function it would be at package level
// (docs/spec/10-syntax.md section 3). A program and its oracle are
// therefore one program, and every lane must give them one result. A
// generic function with a constraint was made into an instance only for
// the calls checked after its declaration: the program passed `oak vet`
// and stopped in the C compiler. That is no difference between two lanes
// that run the program, so nothing that compares their results could see
// it. Comparing with the oracle does.
package declorder

import (
	"strings"
)

// Program is one generated program and its oracle. Files and OracleFiles
// hold the sources by path: a program of one file has "main.oak" alone,
// and one that stands in a module directory has its "oak.mod" too. Value
// is what main returns.
type Program struct {
	Name               string
	Files, OracleFiles map[string]string
	Value              int
	// Refused is the code every command refuses the program and its
	// oracle with, where the call does not satisfy the function's
	// contract, and "" where the program runs.
	Refused string
	// Tests says the program is a test build: the `*_test.oak` files of
	// its package join it (docs/spec/83-modules.md section 2).
	Tests bool
}

// kind is one kind of generic declaration with one call of it. In the
// setup and the call an `@` stands before each name the declaration
// declares: it is nothing, or the name of the module block and a dot.
type kind struct {
	name string
	// types are the declarations the function and its call need: the
	// constraint, the type of the argument, its methods.
	types []string
	// function is the generic function, or the generic functions where
	// one calls the other.
	function []string
	// setup are the statements of the caller before the call, and call
	// is the call, an expression of type u32 with the value given.
	setup []string
	call  string
	value int
	// refused is the code of a call that does not satisfy the contract.
	refused string
	// packageOnly says the function is not declared in a body here.
	packageOnly bool
}

const (
	shapeXY     = "XY: type = { x: u32, y: u32 }"
	shapeTagged = "Tagged: type = { tag: u32 }"
	point       = "P: type = struct { x: u32, y: u32, tag: u32 }"
	aPoint      = "p: @P = @P { x: 3, y: 4, tag: 7 }"
	pick        = "pick[T]: (x: T, k: u32): u32 = k + u32(1)"
	sum2        = "sum2[T: XY]: (v: T): u32 = v.x + v.y"
	reader      = "Reader: interface = fn (self) read() -> i32"
)

// kinds lists the kinds of generic declaration: by what its type
// parameters are, by how the call names its instance, and by what the
// function itself calls.
var kinds = []kind{
	{
		name:     "plain",
		function: []string{pick},
		call:     "@pick(u64(0), u32(4))",
		value:    5,
	},
	{
		name:     "shape",
		types:    []string{shapeXY, point},
		function: []string{sum2},
		setup:    []string{aPoint},
		call:     "@sum2(p)",
		value:    7,
	},
	{
		name:     "two shapes",
		types:    []string{shapeXY, shapeTagged, point},
		function: []string{"tagged[T: XY & Tagged]: (v: T): u32 = v.tag + v.x"},
		setup:    []string{aPoint},
		call:     "@tagged(p)",
		value:    10,
	},
	{
		name:     "interface",
		types:    []string{reader, "Uart: type = | Port: u32 | Closed", "fn (u: Uart) read() -> i32 { 0 }"},
		function: []string{"keep[T: Reader]: (v: T, k: u32): u32 = k + u32(2)"},
		setup:    []string{"port: @Uart = @Uart.Closed"},
		call:     "@keep(port, u32(7))",
		value:    9,
	},
	{
		name:     "const",
		function: []string{"count[N: u32]: (v: [N]u32): u32 = N + v[0]"},
		setup:    []string{"a: [3]u32 = [5, 6, 7]"},
		call:     "@count(a)",
		value:    8,
	},
	{
		name:     "type and const",
		function: []string{"span_of[T, N: u32]: (v: [N]T, k: u32): u32 = k + N"},
		setup:    []string{"a: [2]u64 = [5, 6]"},
		call:     "@span_of(a, u32(4))",
		value:    6,
	},
	{
		// A function with an extensible-record parameter is a template
		// of that parameter's type (docs/spec/40-records.md section 15).
		name:     "record",
		types:    []string{point},
		function: []string{"get: (r: { row | tag: u32 }): u32 = r.tag"},
		setup:    []string{aPoint},
		call:     "@get(p)",
		value:    7,
	},
	{
		name:     "region",
		types:    []string{"Rec: type = struct { n: u32 }"},
		function: []string{"same[R]: (w: View[Rec, R]): View[Rec, R] = w"},
		setup:    []string{"rs: [1]@Rec = [@Rec { n: 5 }]", "v: []@Rec = view(&rs)"},
		call:     "@same(v)[0].n",
		value:    5,
	},
	{
		name:     "explicit",
		function: []string{pick},
		call:     "@pick[u64](0, u32(4))",
		value:    5,
	},
	{
		name:     "value",
		function: []string{pick},
		setup:    []string{"g: (u64, u32) -> u32 = @pick"},
		call:     "g(u64(0), u32(4))",
		value:    5,
	},
	{
		name:     "shape value",
		types:    []string{shapeXY, point},
		function: []string{sum2},
		setup:    []string{aPoint, "g: (@P) -> u32 = @sum2"},
		call:     "g(p)",
		value:    7,
	},
	{
		name:     "applied",
		types:    []string{"Box[T]: type = struct { v: T }"},
		function: []string{"unbox[T]: (b: Box[T]): T = b.v"},
		setup:    []string{"b: @Box[u32] = @Box { v: 6 }"},
		call:     "@unbox(b)",
		value:    6,
	},
	{
		// The function calls one declared below it. In a body that is
		// a call of a name not yet in scope
		// (docs/spec/10-syntax.md section 3), so it stays at package
		// level.
		name:        "calls a generic below it",
		function:    []string{"twice[T]: (x: T, k: u32): u32 = pick(x, k) + pick(x, k)", pick},
		call:        "@twice(u64(0), u32(4))",
		value:       10,
		packageOnly: true,
	},
	{
		name:        "calls a constrained one below it",
		types:       []string{shapeXY, point},
		function:    []string{"via[T]: (v: T): u32 = sum2(v) + u32(1)", sum2},
		setup:       []string{aPoint},
		call:        "@via(p)",
		value:       8,
		packageOnly: true,
	},
	{
		// A function declared inside a body that calls itself is refused
		// by the discipline analysis, generic or not (OAK-D0101): a call
		// of a function of a body is never a turn of a loop there. So
		// the two that call themselves stay at package level.
		name:        "recursive",
		function:    []string{"down[T]: (x: T, k: u32): u32 = k == u32(0) ? u32(3) | down(x, k - u32(1))"},
		call:        "@down(u8(0), u32(2))",
		value:       3,
		packageOnly: true,
	},
	{
		name:        "shape, recursive",
		types:       []string{shapeXY, point},
		function:    []string{"walk[T: XY]: (v: T, k: u32): u32 = k == u32(0) ? v.x | walk(v, k - u32(1))"},
		setup:       []string{aPoint},
		call:        "@walk(p, u32(2))",
		value:       3,
		packageOnly: true,
	},
	{
		name:     "shape, not satisfied",
		types:    []string{shapeXY, "Q: type = struct { x: u32 }"},
		function: []string{sum2},
		setup:    []string{"q: @Q = @Q { x: 3 }"},
		call:     "@sum2(q)",
		refused:  "OAK-T0104",
	},
	{
		name:     "interface, not satisfied",
		types:    []string{reader, "Mute: type = | On | Off"},
		function: []string{"keep[T: Reader]: (v: T, k: u32): u32 = k + u32(2)"},
		setup:    []string{"mute: @Mute = @Mute.On"},
		call:     "@keep(mute, u32(7))",
		refused:  "OAK-T0104",
	},
}

// use is one kind as one text of a program writes it: with the qualifier
// its names take where they are used, and with the function where a body
// declares it.
type use struct {
	kind
	qualifier string
	// local is the function where the caller's body declares it, and
	// nil where the package does.
	local []string
}

// statements are the statements of a caller: the setup, and the call as
// the body's result.
func (u use) statements() []string {
	replace := strings.NewReplacer("@", u.qualifier)
	var out []string
	for _, statement := range u.setup {
		out = append(out, replace.Replace(statement))
	}
	return append(out, replace.Replace(u.call))
}

// block writes a declaration with a body of statements.
func block(head string, body ...string) []string {
	out := []string{head + " {"}
	for _, line := range body {
		out = append(out, "  "+line)
	}
	return append(out, "}")
}

func join(parts ...[]string) []string {
	var out []string
	for _, part := range parts {
		out = append(out, part...)
	}
	return out
}

// declaration is what the package declares: the types, and the function
// where no body declares it; in a module block where the names are
// qualified.
func declaration(u use) []string {
	lines := join(u.types)
	if u.local == nil {
		lines = join(lines, u.function)
	}
	if u.qualifier == "" {
		return lines
	}
	out := []string{"module " + strings.TrimSuffix(u.qualifier, ".") + " {"}
	for _, line := range lines {
		out = append(out, "  pub "+line)
	}
	return append(out, "}")
}

// function is the generic function alone, and types what it needs.
func function(u use) []string { return join(u.function) }
func types(u use) []string    { return join(u.types) }

// calls writes a function of the given name whose body is the call.
func calls(name string) func(use) []string {
	return func(u use) []string {
		return block(name+": (): u32", join(u.local, u.statements())...)
	}
}

// inLocalFunction writes run with the call in a function declared in its
// body.
func inLocalFunction(u use) []string {
	return block("run: (): u32", join(u.local, block("inner: (): u32", u.statements()...), []string{"inner()"})...)
}

// inLiteral writes run with the call in a function literal.
func inLiteral(u use) []string {
	return block("run: (): u32", join(u.local, block("lit: (u32) -> u32 = fn(unused: u32): u32", u.statements()...), []string{"lit(u32(0))"})...)
}

// inGeneric writes run with the call in a generic function, whose body
// is checked where it is instantiated.
func inGeneric(u use) []string {
	return join(block("run_at[U]: (unused: U): u32", u.statements()...), []string{"", "run: (): u32 = run_at(u8(0))"})
}

// inMethod writes run with the call in a method, which a sum type has.
func inMethod(u use) []string {
	return join(
		[]string{"Holder: type = Here | There", ""},
		block("fn (h: Holder) run_it(): u32", u.statements()...),
		[]string{""},
		block("run: (): u32", "h: Holder = .Here", "h.run_it()"),
	)
}

func mainRuns(use) []string { return []string{"main: (): i32 = i32_bits_u32(run())"} }

func mainRunsTwice(use) []string {
	return []string{"main: (): i32 = i32_bits_u32(run() + again() * u32(16))"}
}

// mainCalls writes main with the call in its own body.
func mainCalls(u use) []string {
	statements := u.statements()
	last := len(statements) - 1
	statements[last] = "i32_bits_u32(" + statements[last] + ")"
	return block("main: (): i32", statements...)
}

// part is one piece of a program, in the file it stands in ("" is the
// only file of a program of one). A declaring part is what the oracle
// moves: the oracle leaves it out and declares everything first.
type part struct {
	file      string
	declaring bool
	text      func(use) []string
}

// place is where the call stands, seen from the declaration.
type place struct {
	name string
	// tests says the program is a test build.
	tests bool
	// module says the declarations stand in a module block, and inBody
	// that the body of the caller declares the function.
	module, inBody bool
	// twice says main adds a second call, sixteen times over.
	twice bool
	// typed says the place is one only for a function that needs types.
	typed bool
	parts []part
}

func declared(file string) part {
	return part{file: file, declaring: true, text: declaration}
}

func at(file string, text func(use) []string) part { return part{file: file, text: text} }

// places lists where a call stands. The first is the oracle's own order.
var places = []place{
	{name: "below", parts: []part{declared(""), at("", calls("run")), at("", mainRuns)}},
	{name: "above", parts: []part{at("", calls("run")), declared(""), at("", mainRuns)}},
	{name: "above, in main", parts: []part{at("", mainCalls), declared("")}},
	{name: "above, in a function declared in a body", parts: []part{at("", inLocalFunction), declared(""), at("", mainRuns)}},
	{name: "above, in a function literal", parts: []part{at("", inLiteral), declared(""), at("", mainRuns)}},
	{name: "above, in a generic function", parts: []part{at("", inGeneric), declared(""), at("", mainRuns)}},
	{name: "above, in a method", parts: []part{at("", inMethod), declared(""), at("", mainRuns)}},
	{name: "above and below", twice: true, parts: []part{at("", calls("run")), declared(""), at("", calls("again")), at("", mainRunsTwice)}},
	{name: "between the function and its types", typed: true, parts: []part{
		{declaring: true, text: function}, at("", calls("run")), at("", mainRuns), {declaring: true, text: types},
	}},
	{name: "another file, before", parts: []part{at("a.oak", calls("run")), at("a.oak", mainRuns), declared("z.oak")}},
	{name: "another file, after", parts: []part{declared("a.oak"), at("z.oak", calls("run")), at("z.oak", mainRuns)}},
	{name: "a test file, before", tests: true, parts: []part{at("a_test.oak", calls("run")), declared("z.oak"), at("z.oak", mainRuns)}},
	{name: "a test file, after", tests: true, parts: []part{declared("main.oak"), at("main.oak", mainRuns), at("main_test.oak", calls("run"))}},
	{name: "declared in a test file", tests: true, parts: []part{at("a.oak", calls("run")), at("a.oak", mainRuns), declared("z_test.oak")}},
	{name: "above, in a module block", module: true, parts: []part{at("", calls("run")), declared(""), at("", mainRuns)}},
	{name: "in the body", inBody: true, parts: []part{declared(""), at("", calls("run")), at("", mainRuns)}},
	{name: "in the body, called from a function declared after it", inBody: true, parts: []part{declared(""), at("", inLocalFunction), at("", mainRuns)}},
}

const (
	manifest = "module example.com/declorder\noak 0.1.0\n"
	clause   = "package main"
)

// source joins the parts of a program into its files. A program of one
// file with no module block is that file alone; any other stands in a
// module directory, each file under the package's clause.
func source(parts [][2]string, directory bool) map[string]string {
	var names []string
	texts := map[string][]string{}
	for _, part := range parts {
		name := part[0]
		if part[1] == "" {
			continue
		}
		if name == "" {
			name = "main.oak"
		}
		if _, seen := texts[name]; !seen {
			names = append(names, name)
		}
		texts[name] = append(texts[name], part[1])
	}
	directory = directory || len(names) > 1
	files := map[string]string{}
	for _, name := range names {
		pieces := texts[name]
		if directory {
			pieces = append([]string{clause}, pieces...)
		}
		files[name] = strings.Join(pieces, "\n\n") + "\n"
	}
	if directory {
		files["oak.mod"] = manifest
	}
	return files
}

func text(lines []string) string { return strings.Join(lines, "\n") }

// program writes one kind at one place, and its oracle.
func program(k kind, p place) Program {
	u := use{kind: k}
	if p.module {
		u.qualifier = "m."
	}
	first := u
	if p.inBody {
		u.local = k.function
	}
	var written, oracle [][2]string
	oracle = append(oracle, [2]string{"", text(declaration(first))})
	for _, part := range p.parts {
		written = append(written, [2]string{part.file, text(part.text(u))})
		if !part.declaring {
			oracle = append(oracle, [2]string{"", text(part.text(first))})
		}
	}
	value := k.value
	if p.twice {
		value += 16 * k.value
	}
	return Program{
		Name:        k.name + "/" + p.name,
		Files:       source(written, p.module),
		OracleFiles: source(oracle, p.module),
		Value:       value,
		Refused:     k.refused,
		Tests:       p.tests,
	}
}

// Programs returns every generated program: each kind of generic
// declaration at each place its call can stand.
func Programs() []Program {
	var programs []Program
	for _, k := range kinds {
		for _, p := range places {
			if p.inBody && k.packageOnly || p.typed && len(k.types) == 0 {
				continue
			}
			programs = append(programs, program(k, p))
		}
	}
	return programs
}
