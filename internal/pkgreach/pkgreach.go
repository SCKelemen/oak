// Package pkgreach generates the programs that hold one rule of the module
// system (docs/spec/83-modules.md section 3.4): an unqualified name in a
// package means a binding of its function, a declaration of its package, a
// name one of its imports binds, a name of the spliced standard library or
// a builtin of the language, and nothing else. In particular it never
// means a declaration of the package that imports it.
//
// The program the checker reads is one flat tree, in which the members of
// every package but the root stand under internal names and the members of
// the root under the names the program gave them (section 7). A name that a
// package did not bind was left as it was written, and met the root's
// declaration of that spelling: the package called the root's function,
// read and wrote its binding, and named its types, and what the package
// meant depended on the program that imported it.
//
// The spliced bootstrap library is the other package that stands in the
// flat program beside the root (section 9), and the same rule holds for
// it from the other side: what the library takes from the language (a
// float intrinsic it calls, a compiler-known library it names a member
// of) is the language's, whatever the program declares under the name
// (spliced.go).
//
// A cell is one kind of declaration named in one position. It holds up to
// three programs of the module example.com/reach, whose package `geo`
// names the declaration:
//
//   - reach: only the root declares it. The program is refused, with the
//     diagnostic the package gets when nobody declares the name.
//   - own: the package declares it, and the root declares something else
//     under the same name. The program builds, and gives what the package's
//     own declaration gives, 42.
//   - absent: nobody declares it. The program is refused; its diagnostic is
//     what "reach" is held to.
//
// The other cells are written out one by one: what stands outside the
// table's shape (a second package, a test file of the root, a nested
// module, the root naming what a package keeps private), and the controls,
// which are programs that write the spelling of a root member where it
// names something else, and keep building.
package pkgreach

import (
	"sort"
	"strings"
)

// Module is the path of the module every program stands in.
const Module = "example.com/reach"

// Manifest is the oak.mod of every program.
const Manifest = "module " + Module + "\noak 0.1.0\n"

// Program is one module directory and what the compiler owes it.
type Program struct {
	// Role is "reach", "own", "absent" or "control", and for a program
	// about the spliced library "holds" or "fails", by its theorem.
	Role string
	// Files are the files of the module directory, by path.
	Files map[string]string
	// Alone says the program is its file main.oak given to a command by
	// itself, as `oak vet main.oak`, and no directory.
	Alone bool
	// Builds says the program builds, and main returns Value; a program
	// that does not build is refused.
	Builds bool
	Value  int
	// Code, when set, is a diagnostic code the refusal carries. A reach
	// names none: it is held to what its absent program gets.
	Code string
	// Tests says the program is the test build of its root, which the
	// root's *_test.oak files join.
	Tests bool
	// CompiledOnly leaves the interpreter out: the program asks a layout
	// question or calls a foreign function.
	CompiledOnly bool
	// Theorem names the theorem a prover is asked about, and Holds says
	// whether it is true: a true one is decided, a false one never is.
	Theorem string
	Holds   bool
	// HostLinked says the program imports the testing library, whose
	// functions report to a host that `oak test` links: a native build of
	// the program by itself keeps the library's reporting functions and
	// does not link where it lowers them.
	HostLinked bool
	// Left is what the compiler still does with the program, where that
	// is not what Builds and Code say, and who repairs it. A reader of the
	// table sees it; nothing is held to it.
	Left string
}

// Cell is one kind of declaration named in one position.
type Cell struct {
	Kind     string
	Position string
	Programs []Program
}

// Name is the cell's name in a test and in a directory.
func (c Cell) Name() string {
	return slug(c.Kind) + "/" + slug(c.Position)
}

// Program returns the cell's program of a role.
func (c Cell) Program(role string) (Program, bool) {
	for _, p := range c.Programs {
		if p.Role == role {
			return p, true
		}
	}
	return Program{}, false
}

func slug(text string) string {
	var out strings.Builder
	dash := false
	for _, r := range strings.ToLower(text) {
		switch {
		case r >= 'a' && r <= 'z' || r >= '0' && r <= '9':
			if dash && out.Len() > 0 {
				out.WriteByte('-')
			}
			dash = false
			out.WriteRune(r)
		default:
			dash = true
		}
	}
	return out.String()
}

// Paths lists a program's files in order.
func (p Program) Paths() []string {
	paths := make([]string, 0, len(p.Files))
	for path := range p.Files {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	return paths
}

// shape is a cell of the table's shape: one declaration, named by the
// package in one position.
type shape struct {
	kind, position string
	// decl is the declaration as the package declares it for itself: with
	// it, use gives 42.
	decl string
	// other is what the root declares under the same name in the program
	// where the package has its own: another value, or another form that
	// the package's use does not fit.
	other string
	// extra is what else the package declares.
	extra string
	// use is the package's `pub run: (): u32`.
	use          string
	compiledOnly bool
	// nested says the cell is also built with the package as a nested
	// module of the root's file (section 3.5).
	nested bool
	// left is Program.Left of the reach.
	left string
}

const (
	helper      = "helper: (x: u32): u32 = x + u32(40)"
	otherHelper = "helper: (x: u32): u32 = x + u32(50)"
	pick        = "pick[T]: (a: T, b: u32): u32 = b + u32(40)"
	otherPick   = "pick[T]: (a: T, b: u32): u32 = b + u32(50)"
	limit       = "limit: u32 = 40"
	otherLimit  = "limit: u32 = 50"
	table       = "table: [3]u32 = [40, 1, 1]"
	otherTable  = "table: [3]u32 = [50, 1, 1]"
	vec         = "Vec: type = struct { x: u32, pad: [40]u8 }"
	otherVec    = "Vec: type = struct { x: u32, pad: [48]u8 }"
	pt          = "Pt: type = struct { x: u32, y: u32 }"
	otherPt     = "Pt: type = struct { x: u32, y: u32, z: u32 }"
	fig         = "Fig: type = Circle: u32 | Tri: u32"
	otherFig    = "Fig: type = Tri: u32 | Sq: u32"
	// A second sum type with a variant of the same name: a label alone
	// has two to choose from where both are in scope.
	shapeSum   = "Shape: type = Circle: u32 | Sq: u32"
	xy         = "XY: type = { x: u32, y: u32 }"
	otherXY    = "XY: type = { x: u32, z: u32 }"
	reader     = "Reader: interface = fn (self) read() -> i32"
	otherRead  = "Reader: interface = fn (self) write() -> i32"
	jsonTag    = "json: tag = { name: string }"
	otherTag   = "json: tag = { field: u32 }"
	three      = "three: theorem () { u32(1) + u32(2) == u32(3) }"
	otherThree = "three: theorem (x: u8) { x == x }"
	cAbs       = `c_abs: (x: c.Int): c.Int = c.extern("abs")`
	otherCAbs  = "c_abs: u32 = 7"
)

var shapes = []shape{
	{
		kind: "function", position: "callee", nested: true,
		decl: helper, other: otherHelper,
		use: "pub run: (): u32 = helper(u32(2))",
	},
	{
		kind: "function", position: "value, as an argument",
		decl: helper, other: otherHelper,
		extra: "apply: (f: (u32) -> u32, x: u32): u32 = f(x)",
		use:   "pub run: (): u32 = apply(helper, u32(2))",
	},
	{
		kind: "function", position: "callee, in a generic function",
		decl: helper, other: otherHelper,
		extra: "inner[T]: (x: T): u32 = helper(u32(2))",
		use:   "pub run: (): u32 = inner(u8(0))",
	},
	{
		kind: "function", position: "callee, in a function declared in a body",
		decl: helper, other: otherHelper,
		use: block("pub run: (): u32", "inner: (): u32 = helper(u32(2))", "inner()"),
	},
	{
		kind: "function", position: "callee, in a theorem",
		decl: helper, other: otherHelper,
		extra: "holds: theorem () { helper(u32(2)) == u32(42) }",
		use:   "pub run: (): u32 = 42",
	},
	{
		kind: "generic function", position: "callee",
		decl: pick, other: otherPick,
		use: "pub run: (): u32 = pick(u8(0), u32(2))",
	},
	{
		kind: "generic function", position: "callee, with its type argument",
		decl: pick, other: otherPick,
		use: "pub run: (): u32 = pick[u8](u8(0), u32(2))",
	},
	{
		kind: "binding", position: "value", nested: true,
		decl: limit, other: otherLimit,
		use: "pub run: (): u32 = limit + u32(2)",
	},
	{
		kind: "binding", position: "assigned",
		decl: limit, other: otherLimit,
		use: block("pub run: (): u32", "limit = limit + u32(2)", "limit"),
	},
	{
		kind: "binding", position: "borrowed",
		decl: table, other: otherTable,
		use: block("pub run: (): u32", "v: []u32 = view(&table)", "v[0] + u32(2)"),
	},
	{
		kind: "constant", position: "value, in a static initializer",
		decl: limit, other: otherLimit,
		extra: "sum: u32 = limit + 2",
		use:   "pub run: (): u32 = sum",
	},
	{
		kind: "type", position: "type, of a local", nested: true,
		decl: vec, other: otherVec,
		use: block("pub run: (): u32", "v: Vec", "v.x = 2", "len(v.pad) + v.x"),
	},
	{
		kind: "type", position: "type, of a parameter",
		decl: pt, other: otherPt,
		extra: "norm: (p: Pt): u32 = p.x + p.y",
		use:   block("pub run: (): u32", "q: Pt", "q.x = 40", "q.y = 2", "norm(q)"),
	},
	{
		kind: "type", position: "type, of a result",
		decl: vec, other: otherVec,
		extra: block("make: (): Vec", "v: Vec", "v.x = 2", "v"),
		use:   block("pub run: (): u32", "v := make()", "len(v.pad) + v.x"),
	},
	{
		kind: "type", position: "a field's type",
		decl: vec, other: otherVec,
		extra: "Box: type = struct { inner: Vec, n: u32 }",
		use:   block("pub run: (): u32", "b: Box", "b.n = 2", "len(b.inner.pad) + b.n"),
	},
	{
		kind: "type", position: "type argument, of an array",
		decl: vec, other: otherVec,
		use: block("pub run: (): u32", "a: [2]Vec", "len(a[0].pad) + len(a)"),
	},
	{
		kind: "type", position: "value, a record literal",
		decl: pt, other: otherPt,
		use: block("pub run: (): u32", "p := Pt { x: 40, y: 2 }", "p.x + p.y"),
	},
	{
		kind: "type", position: "type argument, of a layout query", compiledOnly: true,
		decl: vec, other: otherVec,
		use: "pub run: (): u32 = size_of[Vec]() - u32(2)",
	},
	{
		kind: "type", position: "type argument, in a static assertion", compiledOnly: true,
		decl: vec, other: otherVec,
		extra: "static_assert(size_of[Vec]() == u32(44))",
		use:   "pub run: (): u32 = 42",
	},
	{
		kind: "sum type", position: "type, of a local",
		decl: fig, other: otherFig,
		use: block("pub run: (): u32", "f: Fig = .Circle(42)", "f ? .Circle(r) => r | .Tri(t) => t"),
	},
	{
		kind: "sum type", position: "value, a variant qualified by its type",
		decl: fig, other: otherFig,
		use: block("pub run: (): u32", "f := Fig.Circle(42)", "f ? .Circle(r) => r | .Tri(t) => t"),
	},
	{
		kind: "sum type", position: "pattern, a variant qualified by its type",
		decl: fig, other: otherFig,
		extra: "size[T]: (f: T): u32 = f ? Fig.Circle(r) => r | Fig.Tri(t) => t",
		use:   block("pub run: (): u32", "f: Fig = .Circle(42)", "size(f)"),
	},
	{
		kind: "variant", position: "value, by its label alone",
		decl: fig, other: shapeSum,
		use: block("pub run: (): u32", "f := .Circle(42)", "f ? .Circle(r) => r | .Tri(t) => t"),
	},
	{
		kind: "record shape", position: "constraint",
		decl: xy, other: otherXY,
		extra: "P: type = struct { x: u32, y: u32 }\nsum2[T: XY]: (v: T): u32 = v.x + v.y",
		use:   block("pub run: (): u32", "p: P = P { x: 40, y: 2 }", "sum2(p)"),
	},
	{
		kind: "interface", position: "constraint",
		decl: reader, other: otherRead,
		extra: "Uart: type = | Port: u32 | Closed\nfn (u: Uart) read() -> i32 { 0 }\nkeep[T: Reader]: (v: T, k: u32): u32 = k + u32(2)",
		use:   block("pub run: (): u32", "port: Uart = Uart.Closed", "keep(port, u32(40))"),
	},
	{
		kind: "tag schema", position: "a field's tag",
		decl: jsonTag, other: otherTag,
		extra: `Header: type = struct { id(json: "header_id"): u32 }`,
		use:   block("pub run: (): u32", "h := Header { id: 42 }", "h.id"),
	},
	{
		kind: "theorem", position: "callee",
		decl: three, other: otherThree,
		use: "pub run: (): u32 = three() ? 42 | 1",
	},
	{
		kind: "foreign function", position: "callee", compiledOnly: true,
		decl: cAbs, other: otherCAbs,
		use: "pub run: (): u32 = u32_bits_i32(i32(c_abs(c.Int(-42))))",
	},
}

// block writes a declaration with a braced body, one statement to a line.
func block(header string, statements ...string) string {
	return header + " {\n  " + strings.Join(statements, "\n  ") + "\n}"
}

// lines joins the declarations that are not empty, a blank line between.
func lines(parts ...string) string {
	var kept []string
	for _, part := range parts {
		if part != "" {
			kept = append(kept, part)
		}
	}
	return strings.Join(kept, "\n\n")
}

const (
	importGeo = `import("` + Module + `/geo")`
	// The root's entry, and a theorem that says what the package gives,
	// for the provers.
	mainOfRun = "answer: theorem () { geo.run() == u32(42) }\n\nmain: (): i32 = i32_bits_u32(geo.run())"
)

// rootFile is the root package's one file.
func rootFile(imports string, declarations ...string) string {
	return lines(append([]string{"package main", imports}, declarations...)...) + "\n"
}

// packageFile is the one file of a package.
func packageFile(name string, declarations ...string) string {
	return lines(append([]string{"package " + name}, declarations...)...) + "\n"
}

// nestedFile is the root's file with the package as a nested module of it.
func nestedFile(module []string, declarations ...string) string {
	body := "  " + strings.ReplaceAll(lines(module...), "\n", "\n  ")
	// A blank line holds no indentation.
	body = strings.ReplaceAll(body, "\n  \n", "\n\n")
	parts := append([]string{"package main", "module geo {\n" + body + "\n}"}, declarations...)
	return lines(parts...) + "\n"
}

func module(files map[string]string) map[string]string {
	files["oak.mod"] = Manifest
	return files
}

// programs builds the three programs of a shape.
func (s shape) programs(nested bool) []Program {
	layout := func(root, geo []string) map[string]string {
		if nested {
			return module(map[string]string{"main.oak": nestedFile(geo, append(root, mainOfRun)...)})
		}
		return module(map[string]string{
			"main.oak":    rootFile(importGeo, append(root, mainOfRun)...),
			"geo/geo.oak": packageFile("geo", geo...),
		})
	}
	return []Program{
		{Role: "reach", Files: layout([]string{s.decl}, []string{s.extra, s.use}), Left: s.left, CompiledOnly: s.compiledOnly},
		{Role: "own", Files: layout([]string{s.other}, []string{s.decl, s.extra, s.use}), Builds: true, Value: 42, CompiledOnly: s.compiledOnly},
		{Role: "absent", Files: layout(nil, []string{s.extra, s.use}), CompiledOnly: s.compiledOnly},
	}
}

// Cells lists every cell: the table's shapes, each of them again as a
// nested module where the shape says so, and the cells written out.
func Cells() []Cell {
	var cells []Cell
	for _, s := range shapes {
		cells = append(cells, Cell{Kind: s.kind, Position: s.position, Programs: s.programs(false)})
	}
	for _, s := range shapes {
		if s.nested {
			cells = append(cells, Cell{Kind: s.kind, Position: s.position + ", from a nested module of the root", Programs: s.programs(true)})
		}
	}
	cells = append(cells, written()...)
	return append(cells, spliced()...)
}
