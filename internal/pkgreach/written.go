package pkgreach

// The cells that stand outside the table's shape, and the controls.

const (
	importOther = `import("` + Module + `/other")`
	// What the package `other` exports in the cells about a package that
	// another one does not import.
	shown = "pub shown: (x: u32): u32 = x + u32(40)"
	// The root's entry where it uses both packages.
	mainOfBoth = "main: (): i32 = i32_bits_u32(geo.run() + other.shown(u32(0)) - u32(40))"
	// The root's own record and the operator it declares for it.
	point    = "P: type = struct { x: u32 }"
	plus     = "operator(+) plus: (a: P, b: P): P = P { x: a.x + b.x }"
	mainOfP  = "main: (): i32 {\n  p := geo.twice(P { x: 21 })\n  i32_bits_u32(p.x)\n}"
	inferFig = "f := .Circle(42)"
	matchFig = "f ? .Circle(r) => r | .Tri(t) => t"
	// A test of the root, which its test build runs.
	testOfRun = "TestRun: (): () {\n  test_check(geo.run() == u32(42), u32(1001))\n}"
)

// two is a program of the root and the package geo.
func two(root, geo string) map[string]string {
	return module(map[string]string{"main.oak": root, "geo/geo.oak": geo})
}

// threePackages is a program of the root and the packages geo and other.
func threePackages(root, geo, other string) map[string]string {
	return module(map[string]string{"main.oak": root, "geo/geo.oak": geo, "other/other.oak": other})
}

func written() []Cell {
	run := "pub run: (): u32 = "
	runOf := func(statements ...string) string { return block("pub run: (): u32", statements...) }
	plain := rootFile(importGeo, mainOfRun)
	both := func(declarations ...string) string {
		return rootFile(importGeo+"\n"+importOther, append(declarations, mainOfBoth)...)
	}
	private := packageFile("geo", "hidden: (): u32 = 42", "pub zero: (): u32 = 0")
	zero := "pub zero: (): u32 = 0"

	// The programs the finding was first shown with. A package holds a
	// record and adds its fields, through a function it calls by its name
	// and by uniform call syntax (docs/spec/10-syntax.md section 13), and
	// the root declares a function of that name that gives 50.
	vecs := []string{"pub Vec: type = struct { x: u32, y: u32 }", "pub make: (x: u32, y: u32): Vec = Vec { x: x, y: y }"}
	sum := "norm1: (v: Vec): u32 = v.x + v.y"
	fifty := "norm1: (v: geo.Vec): u32 = u32(50)"
	threeOf := "answer: theorem () { geo.total(geo.make(u32(1), u32(2))) == u32(3) }"
	mainOfTotal := block("main: (): i32", "v := geo.make(u32(1), u32(2))", "i32_bits_u32(geo.total(v))")
	adds := func(root []string, geo ...string) map[string]string {
		return two(rootFile(importGeo, append(root, threeOf, mainOfTotal)...), packageFile("geo", append(append([]string{}, vecs...), geo...)...))
	}

	cells := []Cell{
		{Kind: "function", Position: "callee, in the programs the finding was shown with", Programs: []Program{
			{Role: "reach", Code: "OAK-T1001", Files: adds([]string{fifty}, "pub total: (v: Vec): u32 = norm1(v)")},
			{Role: "own", Builds: true, Value: 3, Files: adds([]string{fifty}, sum, "pub total: (v: Vec): u32 = norm1(v)")},
			{Role: "absent", Files: adds(nil, "pub total: (v: Vec): u32 = norm1(v)")},
		}},
		// The label of a uniform call names what an identifier of its
		// spelling names in the package of the call: the package's own
		// function, private or not, and never the root's. A label that
		// names no function is refused as the plain call it stands for is,
		// with the code of a name nothing binds (docs/spec/10-syntax.md
		// section 13).
		{Kind: "function", Position: "callee of a uniform call, in the programs the finding was shown with", Programs: []Program{
			{Role: "reach", Code: "OAK-T1001", Files: adds([]string{fifty}, "pub total: (v: Vec): u32 = v.norm1()")},
			{Role: "own", Builds: true, Value: 3, Files: adds([]string{fifty}, sum, "pub total: (v: Vec): u32 = v.norm1()")},
			{Role: "absent", Files: adds(nil, "pub total: (v: Vec): u32 = v.norm1()")},
		}},

		// The function an operator is bound to is a function of its package
		// like any other; the operator itself is found through the type of
		// its operands, and goes with the type wherever a value of it goes
		// (docs/spec/83-modules.md section 6.5).
		{Kind: "operator's function", Position: "callee, in a generic function the root instantiates", Programs: []Program{
			{Role: "reach", Files: two(rootFile(importGeo, point, plus, mainOfP), packageFile("geo", "pub twice[T]: (a: T): T = plus(a, a)"))},
			{Role: "absent", Files: two(rootFile(importGeo, point, mainOfP), packageFile("geo", "pub twice[T]: (a: T): T = plus(a, a)"))},
		}},
		{Kind: "operator's function", Position: "by its symbol, on a value of the root's type", Programs: []Program{
			{Role: "control", Builds: true, Value: 42, Files: two(rootFile(importGeo, point, plus, mainOfP), packageFile("geo", "pub twice[T]: (a: T): T = a + a"))},
		}},

		// A function declared in a body is in scope in its block.
		{Kind: "function declared in a body of the root", Position: "callee", Programs: []Program{
			{Role: "reach", Code: "OAK-T1001", Files: two(
				rootFile(importGeo, block("main: (): i32", "inner: (x: u32): u32 = x + u32(40)", "i32_bits_u32(geo.run() + inner(u32(0)) - u32(40))")),
				packageFile("geo", run+"inner(u32(2))"))},
		}},

		// The declarations of a test file join the root in its test build.
		{Kind: "declaration of a test file of the root", Position: "callee", Programs: []Program{
			{Role: "reach", Tests: true, Files: module(map[string]string{
				"main.oak":        plain,
				"helper_test.oak": rootFile("import(testing)", helper, testOfRun),
				"geo/geo.oak":     packageFile("geo", run+"helper(u32(2))"),
			})},
			{Role: "own", Tests: true, Builds: true, Value: 42, Files: module(map[string]string{
				"main.oak":        plain,
				"helper_test.oak": rootFile("import(testing)", otherHelper, testOfRun),
				"geo/geo.oak":     packageFile("geo", helper, run+"helper(u32(2))"),
			})},
			{Role: "absent", Tests: true, Files: module(map[string]string{
				"main.oak":        plain,
				"helper_test.oak": rootFile("import(testing)", testOfRun),
				"geo/geo.oak":     packageFile("geo", run+"helper(u32(2))"),
			})},
		}},

		// A member of a package that this one does not import.
		{Kind: "member of a package that is not imported", Position: "callee, by its name", Programs: []Program{
			{Role: "reach", Code: "OAK-T1001", Files: threePackages(both(), packageFile("geo", run+"shown(u32(2))"), packageFile("other", shown))},
		}},
		{Kind: "member of a package that is not imported", Position: "callee, by its internal name", Programs: []Program{
			{Role: "reach", Code: "OAK-M0108", Files: threePackages(both(), packageFile("geo", run+"example_dcom_sreach_sother__shown(u32(2))"), packageFile("other", shown))},
		}},
		{Kind: "member of a package that is not imported", Position: "callee, through the root's alias", Programs: []Program{
			{Role: "reach", Code: "OAK-T1001", Files: threePackages(both(), packageFile("geo", run+"other.shown(u32(2))"), packageFile("other", shown))},
		}},
		{Kind: "member of a package that is not imported", Position: "callee, by a name the root imports", Programs: []Program{
			{Role: "reach", Code: "OAK-T1001", Files: threePackages(
				rootFile(importGeo+"\n{ shown } := import(\""+Module+"/other\")", "main: (): i32 = i32_bits_u32(geo.run() + shown(u32(0)) - u32(40))"),
				packageFile("geo", run+"shown(u32(2))"), packageFile("other", shown))},
		}},
		{Kind: "member of a package that is not imported", Position: "a variant of its private sum type, by its label alone", Programs: []Program{
			{Role: "reach", Files: threePackages(both(), packageFile("geo", runOf(inferFig, matchFig)), packageFile("other", fig, shown))},
			{Role: "absent", Files: threePackages(both(), packageFile("geo", runOf(inferFig, matchFig)), packageFile("other", shown))},
		}},
		{Kind: "member of a package that is not imported", Position: "a variant of its exported sum type, by its label alone", Programs: []Program{
			{Role: "reach", Files: threePackages(both(), packageFile("geo", runOf(inferFig, matchFig)), packageFile("other", "pub "+fig, shown))},
			{Role: "absent", Files: threePackages(both(), packageFile("geo", runOf(inferFig, matchFig)), packageFile("other", shown))},
		}},

		// A member of a package this one does import, written without its
		// alias: the advice names the import (OAK-M0117), whether or not
		// the root declares the name too.
		{Kind: "member of a package that is imported", Position: "callee, without the alias", Programs: []Program{
			{Role: "reach", Code: "OAK-M0117", Files: threePackages(
				rootFile(importGeo, otherHelper, mainOfRun),
				packageFile("geo", importOther, "pub base: (): u32 = other.helper(u32(0))", run+"helper(u32(2))"), packageFile("other", "pub "+helper))},
			{Role: "absent", Files: threePackages(
				rootFile(importGeo, mainOfRun),
				packageFile("geo", importOther, "pub base: (): u32 = other.helper(u32(0))", run+"helper(u32(2))"), packageFile("other", "pub "+helper))},
		}},
		{Kind: "member of a package that is imported", Position: "type, without the alias", Programs: []Program{
			{Role: "reach", Code: "OAK-M0117", Files: threePackages(
				rootFile(importGeo, otherPt, mainOfRun),
				packageFile("geo", importOther, runOf("p: Pt", "p.x = 42", "p.x + other.zero()")), packageFile("other", "pub "+pt, "pub zero: (): u32 = 0"))},
			{Role: "absent", Files: threePackages(
				rootFile(importGeo, mainOfRun),
				packageFile("geo", importOther, runOf("p: Pt", "p.x = 42", "p.x + other.zero()")), packageFile("other", "pub "+pt, "pub zero: (): u32 = 0"))},
		}},

		// The other direction: the root names what a package keeps private.
		{Kind: "private member of an imported package, from the root", Position: "callee, by its name", Programs: []Program{
			{Role: "reach", Code: "OAK-T1001", Files: two(rootFile(importGeo, "main: (): i32 = i32_bits_u32(hidden() + geo.zero())"), private)},
		}},
		{Kind: "private member of an imported package, from the root", Position: "callee, by its internal name", Programs: []Program{
			{Role: "reach", Code: "OAK-M0108", Files: two(rootFile(importGeo, "main: (): i32 = i32_bits_u32(example_dcom_sreach_sgeo__hidden() + geo.zero())"), private)},
		}},
		{Kind: "private member of an imported package, from the root", Position: "callee, through the alias", Programs: []Program{
			{Role: "reach", Code: "OAK-M0106", Files: two(rootFile(importGeo, "main: (): i32 = i32_bits_u32(geo.hidden() + geo.zero())"), private)},
		}},
		{Kind: "private member of an imported package, from the root", Position: "a variant of its private sum type, by its label alone", Programs: []Program{
			{Role: "reach", Files: two(
				rootFile(importGeo, block("main: (): i32", inferFig, "i32_bits_u32(("+matchFig+") + geo.zero())")),
				packageFile("geo", fig, zero))},
			{Role: "absent", Files: two(
				rootFile(importGeo, block("main: (): i32", inferFig, "i32_bits_u32(("+matchFig+") + geo.zero())")),
				packageFile("geo", zero))},
		}},
		{Kind: "exported member of an imported package, from the root", Position: "a variant of its exported sum type, by its label alone", Programs: []Program{
			{Role: "reach", Files: two(
				rootFile(importGeo, block("main: (): i32", inferFig, "i32_bits_u32(("+matchFig+") + geo.zero())")),
				packageFile("geo", "pub "+fig, zero))},
			{Role: "absent", Files: two(
				rootFile(importGeo, block("main: (): i32", inferFig, "i32_bits_u32(("+matchFig+") + geo.zero())")),
				packageFile("geo", zero))},
		}},

		// A binding of the root that holds no function keeps a builtin's
		// name (section 3.4): read as a value it is the root's, and no
		// other package's.
		{Kind: "binding spelled like a builtin", Position: "value", Programs: []Program{
			{Role: "reach", Files: two(rootFile(importGeo, "len: u32 = 39", mainOfRun), packageFile("geo", runOf("a: [3]u8", "len(a) + len")))},
			{Role: "own", Builds: true, Value: 42, Files: two(rootFile(importGeo, "len: u32 = 49", mainOfRun), packageFile("geo", runOf("a: [3]u8", "len: u32 = 39", "len(a) + len")))},
			{Role: "absent", Files: two(plain, packageFile("geo", runOf("a: [3]u8", "len(a) + len")))},
		}},
		{Kind: "binding spelled like a builtin", Position: "the builtin's call in another package", Programs: []Program{
			{Role: "control", Builds: true, Value: 42, Files: two(rootFile(importGeo, "len: u32 = 7", mainOfRun), packageFile("geo", runOf("a: [42]u8", "len(a)")))},
		}},
		// A float intrinsic steps aside for a binding of its name
		// (docs/spec/20-types.md section 11.3.5): for one of the package
		// that calls it, and never for the root's. The root's own call is
		// still of the root's declaration.
		{Kind: "function spelled like a float intrinsic", Position: "the intrinsic's call in another package", Programs: []Program{
			{Role: "control", Builds: true, Value: 42, Files: two(
				rootFile(importGeo, "abs: (x: f64): f64 = 7.0", "answer: theorem () { geo.run() == u32(42) && abs(1.0) == 7.0 }", "main: (): i32 = (abs(1.0) == 7.0) ? i32_bits_u32(geo.run()) | 1"),
				packageFile("geo", run+"(abs(-42.0) == 42.0) ? 42 | 1"))},
		}},
		// The label of a uniform call is left as it is written, and names
		// what an identifier of its spelling names at the call
		// (docs/spec/10-syntax.md section 13): the root's function, under
		// the spelling the root gave it.
		{Kind: "function spelled like a float intrinsic", Position: "the root's uniform call of it, where another package calls the intrinsic", Programs: []Program{
			{Role: "control", Builds: true, Value: 42, Files: two(
				rootFile(importGeo, "abs: (x: f64): f64 = 7.0", "through: (x: f64): f64 = x.abs()",
					"answer: theorem () { geo.run() == u32(42) && through(1.0) == 7.0 }", "main: (): i32 = (through(1.0) == 7.0) ? i32_bits_u32(geo.run()) | 1"),
				packageFile("geo", run+"(abs(-42.0) == 42.0) ? 42 | 1"))},
		}},
		{Kind: "function spelled like a float intrinsic", Position: "the intrinsic's call in a standard library package", Programs: []Program{
			{Role: "control", Builds: true, Value: 42, Files: module(map[string]string{
				"main.oak": rootFile(`import("math")`, "abs: (x: f64): f64 = 0.0",
					"answer: theorem () { math.exp(0.5) > 1.6 && math.exp(0.5) < 1.7 }",
					"main: (): i32 = (math.exp(0.5) > 1.6 && math.exp(0.5) < 1.7 && abs(1.0) == 0.0) ? 42 | 1"),
			})},
		}},
		{Kind: "function spelled like a float intrinsic", Position: "a parameter of function type in another package", Programs: []Program{
			{Role: "control", Builds: true, Value: 42, Files: two(
				rootFile(importGeo, "abs: (x: f64): f64 = 0.0", mainOfRun),
				packageFile("geo", "apply: (abs: (f64) -> f64, x: f64): f64 = abs(x)", "seven: (x: f64): f64 = 7.0", run+"(apply(seven, -42.0) == 7.0) ? 42 | 1"))},
		}},
		{Kind: "binding spelled like a float intrinsic", Position: "the intrinsic's call in another package", Programs: []Program{
			{Role: "control", Builds: true, Value: 42, Files: two(
				rootFile(importGeo, "min: f64 = 1.0", "answer: theorem () { geo.run() == u32(42) && min == 1.0 }", "main: (): i32 = (min == 1.0) ? i32_bits_u32(geo.run()) | 1"),
				packageFile("geo", run+"(min(42.0, 50.0) == 42.0) ? 42 | 1"))},
		}},
		{Kind: "binding spelled like a compiler-known library", Position: "the library's member in another package", Programs: []Program{
			{Role: "control", Builds: true, Value: 42, CompiledOnly: true, Files: two(
				rootFile(importGeo, "c: u32 = 40", "main: (): i32 = i32_bits_u32(geo.run() + c - u32(40))"),
				packageFile("geo", cAbs, run+"u32_bits_i32(i32(c_abs(c.Int(-42))))"))},
		}},

		// An instance of the root's generic function stands in the flat
		// program under a name no source can write (docs/spec/20-types.md
		// section 11.2): the spelling of its symbol names nothing.
		{Kind: "instance of a generic function of the root", Position: "callee, by its symbol", Programs: []Program{
			{Role: "reach",
				Files: two(
					rootFile(importGeo, "pick[T]: (a: T, b: u32): u32 = b + u32(40)", "first: (): u32 = pick(u32(1), u32(0))", "main: (): i32 = i32_bits_u32(geo.late(u8(1)) + first() - u32(40))"),
					packageFile("geo", "pub late[T]: (x: T): u32 = pick_u32(u32(1), u32(2))"))},
			{Role: "absent", Files: two(
				rootFile(importGeo, "main: (): i32 = i32_bits_u32(geo.late(u8(1)))"),
				packageFile("geo", "pub late[T]: (x: T): u32 = pick_u32(u32(1), u32(2))"))},
		}},

		// The bootstrap library is spliced once, for every package of the
		// program (section 9).
		{Kind: "name of the spliced standard library", Position: "where only the root imports it", Programs: []Program{
			{Role: "control", Builds: true, Value: 42, Files: two(
				rootFile("import(std)\n"+importGeo, mainOfRun),
				packageFile("geo", runOf("o: Option[u32] = .Some(42)", "o ? .Some(v) => v | .None => 0")))},
		}},
	}
	return append(cells, controls()...)
}

// controls are programs in which a package writes the spelling of a member
// of the root where it names something of the package's own, or nothing in
// scope at all. They build, and give 42.
func controls() []Cell {
	runOf := func(statements ...string) string { return block("pub run: (): u32", statements...) }
	control := func(position string, root []string, geo ...string) Cell {
		return Cell{Kind: "spelling of a root member", Position: position, Programs: []Program{
			{Role: "control", Builds: true, Value: 42, Files: two(rootFile(importGeo, append(root, mainOfRun)...), packageFile("geo", geo...))},
		}}
	}
	withHelper := []string{otherHelper}
	cells := []Cell{
		control("a parameter", withHelper, "pass: (helper: u32): u32 = helper", "pub run: (): u32 = pass(u32(42))"),
		control("a local", withHelper, runOf("helper: u32 = 42", "helper")),
		control("a local, declared after a block that has one too", withHelper,
			runOf("total: u32 = 0", "total == u32(0) ? {\n    helper: u32 = 40\n    total = helper\n  }", "helper: u32 = 2", "total + helper")),
		control("a parameter of function type", withHelper,
			"apply: (helper: (u32) -> u32, x: u32): u32 = helper(x)", "add: (x: u32): u32 = x + u32(40)", "pub run: (): u32 = apply(add, u32(2))"),
		control("a function declared in a body", withHelper, runOf("helper: (x: u32): u32 = x + u32(40)", "helper(u32(2))")),
		control("a generic function declared in a body", []string{otherPick}, runOf("pick[T]: (a: T, b: u32): u32 = b + u32(40)", "pick(u8(0), u32(2))")),
		control("a pattern's binder", withHelper, "Shape: type = Dot | Line: u32", runOf("s: Shape = .Line(42)", "s ? .Dot => 0 | .Line(helper) => helper")),
		control("a type parameter", []string{"T: type = struct { n: u32 }"}, "same[T]: (x: T): T = x", "pub run: (): u32 = same(u32(42))"),
		control("a field", []string{"x: u32 = 7"}, "Pair: type = struct { x: u32, y: u32 }", runOf("p := Pair { x: 40, y: 2 }", "p.x + p.y")),
		control("a method", []string{"read: (): u32 = 7"}, "Uart: type = | Port: u32 | Closed", "fn (u: Uart) read() -> u32 { 42 }", runOf("port: Uart = Uart.Closed", "port.read()")),
		control("a variant", []string{"Line: u32 = 7"}, "Shape: type = Dot | Line: u32", runOf("s: Shape = .Line(42)", "s ? .Dot => 0 | .Line(n) => n")),
	}
	cells = append(cells, Cell{Kind: "spelling of a root member", Position: "the field of a layout query", Programs: []Program{
		{Role: "control", Builds: true, Value: 42, CompiledOnly: true, Files: two(
			rootFile(importGeo, "tail: u32 = 7", mainOfRun),
			packageFile("geo", "Ring: type = struct { head: u32, tail: u32 }", "pub run: (): u32 = offset_of[Ring](tail) + u32(38)"))},
	}})

	// What a package is given is not what it names: a value, a function
	// and a type of the root reach a package as arguments.
	given := func(position string, files map[string]string) Cell {
		return Cell{Kind: "declaration of the root, given to a package", Position: position, Programs: []Program{
			{Role: "control", Builds: true, Value: 42, Files: files},
		}}
	}
	record := "Item: type = struct { key: u32 }"
	cells = append(cells,
		given("a function, as an argument", two(
			rootFile(importGeo, helper, "main: (): i32 = i32_bits_u32(geo.apply(helper, u32(2)))"),
			packageFile("geo", "pub apply: (f: (u32) -> u32, x: u32): u32 = f(x)"))),
		given("a type, as the argument of a generic function", two(
			rootFile(importGeo, record, block("main: (): i32", "item := geo.first(Item { key: 42 }, Item { key: 1 })", "i32_bits_u32(item.key)")),
			packageFile("geo", "pub first[T]: (a: T, b: T): T = a"))),
		given("a type, as the written argument of a generic function", two(
			rootFile(importGeo, record, block("main: (): i32", "item := geo.first[Item](Item { key: 42 }, Item { key: 1 })", "i32_bits_u32(item.key)")),
			packageFile("geo", "pub first[T]: (a: T, b: T): T = a"))),
		given("a type, as the argument of a generic package", module(map[string]string{
			"main.oak":      rootFile("items := import(\""+Module+"/pair\")[Item]", record, block("main: (): i32", "item := items.first(Item { key: 42 }, Item { key: 1 })", "i32_bits_u32(item.key)")),
			"pair/pair.oak": "package pair[T]\n\npub first: (a: T, b: T): T = a\n",
		})),
	)
	return cells
}
