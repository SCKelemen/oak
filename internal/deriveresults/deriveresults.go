// Package deriveresults generates modules in which a derive's request
// names the type of its result, in each place that type can be declared.
//
// Three derives take a type from the result of their request
// (docs/spec/83-modules.md section 6.6): `derive.compare` writes its
// `Ordering` into the function it generates, `derive.test_decode` its
// `Option`, and `derive.format` returns the strings library's `TextError`.
// Each read the name by its text, and none in the scope of the request:
//
//   - the `Ordering` was, of every package's type of the name, the one
//     whose internal name sorts first, and a request whose result is
//     another one, its own package's or the library's, was refused
//     (OAK-M0202): what a package's text was told depended on what
//     another package declares, and on how the two packages' paths sort;
//   - the `Option` was the name `Option` as the root spells it, so a
//     package's own was none, and the request the root is given was
//     refused in a package;
//   - the `TextError` was any declaration under the name, the program's
//     own included, and the function the derive wrote for it was refused
//     in the text the compiler generated.
//
// (Library request D87.)
//
// A module has a root and up to three packages, `a`, `m` and `z`. Each of
// them is of a kind: what it declares under the name, and which
// declaration its request's result names. Every row stands with its
// packages as directories and as modules nested in the root's file, and
// under two module paths: one whose packages' internal names sort after a
// name of the root or of the library, and one whose names sort before it
// (a path may begin with a digit). Where every request is accepted, main
// gives 42.
package deriveresults

import (
	"strconv"
	"strings"
)

// The kinds of a package, and of the root, for an Ordering and an Option.
const (
	// Own declares the type and has a request whose result is it.
	Own = "own"
	// Library imports the library and has a request whose result is the
	// library's type.
	Library = "library"
	// Declares declares the type, exported, and a function over it, and
	// has no request. Its variants stand in another order than the
	// library's.
	Declares = "declares"
	// Plain declares nothing of the kind.
	Plain = "plain"
	// Alias has a request whose result is the type of package `a`,
	// written through the alias.
	Alias = "alias"
	// ByName has a request whose result is the type of package `a`,
	// imported by its name.
	ByName = "by-name"
	// Opened has a request whose result is the type of package `a`,
	// which the package opens.
	Opened = "opened"
	// Both declares the type and has two requests over one type: one
	// whose result is its own, and one whose result is the type of
	// package `a`.
	Both = "both"
	// Nested declares the type, a record and a record that holds the
	// first, and has a request over the first whose result is its own
	// Ordering and requests over the second under its own and under the
	// Ordering of package `a`: each function of the second calls one of
	// the first under its own Ordering.
	Nested = "nested"
)

// The kinds of a package for a TextError.
const (
	// OwnText declares a TextError beside its import of the strings
	// package, and its request's result is its own: the derive cannot
	// serve it, and refuses the request.
	OwnText = "own"
	// Prelude imports the library unqualified, and its request's result
	// is the library's TextError.
	Prelude = "prelude"
	// Package imports the strings package, and its request's result is
	// the package's TextError, written through the alias.
	Package = "package"
	// PackageByName imports the TextError of the strings package by its
	// name.
	PackageByName = "package-by-name"
)

// The placements of a row's packages, and of the one package of a
// TextError's row.
const (
	// OneFile is a row that has no package but the root.
	OneFile = "one-file"
	// Packages has each package in a directory.
	Packages = "packages"
	// NestedModules has each package as a module nested in the root's
	// file.
	NestedModules = "nested-modules"
	// Root, NestedModule and Directory are where the one package of a
	// TextError's row stands: it is the root, a module nested in the
	// root's file, or a directory.
	Root         = "root"
	NestedModule = "nested-module"
	Directory    = "package"
)

// Module is one row in one placement under one module path.
type Module struct {
	// Name is the thing, the row, the placement and how the packages'
	// names sort.
	Name, Thing, Row, Placement, Sorts string
	// Root, A, M and Z are the kinds of the root and of the packages; a
	// package that the row does not have is empty.
	Root, A, M, Z string
	// Files are the files of the module, by their paths under its root.
	Files map[string]string
	// Requests is how many requests for the thing the module holds, and
	// Refused how many of them name a declaration the derive cannot
	// serve: each is refused where it is written (OAK-M0202).
	Requests, Refused int
	// Value is what main gives where no request is refused.
	Value int
}

type row struct{ name, root, a, m, z string }

// rows are the rows of an Ordering and of an Option.
var rows = []row{
	{"m-own-alone", Plain, "", Own, ""},
	{"m-own-beside-the-roots", Declares, "", Own, ""},
	{"m-own-beside-a-package-before", Plain, Declares, Own, ""},
	{"m-own-beside-a-package-after", Plain, "", Own, Declares},
	{"m-own-beside-the-library-in-the-root", Library, "", Own, ""},
	{"m-library-alone", Plain, "", Library, ""},
	{"m-library-beside-a-packages", Plain, Declares, Library, ""},
	{"root-own-beside-a-packages", Own, "", Declares, ""},
	{"root-library-beside-a-packages", Library, "", Declares, ""},
	{"two-packages-each-own", Plain, Own, Own, ""},
	{"root-own-and-m-own", Own, "", Own, ""},
	{"root-library-and-m-own-and-a-own", Library, Own, Own, ""},
	{"m-through-the-alias", Plain, Declares, Alias, ""},
	{"m-by-name", Plain, Declares, ByName, ""},
	{"m-opened", Plain, Declares, Opened, ""},
	{"m-both-of-one-type", Plain, Declares, Both, ""},
	{"m-nested-under-both", Plain, Declares, Nested, ""},
	{"root-own-alone", Own, "", "", ""},
	{"root-library-alone", Library, "", "", ""},
}

// paths are the two module paths: the internal names of the first one's
// packages sort after a flat name, and those of the second before it.
var paths = []struct{ sorts, path string }{
	{"after", "example.com/d87"},
	{"before", "9d87.example/app"},
}

// requests is how many requests a package of a kind holds.
func requests(kind string) int {
	switch kind {
	case Own, Library, Alias, ByName, Opened:
		return 1
	case Both:
		return 2
	case Nested:
		return 3
	}
	return 0
}

// thing is one of the two types a row's request can name, with the text
// of a package of each kind.
type thing struct {
	name string
	// kinds says whether the thing has a row of the kind.
	kinds func(kind string) bool
	// text is the imports and the declarations of a package of a kind:
	// suffix tells the types of two packages apart, export is `pub ` for
	// a package, and a is the import path of package `a`.
	text func(kind, suffix, export, a string) (imports, declarations []string)
}

// runs is the name of the function main calls of the root, `run`, and of
// a package, `run_a`: a package that opens another binds every member the
// other exports, and may declare none under the same name.
func runs(suffix string) string {
	if suffix == "" {
		return "run"
	}
	return "run_" + strings.ToLower(suffix)
}

// theirs is how a package of a kind reaches the type of package `a` and
// spells it: the import and the name.
func theirs(kind, name, a string) (imported, spelled string) {
	switch kind {
	case ByName:
		return "{ " + name + ` } := import("` + a + `")`, name
	case Opened:
		return `open import("` + a + `")`, name
	}
	return `import("` + a + `")`, "a." + name
}

var ordering = thing{
	name:  "ordering",
	kinds: func(string) bool { return true },
	text: func(kind, suffix, export, a string) (imports, declarations []string) {
		point := "Point" + suffix
		own := "Ordering: type = Less | Equal | Greater"
		record := point + ": type = struct { x: i32, y: i32 }"
		request := func(function, result string) string {
			return function + ": (left: " + point + ", right: " + point + "): " + result + " = derive.compare"
		}
		// compared is the two records a run compares: the first is the
		// smaller.
		compared := point + " { x: 1, y: 2 }, " + point + " { x: 1, y: 3 }"
		one := func(result string) []string {
			return []string{record, request("point_cmp", result),
				export + runs(suffix) + ": (): i32 {",
				"  r: " + result + " = point_cmp(" + compared + ")",
				"  r ? | .Less => 42 | .Equal => 1 | .Greater => 2",
				"}"}
		}
		switch kind {
		case Own:
			return nil, append([]string{own}, one("Ordering")...)
		case Library:
			return []string{"import(std)"}, one("Ordering")
		case Declares:
			return nil, []string{export + "Ordering: type = Greater | Equal | Less",
				export + runs(suffix) + ": (): i32 {",
				"  r: Ordering = .Less",
				"  r ? | .Less => 42 | .Equal => 1 | .Greater => 2",
				"}"}
		case Alias, ByName, Opened:
			imported, spelled := theirs(kind, "Ordering", a)
			return []string{imported}, one(spelled)
		case Both:
			return []string{`import("` + a + `")`}, []string{own, record,
				request("point_cmp", "Ordering"), request("point_cmp_theirs", "a.Ordering"),
				export + runs(suffix) + ": (): i32 {",
				"  mine: Ordering = point_cmp(" + compared + ")",
				"  theirs: a.Ordering = point_cmp_theirs(" + point + " { x: 5, y: 2 }, " + point + " { x: 1, y: 3 })",
				"  first: i32 = mine ? | .Less => 40 | .Equal => 1 | .Greater => 3",
				"  second: i32 = theirs ? | .Less => 5 | .Equal => 4 | .Greater => 2",
				"  first + second",
				"}"}
		case Nested:
			inner, outer := "Inner"+suffix, "Outer"+suffix
			over := func(function, typ, result string) string {
				return function + ": (left: " + typ + ", right: " + typ + "): " + result + " = derive.compare"
			}
			larger := outer + " { inner: " + inner + " { k: 3 }, y: 1 }, " + outer + " { inner: " + inner + " { k: 2 }, y: 9 }"
			same := outer + " { inner: " + inner + " { k: 2 }, y: 9 }, " + outer + " { inner: " + inner + " { k: 2 }, y: 9 }"
			return []string{`import("` + a + `")`}, []string{own,
				inner + ": type = struct { k: i32 }",
				outer + ": type = struct { inner: " + inner + ", y: i32 }",
				over("inner_cmp", inner, "Ordering"),
				over("outer_cmp_theirs", outer, "a.Ordering"),
				over("outer_cmp", outer, "Ordering"),
				export + runs(suffix) + ": (): i32 {",
				"  mine: Ordering = inner_cmp(" + inner + " { k: 1 }, " + inner + " { k: 2 })",
				"  theirs: a.Ordering = outer_cmp_theirs(" + larger + ")",
				"  again: Ordering = outer_cmp(" + same + ")",
				"  first: i32 = mine ? | .Less => 30 | .Equal => 1 | .Greater => 3",
				"  second: i32 = theirs ? | .Less => 5 | .Equal => 4 | .Greater => 2",
				"  third: i32 = again ? | .Less => 5 | .Equal => 10 | .Greater => 6",
				"  first + second + third",
				"}"}
		}
		return nil, []string{export + runs(suffix) + ": (): i32 = 42"}
	},
}

var option = thing{
	name: "option",
	// The decoder of a type calls no decoder of another.
	kinds: func(kind string) bool { return kind != Nested },
	text: func(kind, suffix, export, a string) (imports, declarations []string) {
		step := "Step" + suffix
		own := "Option[T]: type = | None | Some: T"
		commands := []string{step + ": type = | Push: u8 | Pop",
			"step_encode: (v: " + step + "): TestCommand = derive.test_encode",
			"step_value: (s: " + step + "): i32 = s ? | .Push(k) => i32(k) | .Pop => 1"}
		request := func(function, result string) string {
			return function + ": (command: TestCommand): " + result + "[" + step + "] = derive.test_decode"
		}
		decoded := func(function, pushed string) string {
			return function + "(step_encode(.Push(" + pushed + "))) ? | .Some(s) => step_value(s) | .None => 7"
		}
		one := func(result string) []string {
			return append(append([]string{}, commands...), request("step_decode", result),
				export+runs(suffix)+": (): i32 = "+decoded("step_decode", "42"))
		}
		switch kind {
		case Own:
			return []string{"import(testing)"}, append([]string{own}, one("Option")...)
		case Library:
			return []string{"import(testing)", "import(std)"}, one("Option")
		case Declares:
			return nil, []string{export + "Option[T]: type = | Some: T | None",
				export + runs(suffix) + ": (): i32 {",
				"  r: Option[i32] = .Some(42)",
				"  r ? | .Some(k) => k | .None => 7",
				"}"}
		case Alias, ByName, Opened:
			imported, spelled := theirs(kind, "Option", a)
			return []string{"import(testing)", imported}, one(spelled)
		case Both:
			return []string{"import(testing)", `import("` + a + `")`}, append(append([]string{own}, commands...),
				request("step_decode", "Option"), request("step_decode_theirs", "a.Option"),
				export+runs(suffix)+": (): i32 {",
				"  first: i32 = "+decoded("step_decode", "40"),
				"  second: i32 = "+decoded("step_decode_theirs", "2"),
				"  first + second",
				"}")
		}
		return nil, []string{export + runs(suffix) + ": (): i32 = 42"}
	},
}

// textError is the imports and the declarations of the one package of a
// TextError's row: a record, the request, and a run that formats a value
// of the record, `Point { x: -3, y: 42 }`, which is 22 bytes.
func textError(kind, suffix, export string) (imports, declarations []string) {
	result := "Result[u32, TextError]"
	var own []string
	switch kind {
	case OwnText:
		imports, own = []string{`import("strings")`}, []string{"TextError: type = Bad | Worse", "builder: (): strings.TextBuilder = strings.text_builder()"}
	case Prelude:
		imports = []string{"import(std)"}
	case Package:
		imports, result = []string{`import("strings")`}, "Result[u32, strings.TextError]"
	case PackageByName:
		imports = []string{`{ TextError } := import("strings")`}
	}
	return imports, append(own,
		"Point: type = struct { x: i32, y: u8 }",
		"point_format: (v: Point, dst: [*]u8): "+result+" = derive.format",
		export+runs(suffix)+": (): i32 {",
		"  out: [64]u8",
		"  written: "+result+" = point_format(Point { x: -3, y: 42 }, span(&out))",
		"  written ? | .Ok(n) => i32(u8_trunc_u32(n)) + 20 | .Err(e) => 7",
		"}")
}

func indented(lines []string) []string {
	out := make([]string, len(lines))
	for i, line := range lines {
		out[i] = "  " + line
	}
	return out
}

func joined(lines []string) string { return strings.Join(lines, "\n") + "\n" }

// placed is a module: the root's imports and declarations, and each
// package's, as directories or as modules nested in the root's file.
type placed struct {
	nested bool
	path   string
	files  map[string]string
	// imports, blocks and calls are the root's imports, the nested
	// modules, and what main adds up.
	imports, blocks, calls []string
}

func place(path string, nested bool) *placed {
	return &placed{nested: nested, path: path, files: map[string]string{"oak.mod": "module " + path + "\noak 0.1.0\n"}}
}

// add stands a package of the module, with its imports and its
// declarations, where the placement has it.
func (p *placed) add(name string, imports, declarations []string) {
	p.calls = append(p.calls, name+"."+runs(name)+"()")
	if p.nested {
		p.blocks = append(p.blocks, "module "+name+" {")
		p.blocks = append(p.blocks, indented(append(append([]string{}, imports...), declarations...))...)
		p.blocks = append(p.blocks, "}")
		return
	}
	p.imports = append(p.imports, `import("`+p.path+"/"+name+`")`)
	p.files[name+"/"+name+".oak"] = joined(append(append([]string{"package " + name, ""}, imports...), declarations...))
}

// root writes the root's file: its own imports and declarations, when it
// has any, and a main that is the mean of what every run gives, 42 where
// each gives 42.
func (p *placed) root(imports, declarations []string) map[string]string {
	lines := append([]string{"package main", ""}, imports...)
	lines = append(lines, p.imports...)
	lines = append(lines, p.blocks...)
	calls := p.calls
	if declarations != nil {
		lines = append(lines, declarations...)
		calls = append([]string{"run()"}, calls...)
	}
	lines = append(lines, "main: (): i32 = ("+strings.Join(calls, " + ")+") / "+strconv.Itoa(len(calls)))
	p.files["main.oak"] = joined(lines)
	return p.files
}

// Modules are the rows of an Ordering and of an Option, each with its
// packages as directories and as nested modules, and the rows of a
// TextError in its three placements, all under the two module paths.
func Modules() []Module {
	var out []Module
	for _, t := range []thing{ordering, option} {
		for _, p := range paths {
			for _, r := range rows {
				if !t.kinds(r.m) {
					continue
				}
				placements := []string{Packages, NestedModules}
				if r.a == "" && r.m == "" && r.z == "" {
					placements = []string{OneFile}
				}
				for _, placement := range placements {
					module := place(p.path, placement == NestedModules)
					m := Module{Name: strings.Join([]string{t.name, r.name, placement, p.sorts}, "."), Thing: t.name, Row: r.name, Placement: placement, Sorts: p.sorts,
						Root: r.root, A: r.a, M: r.m, Z: r.z, Value: 42}
					for _, pkg := range []struct{ name, kind string }{{"a", r.a}, {"m", r.m}, {"z", r.z}} {
						if pkg.kind == "" {
							continue
						}
						imports, declarations := t.text(pkg.kind, strings.ToUpper(pkg.name), "pub ", p.path+"/a")
						module.add(pkg.name, imports, declarations)
						m.Requests += requests(pkg.kind)
					}
					imports, declarations := t.text(r.root, "", "", p.path+"/a")
					m.Requests += requests(r.root)
					m.Files = module.root(imports, declarations)
					out = append(out, m)
				}
			}
		}
	}
	for _, p := range paths {
		for _, kind := range []string{OwnText, Prelude, Package, PackageByName} {
			for _, placement := range []string{Root, NestedModule, Directory} {
				module := place(p.path, placement == NestedModule)
				m := Module{Name: strings.Join([]string{"texterror", kind, placement, p.sorts}, "."), Thing: "texterror", Row: kind, Placement: placement, Sorts: p.sorts,
					Requests: 1, Value: 42}
				if kind == OwnText {
					m.Refused = 1
				}
				if placement == Root {
					m.Root = kind
					imports, declarations := textError(kind, "", "")
					m.Files = module.root(imports, declarations)
				} else {
					m.M = kind
					imports, declarations := textError(kind, "M", "pub ")
					module.add("m", imports, declarations)
					m.Files = module.root(nil, nil)
				}
				out = append(out, m)
			}
		}
	}
	return out
}
