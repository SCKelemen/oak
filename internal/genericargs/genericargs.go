// Package genericargs generates the modules that hold one rule of the
// module system (docs/spec/83-modules.md section 6.7): the argument of a
// generic package's import means, in the instance, what the importer's
// scope gives the name it is written with, and nothing the instance does
// with its own text reads it as another name.
//
// An instance is a copy of the generic package in which each parameter is
// replaced by its argument. The copy was made of text: the argument was
// written into the instance under the spelling the importer resolved it
// to, and every pass that read the instance afterwards read that spelling
// as if the package's source had written it. A type of a package that is
// not the root is an internal name, which the reserved-spelling check
// refused (OAK-M0108), so no generic package could be imported at a type
// of a package, nor from one. A type of the root keeps its name, and was
// read again by whatever in the instance carried the same spelling:
// another parameter of the package, a member of it, a parameter or a type
// parameter of one of its functions.
//
// A row is one module of example.com/d91 and its twin. The module imports
// a generic package at an argument; the twin is the same program with the
// generic package written out for that argument, without a parameter: the
// argument's declaration stands in a package `t` that the written-out
// package imports. Where the argument means what the importer's scope
// says, the row and its twin are told the same and give the same value.
package genericargs

import (
	"fmt"
	"sort"
	"strings"
)

// Module is the path of the module every row stands in.
const Module = "example.com/d91"

// Manifest is the oak.mod of every row.
const Manifest = "module " + Module + "\noak 0.1.0\n"

// Gives is what main returns in every row that is accepted.
const Gives = 42

// The importers of a row: the package that writes the import.
const (
	// Root is the root package.
	Root = "root"
	// Nested is a module nested in the root's file.
	Nested = "nested"
	// Package is a package of the module, which the root imports.
	Package = "package"
	// TwoAway is a package the root reaches through another package.
	TwoAway = "two-away"
	// HandsOn is a generic package that hands its own parameter on to
	// the generic package of the row; the root imports it at the row's
	// argument.
	HandsOn = "hands-on"
)

// Importers lists the importers in the order of the table.
func Importers() []string { return []string{Root, Nested, Package, TwoAway, HandsOn} }

// Row is one row of the table.
type Row struct {
	// Kind is what the argument is, Importer the package that writes the
	// import, and Use how the instance's text reads the argument.
	Kind, Importer, Use string
	// Files are the row's module, by path.
	Files map[string]string
	// Twin is the same program with the generic package written out for
	// the argument. A row that states a Code has none.
	Twin map[string]string
	// Code is the diagnostic a row is refused with where the chapter
	// names it: the row is held to the code and has no twin.
	Code string
	// Open says why a row is counted and not held: the chapter does not
	// say what the row means.
	Open string
	// AsTwin says the row is held to whatever its twin is told, a refusal
	// too: the twin is not known to be accepted.
	AsTwin bool
}

// Name is the row's name in the table.
func (r Row) Name() string { return r.Kind + "/" + r.Importer + "/" + r.Use }

// importer is the text of the package that writes the import.
type importer struct {
	// imports are its import lines, decls its declarations, and run the
	// expression of type u32 that its function run returns.
	imports, decls []string
	run            string
}

// path is the import path of a package of the module.
func path(pkg string) string { return Module + "/" + pkg }

// imp is an import statement of a package of the module.
func imp(pkg string) string { return fmt.Sprintf("import(%q)", path(pkg)) }

// indent writes every line of text two columns in.
func indent(text string) string {
	lines := strings.Split(strings.TrimRight(text, "\n"), "\n")
	for i, line := range lines {
		if line != "" {
			lines[i] = "  " + line
		}
	}
	return strings.Join(lines, "\n") + "\n"
}

// body is the importer's text as a package's file after its clause: the
// imports, the declarations, and run, exported where another package
// calls it.
func (im importer) body(exported bool) string {
	var out strings.Builder
	for _, line := range im.imports {
		out.WriteString(line + "\n")
	}
	if len(im.imports) != 0 {
		out.WriteString("\n")
	}
	for _, decl := range im.decls {
		out.WriteString(strings.TrimRight(decl, "\n") + "\n")
	}
	if exported {
		out.WriteString("pub ")
	}
	out.WriteString("run: (): u32 = " + im.run + "\n")
	return out.String()
}

// rootOf is the rest of the root's file: main, which returns what run
// gives, and a theorem that says what that is.
func rootOf(run string) string {
	return "main: (): i32 = i32(u8_trunc_u32(" + run + "))\n\ngives: theorem () { " + run + " == u32(42) }\n"
}

// testOf is the root's test file, which `oak test` runs.
func testOf(run string) string {
	return "package main\n\nimport(testing)\n\nTestGives: (): () {\n  test_check(" + run + " == u32(42), u32(1))\n}\n"
}

// place writes the importer into a module as the root, a nested module, a
// package, or a package two imports away. files are the other packages of
// the module.
func place(where string, im importer, files map[string]string) map[string]string {
	module := map[string]string{"oak.mod": Manifest}
	for name, text := range files {
		module[name] = text
	}
	run := "run()"
	switch where {
	case Root, HandsOn:
		module["main.oak"] = "package main\n\n" + im.body(false) + "\n" + rootOf(run)
	case Nested:
		run = "m.run()"
		module["main.oak"] = "package main\n\nmodule m {\n" + indent(im.body(true)) + "}\n\n" + rootOf(run)
	case Package:
		run = "m.run()"
		module["m/m.oak"] = "package m\n\n" + im.body(true)
		module["main.oak"] = "package main\n\n" + imp("m") + "\n\n" + rootOf(run)
	case TwoAway:
		run = "a.run()"
		module["m/m.oak"] = "package m\n\n" + im.body(true)
		module["a/a.oak"] = "package a\n\n" + imp("m") + "\n\npub run: (): u32 = m.run()\n"
		module["main.oak"] = "package main\n\n" + imp("a") + "\n\n" + rootOf(run)
	default:
		panic("genericargs: no importer " + where)
	}
	module["main_test.oak"] = testOf(run)
	return module
}

// A shape is a declaration an argument names, as its package writes it.
type shape struct {
	// name is the type's name and decl its declarations; exported is the
	// same text as a package exports it.
	name, decl, exported string
	// selects are the names a selective import takes for the shape.
	selects string
	// size is what size_of gives for the type.
	size int
}

var shapes = map[string]shape{
	"refinement": {
		name:     "Ow",
		decl:     "Ow: type = u16 where value > 5\n",
		exported: "pub Ow: type = u16 where value > 5\n",
		selects:  "Ow",
		size:     2,
	},
	"sum": {
		name:     "Sum",
		decl:     "Sum: type = Left: u32 | Right: u32\nfn (s: Sum) get(): u32 = s ? .Left(v) => v | .Right(w) => w\n",
		exported: "pub Sum: type = Left: u32 | Right: u32\npub fn (s: Sum) get(): u32 = s ? .Left(v) => v | .Right(w) => w\n",
		selects:  "Sum",
	},
	"record": {
		name:     "Rec",
		decl:     "Rec: type = struct { key: u32 }\n",
		exported: "pub Rec: type = struct { key: u32 }\n",
		selects:  "Rec",
	},
	"application": {
		name:     "Wrap[u16]",
		decl:     "Wrap[X]: type = struct { v: X }\nwrap: (v: u16): Wrap[u16] = Wrap { v: v }\n",
		exported: "pub Wrap[X]: type = struct { v: X }\npub wrap: (v: u16): Wrap[u16] = Wrap { v: v }\n",
		selects:  "Wrap, wrap",
		size:     2,
	},
}

// typesPackage is the package `t` of a twin, and of a row whose argument
// is imported: every shape, exported.
func typesPackage() string {
	var out strings.Builder
	out.WriteString("package t\n\n")
	for _, name := range []string{"refinement", "sum", "record", "application"} {
		out.WriteString(shapes[name].exported)
	}
	return out.String()
}

// A use is one way the text of the generic package reads its parameter.
type use struct {
	name, shape string
	// params is the package's parameter list, text its declarations with
	// %T where the parameter stands, sig the parameters of probe with %T
	// and args what a package that hands the call on passes.
	params, text, sig, args string
	// call is how the importer calls probe, with %I for the alias of the
	// import and %Q for the qualifier the importer names the shape's
	// package with; adds is what the importer adds to make 42.
	call string
	// q says the importer's call names the shape's package.
	q bool
}

// T writes text with spelled where the parameter stands.
func at(text, spelled string) string { return strings.ReplaceAll(text, "%T", spelled) }

var uses = []use{
	{name: "size", shape: "refinement", params: "T", text: "pub probe: (): u32 = u32(size_of[%T]())\n", sig: "()", args: "()", call: "%I.probe() + 40"},
	{name: "value", shape: "refinement", params: "T", text: "pub probe: (): u32 = u32(%T(42))\n", sig: "()", args: "()", call: "%I.probe()"},
	{name: "field", shape: "refinement", params: "T", text: "pub Box: type = struct { v: %T }\npub probe: (): u32 = u32(size_of[Box]())\n", sig: "()", args: "()", call: "%I.probe() + 40"},
	{name: "element", shape: "refinement", params: "T", text: "pub probe: (): u32 = u32(size_of[[4]%T]())\n", sig: "()", args: "()", call: "%I.probe() + 34"},
	{name: "method", shape: "sum", params: "T", text: "pub probe: (x: %T): u32 = x.get()\n", sig: "(x: %T)", args: "(x)", call: "%I.probe(%QSum.Left(42))", q: true},
	{name: "match", shape: "sum", params: "T", text: "pub probe: (x: %T): u32 = x ? .Left(v) => v | .Right(w) => w + 1\n", sig: "(x: %T)", args: "(x)", call: "%I.probe(%QSum.Left(42))", q: true},
	{name: "contract", shape: "record", params: "T: Keyed", text: "pub Keyed: type = { key: u32 }\npub probe: (x: %T): u32 = x.key\n", sig: "(x: %T)", args: "(x)", call: "%I.probe(%QRec { key: 42 })", q: true},
	{name: "applied-size", shape: "application", params: "T", text: "pub probe: (): u32 = u32(size_of[%T]())\n", sig: "()", args: "()", call: "%I.probe() + 40"},
	{name: "applied-field", shape: "application", params: "T", text: "pub Box: type = struct { v: %T }\npub probe: (): u32 = u32(size_of[Box]())\n", sig: "()", args: "()", call: "%I.probe() + 40"},
	{name: "applied-element", shape: "application", params: "T", text: "pub probe: (): u32 = u32(size_of[[4]%T]())\n", sig: "()", args: "()", call: "%I.probe() + 34"},
	{name: "applied-read", shape: "application", params: "T", text: "pub probe: (x: %T): u32 = u32(x.v)\n", sig: "(x: %T)", args: "(x)", call: "%I.probe(%Qwrap(42))", q: true},
}

// constUses read a value parameter.
var constUses = []use{
	{name: "const-value", params: "N: u32", text: "pub probe: (): u32 = %T\n", sig: "()", args: "()", call: "%I.probe()"},
	{name: "const-length", params: "N: u32", text: "pub probe: (): u32 = u32(size_of[[%T]u8]())\n", sig: "()", args: "()", call: "%I.probe()"},
	{name: "const-field", params: "N: u32", text: "pub Buf: type = struct { bytes: [%T]u8 }\npub probe: (): u32 = u32(size_of[Buf]())\n", sig: "()", args: "()", call: "%I.probe()"},
}

// builtinUses are the uses a builtin integer type takes.
var builtinUses = map[string]bool{"size": true, "value": true, "field": true, "element": true}

// parameter is the name of the first parameter of a parameter list.
func parameter(params string) string {
	name, _, _ := strings.Cut(params, ":")
	return strings.TrimSpace(name)
}

// call writes a use's call with the alias and the qualifier.
func (u use) calls(alias, qualifier string) string {
	return strings.ReplaceAll(strings.ReplaceAll(u.call, "%I", alias), "%Q", qualifier)
}

// generic is the generic package `g` of a use.
func (u use) generic() string {
	return "package g[" + u.params + "]\n\n" + at(u.text, parameter(u.params))
}

// handsOn is the generic package `h` that hands its parameter on to `g`.
func (u use) handsOn() string {
	name := parameter(u.params)
	return "package h[" + name + "]\n\ninner := " + imp("g") + "[" + name + "]\n\npub probe: " + at(u.sig, name) + ": u32 = inner.probe" + u.args + "\n"
}

// written is the package `gw`: the generic package written out for an
// argument spelled spelled there. needs says the text names package t.
func (u use) written(spelled string, needs bool) string {
	text := "package gw\n\n"
	if needs {
		text += imp("t") + "\n\n"
	}
	return text + at(u.text, spelled)
}

// writtenHandsOn is the package `hw`: `h` written out for the argument.
func (u use) writtenHandsOn(spelled string, needs bool) string {
	text := "package hw\n\n"
	if needs && strings.Contains(u.sig, "%T") {
		text += imp("t") + "\n"
	}
	return text + imp("gw") + "\n\npub probe: " + at(u.sig, spelled) + ": u32 = gw.probe" + u.args + "\n"
}

// An argument is one way an importer writes the argument of the import.
type argument struct {
	kind string
	// build gives, for a use, the importer's text and the other packages
	// of the row's module; ok is false where the kind has no row of the
	// use.
	build func(u use, where string) (im importer, files map[string]string, ok bool)
	// twin gives the same for the twin; where it is nil the twin is the
	// one every declared type has: the shape in package t.
	twin func(u use, where string) (im importer, files map[string]string)
}

// instance is the import of `g`, or of `h` where the importer is the
// root of a row whose generic package hands its parameter on.
func instance(where, arg string) (alias, line string) {
	if where == HandsOn {
		return "outer", "outer := " + imp("h") + "[" + arg + "]"
	}
	return "inst", "inst := " + imp("g") + "[" + arg + "]"
}

// generics are the generic packages of a row.
func generics(u use, where string) map[string]string {
	files := map[string]string{"g/g.oak": u.generic()}
	if where == HandsOn {
		files["h/h.oak"] = u.handsOn()
	}
	return files
}

// declaredTwin is the twin of a row whose argument is a declared type:
// the shape stands in package t, `gw` names it there, and the importer
// imports both.
func declaredTwin(u use, where string) (importer, map[string]string) {
	spelled := "t." + shapes[u.shape].name
	files := map[string]string{"t/t.oak": typesPackage(), "gw/gw.oak": u.written(spelled, true)}
	im := importer{}
	if u.q {
		im.imports = append(im.imports, imp("t"))
	}
	alias := "gw"
	if where == HandsOn {
		files["hw/hw.oak"] = u.writtenHandsOn(spelled, true)
		alias = "hw"
	}
	im.imports = append(im.imports, imp(alias))
	im.run = u.calls(alias, "t.")
	return im, files
}

// builtinTwin is the twin of a row whose argument is the builtin u16.
// beside is a declaration the importer makes beside the import.
func builtinTwin(u use, where, spelled string, beside []string) (importer, map[string]string) {
	files := map[string]string{"gw/gw.oak": u.written(spelled, false)}
	alias := "gw"
	if where == HandsOn {
		files["hw/hw.oak"] = u.writtenHandsOn(spelled, false)
		alias = "hw"
	}
	return importer{imports: []string{imp(alias)}, decls: beside, run: u.calls(alias, "")}, files
}

var arguments = []argument{
	{
		// A builtin type, written with its name.
		kind: "builtin",
		build: func(u use, where string) (importer, map[string]string, bool) {
			if !builtinUses[u.name] {
				return importer{}, nil, false
			}
			alias, line := instance(where, "u16")
			return importer{imports: []string{line}, run: u.calls(alias, "")}, generics(u, where), true
		},
		twin: func(u use, where string) (importer, map[string]string) { return builtinTwin(u, where, "u16", nil) },
	},
	{
		// A builtin type's name beside a declaration of the importer
		// under that name: the name written where a type stands is the
		// builtin (docs/spec/20-types.md section 11.0c), so the twin is
		// the row of the builtin with the declaration under a name of
		// its own.
		kind: "builtin-beside-a-declaration",
		build: func(u use, where string) (importer, map[string]string, bool) {
			if !builtinUses[u.name] {
				return importer{}, nil, false
			}
			alias, line := instance(where, "u16")
			return importer{imports: []string{line}, decls: []string{"u16: type = u64 where value > 5\n"}, run: u.calls(alias, "")}, generics(u, where), true
		},
		twin: func(u use, where string) (importer, map[string]string) {
			return builtinTwin(u, where, "u16", []string{"Own: type = u64 where value > 5\n"})
		},
	},
	{
		// A type the importer declares.
		kind: "own",
		build: func(u use, where string) (importer, map[string]string, bool) {
			s := shapes[u.shape]
			alias, line := instance(where, s.name)
			return importer{imports: []string{line}, decls: []string{s.decl}, run: u.calls(alias, "")}, generics(u, where), true
		},
	},
	{
		// A type of a package the importer imports, named with the alias.
		kind: "imported",
		build: func(u use, where string) (importer, map[string]string, bool) {
			s := shapes[u.shape]
			alias, line := instance(where, "t."+s.name)
			files := generics(u, where)
			files["t/t.oak"] = typesPackage()
			return importer{imports: []string{imp("t"), line}, run: u.calls(alias, "t.")}, files, true
		},
	},
	{
		// A type the importer binds by a selective import.
		kind: "selective",
		build: func(u use, where string) (importer, map[string]string, bool) {
			s := shapes[u.shape]
			alias, line := instance(where, s.name)
			files := generics(u, where)
			files["t/t.oak"] = typesPackage()
			return importer{imports: []string{"{ " + s.selects + " } := " + imp("t"), line}, run: u.calls(alias, "")}, files, true
		},
	},
	{
		// A type the importer binds by an open import. The package it
		// opens holds the row's shape alone, so that the open binds
		// nothing the row does not use.
		kind: "open",
		build: func(u use, where string) (importer, map[string]string, bool) {
			s := shapes[u.shape]
			alias, line := instance(where, s.name)
			files := generics(u, where)
			files["o/o.oak"] = "package o\n\n" + s.exported
			return importer{imports: []string{"open " + imp("o"), line}, run: u.calls(alias, "")}, files, true
		},
	},
	{
		// A type of a module nested in the importer.
		kind: "nested-module",
		build: func(u use, where string) (importer, map[string]string, bool) {
			s := shapes[u.shape]
			alias, line := instance(where, "inner."+s.name)
			return importer{imports: []string{line}, decls: []string{"module inner {\n" + indent(s.exported) + "}\n"}, run: u.calls(alias, "inner.")}, generics(u, where), true
		},
	},
}

// NotAnArgument is the code of an import whose argument is none of what
// section 6.7 lists.
const NotAnArgument = "OAK-M0302"

// held says what a row of the generated part of the table is held to
// where it is not its twin.
//
// A generic package that hands its own parameter on: section 6.7 lists
// what an argument is, and a parameter of the importing package is not on
// the list; whether an instance's own imports take its arguments is not
// said. The import is refused with the chapter's code, in the file of
// the package that writes it, until that is decided.
//
// A builtin beside a declaration of the root under its name, read as a
// value: the instance's `u16(42)` is a call, and a refinement the root
// declares under the name takes a call of it in any package of the
// program (library request D94). The row is counted until that is
// repaired; with the declaration in any other package it is its twin.
func held(row Row) Row {
	switch {
	case row.Importer == HandsOn:
		row.Code, row.Twin = NotAnArgument, nil
	case row.Kind == "builtin-beside-a-declaration" && row.Importer == Root && row.Use == "value":
		row.Open, row.Twin = "a refinement of the root under a builtin's name takes a call of the name in another package (D94)", nil
	}
	return row
}

// Rows is the table.
func Rows() []Row {
	var rows []Row
	for _, arg := range arguments {
		for _, u := range uses {
			for _, where := range Importers() {
				im, files, ok := arg.build(u, where)
				if !ok {
					continue
				}
				row := Row{Kind: arg.kind, Importer: where, Use: u.name, Files: place(where, im, files)}
				twin := arg.twin
				if twin == nil {
					twin = declaredTwin
				}
				tim, tfiles := twin(u, where)
				row.Twin = place(where, tim, tfiles)
				rows = append(rows, held(row))
			}
		}
	}
	// An integer constant for a value parameter.
	for _, u := range constUses {
		for _, where := range Importers() {
			alias, line := instance(where, "42")
			row := Row{Kind: "integer", Importer: where, Use: u.name}
			row.Files = place(where, importer{imports: []string{line}, run: u.calls(alias, "")}, generics(u, where))
			tim, tfiles := builtinTwin(u, where, "42", nil)
			row.Twin = place(where, tim, tfiles)
			rows = append(rows, held(row))
		}
	}
	rows = append(rows, written()...)
	sort.SliceStable(rows, func(i, j int) bool { return rows[i].Name() < rows[j].Name() })
	return rows
}
