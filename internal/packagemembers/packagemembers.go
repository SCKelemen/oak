// Package packagemembers generates modules in which a package declares
// one thing and the package that imports it names what the declaration
// gives, in each way a name of another package can be written.
//
// A package's declarations are its members: private to it unless `pub`,
// named by an importer through the import's alias, or without one through
// a selective or an open import, and never otherwise
// (docs/spec/83-modules.md sections 3.2, 3.4 and 6.1). A protocol and a
// `literals` declaration project functions and types "in the declaring
// package", and "`pub` on the declaration exports every projection"
// (docs/spec/112-protocols.md section 2, docs/spec/113-literals.md
// section 2). The rows hold the projections to the rule a function, a
// binding and a type are held to: those three are in the table as the
// measure (library request D89).
//
// A module has a root and a package `m` that declares the thing, with
// `pub` or without. The names are used inside `m`; by the importer through
// the alias (`m.name`); by the importer with no qualifier; and through a
// selective and an open import. The package stands as a directory, with
// the root as its importer, and as a module nested in the root's file,
// with the root and with a second nested module as its importer. Two more
// rows declare a thing of one name in two packages, and one declares it
// in the root with the package below writing its names. Where a module is
// accepted, main gives 42.
package packagemembers

import "strings"

// The ways a name of the package is used.
const (
	// Inside uses the names in the package that declares them.
	Inside = "inside"
	// Qualified writes them in the importer through the import's alias.
	Qualified = "qualified"
	// Unqualified writes them in the importer with no qualifier, beside an
	// import that binds the alias alone.
	Unqualified = "unqualified"
	// Selective imports them by name.
	Selective = "selective"
	// Opened opens the package.
	Opened = "opened"
	// Twice declares the thing in two packages, each of which uses its own.
	Twice = "twice"
	// RootsOwn declares the thing in the root, and the package the root
	// imports writes its names with no qualifier: a package never names a
	// declaration of the root (section 3.4).
	RootsOwn = "roots-own"
)

// The placements of the package and of its importer.
const (
	// OneFile is the declaration and its use in one file: the twin.
	OneFile = "one-file"
	// Directory has the package in a directory and the root as importer.
	Directory = "package"
	// NestedInRoot has the package as a module nested in the root's file
	// and the root as importer: the enclosing package binds the module's
	// name (section 3.5).
	NestedInRoot = "nested-module"
	// NestedBeside has the package and its importer as two modules nested
	// in the root's file.
	NestedBeside = "nested-beside"
	// RootAndPackage and TwoPackages are the two placements of a thing
	// declared twice: by the root and a package, and by two packages.
	RootAndPackage = "root-and-package"
	TwoPackages    = "two-packages"
)

// Thing is what a package declares and the names the declaration gives.
type Thing struct {
	// Name is the kind of declaration and the kind of name read.
	Name string
	// Member says that the module pass takes the declaration for a member
	// of its package today (a function, a binding, a type): the measure.
	Member bool
	// declaration is the text of the declaration, after `pub ` or nothing.
	declaration []string
	// names are the names the importer writes, and use the declarations
	// and the expression of an i32 that reads them, given how each name is
	// spelled.
	names []string
	use   func(spelled map[string]string) (declarations []string, value string)
}

const (
	protocol = "VirtualIrq: protocol = {\n  initial Idle\n  inject: Idle -> Pending\n  eoi: Pending -> Idle\n}"
	literals = "Http: literals = {\n  \"GET \", \"PUT \",\n}"
	text     = "text: [8]u8 = [71, 69, 84, 32, 80, 85, 84, 32]"
)

// Things are the declarations of the table: a function, a binding and a
// type, which are members, and what a protocol and a literals declaration
// project, a function and a type of each.
var Things = []Thing{
	{Name: "function", Member: true, declaration: []string{"answer: (): i32 = 42"}, names: []string{"answer"},
		use: func(n map[string]string) ([]string, string) { return nil, n["answer"] + "()" }},
	{Name: "binding", Member: true, declaration: []string{"answer: i32 = 42"}, names: []string{"answer"},
		use: func(n map[string]string) ([]string, string) { return nil, n["answer"] }},
	{Name: "type", Member: true, declaration: []string{"Answer: type = | Yes: i32 | No"}, names: []string{"Answer"},
		use: func(n map[string]string) ([]string, string) {
			return []string{"read: (v: " + n["Answer"] + "): i32 = v ? | .Yes(k) => k | .No => 7"}, "read(.Yes(42))"
		}},
	{Name: "protocol-function", declaration: []string{protocol}, names: []string{"virtual_irq_legal", "virtual_irq_initial"},
		use: func(n map[string]string) ([]string, string) {
			return nil, "(" + n["virtual_irq_legal"] + "(" + n["virtual_irq_initial"] + "(), .Inject) ? 42 | 7)"
		}},
	{Name: "protocol-type", declaration: []string{protocol}, names: []string{"VirtualIrqState"},
		use: func(n map[string]string) ([]string, string) {
			return []string{"read: (s: " + n["VirtualIrqState"] + "): i32 = s ? | .Idle => 42 | .Pending => 7"}, "read(.Idle)"
		}},
	{Name: "literals-function", declaration: []string{literals}, names: []string{"http_count"},
		use: func(n map[string]string) ([]string, string) {
			return []string{"counted: (): i32 {", "  " + text, "  i32(u8_trunc_u32(" + n["http_count"] + "(view(&text)) + 40))", "}"}, "counted()"
		}},
	{Name: "literals-type", declaration: []string{literals}, names: []string{"HttpMatch", "http_match"},
		use: func(n map[string]string) ([]string, string) {
			return []string{"matched: (): i32 {", "  " + text, "  r: " + n["HttpMatch"] + " = " + n["http_match"] + "(view(&text), u32(4))", "  i32(u8_trunc_u32(r.at + r.which + 37))", "}"}, "matched()"
		}},
}

// Module is one thing used one way in one placement.
type Module struct {
	// Name is the thing, the way, whether the declaration is `pub`, and
	// the placement.
	Name, Thing, Way, Placement string
	Pub, Member                 bool
	// Files are the files of the module, by their paths under its root.
	Files map[string]string
	// Accepted is what the rule of a member gives the module: a name of
	// another package is reached through the alias or through a selective
	// or an open import, and only where its declaration is `pub`.
	Accepted bool
	// Value is what main gives where the module is accepted.
	Value int
}

const path = "example.com/d89"

func indented(lines []string) []string {
	var out []string
	for _, line := range lines {
		for _, one := range strings.Split(line, "\n") {
			out = append(out, "  "+one)
		}
	}
	return out
}

func joined(lines []string) string { return strings.Join(lines, "\n") + "\n" }

// declared is the declaration of a thing, with `pub` or without.
func (t Thing) declared(pub bool) []string {
	out := append([]string{}, t.declaration...)
	if pub {
		out[0] = "pub " + out[0]
	}
	return out
}

// spelled is how each name of a thing is written: through a qualifier,
// or as it is.
func (t Thing) spelled(qualifier string) map[string]string {
	out := map[string]string{}
	for _, name := range t.names {
		out[name] = qualifier + name
	}
	return out
}

// user is the importer's text for a way: its import of the package, the
// declarations that use the names, and the expression main returns.
func (t Thing) user(way, imported string) (imports, declarations []string, value string) {
	switch way {
	case Inside:
		return []string{`import("` + imported + `")`}, nil, "m.run()"
	case Qualified:
		declarations, value = t.use(t.spelled("m."))
		return []string{`import("` + imported + `")`}, declarations, value
	case Unqualified:
		// The import is used through the alias too, so that it is not
		// refused as one the package does not use.
		declarations, value = t.use(t.spelled(""))
		return []string{`import("` + imported + `")`}, declarations, "(" + value + " + m.run()) / 2"
	case Selective:
		declarations, value = t.use(t.spelled(""))
		return []string{"{ " + strings.Join(t.names, ", ") + ` } := import("` + imported + `")`}, declarations, value
	}
	declarations, value = t.use(t.spelled(""))
	return []string{`open import("` + imported + `")`}, declarations, value
}

// inside is the package's own text: the declaration, and a `run` that
// uses its names in the package itself. The function has the package's
// name in it, so that a package that opens another declares no `run` the
// other exports.
func (t Thing) inside(pub bool, run string) []string {
	declarations, value := t.use(t.spelled(""))
	out := append(t.declared(pub), declarations...)
	return append(out, run+": (): i32 = "+value)
}

// accepted is what the rule gives a way.
func accepted(way string, pub bool) bool {
	switch way {
	case Inside, Twice:
		return true
	case Unqualified, RootsOwn:
		return false
	}
	return pub
}

// Modules are the things, each used every way, with `pub` and without, in
// every placement; each thing as one file; and each declared twice.
func Modules() []Module {
	var out []Module
	manifest := "module " + path + "\noak 0.1.0\n"
	add := func(t Thing, way, placement string, pub bool, files map[string]string) {
		name := t.Name + "." + way
		if way != Twice && way != RootsOwn && placement != OneFile {
			if pub {
				name += ".pub"
			} else {
				name += ".private"
			}
		}
		files["oak.mod"] = manifest
		out = append(out, Module{Name: name + "." + placement, Thing: t.Name, Way: way, Placement: placement, Pub: pub, Member: t.Member,
			Files: files, Accepted: placement == OneFile || accepted(way, pub), Value: 42})
	}
	for _, t := range Things {
		// The twin: the declaration and its use in one file.
		add(t, Inside, OneFile, false, map[string]string{"main.oak": joined(append(append([]string{"package main", ""}, t.inside(false, "run")...), "main: (): i32 = run()"))})
		for _, pub := range []bool{true, false} {
			for _, way := range []string{Inside, Qualified, Unqualified, Selective, Opened} {
				imports, declarations, value := t.user(way, path+"/m")
				// A directory, and the root imports it.
				root := append(append([]string{"package main", ""}, imports...), declarations...)
				add(t, way, Directory, pub, map[string]string{
					"main.oak": joined(append(root, "main: (): i32 = "+value)),
					"m/m.oak":  joined(append([]string{"package m", ""}, t.inside(pub, "pub run")...)),
				})
				module := append(append([]string{"module m {"}, indented(t.inside(pub, "pub run"))...), "}")
				// A module nested in the root's file: the root binds its
				// name, and writes no import of its own.
				if way == Inside || way == Qualified || way == Unqualified {
					root := append(append([]string{"package main", ""}, module...), declarations...)
					add(t, way, NestedInRoot, pub, map[string]string{"main.oak": joined(append(root, "main: (): i32 = "+value))})
				}
				// Two modules nested in the root's file: the second
				// imports the first.
				user := append(append([]string{}, imports...), declarations...)
				user = append(user, "pub run_u: (): i32 = "+value)
				root = append(append([]string{"package main", ""}, module...), "module u {")
				root = append(append(root, indented(user)...), "}")
				add(t, way, NestedBeside, pub, map[string]string{"main.oak": joined(append(root, "main: (): i32 = u.run_u()"))})
			}
		}
	}
	// The root declares the thing, and the package it imports writes the
	// names with no qualifier.
	for _, t := range Things {
		declarations, value := t.use(t.spelled(""))
		below := append(append([]string{}, declarations...), "pub run: (): i32 = "+value)
		rootsOwn := t.inside(false, "run")
		add(t, RootsOwn, Directory, false, map[string]string{
			"main.oak": joined(append(append([]string{"package main", "", `import("` + path + `/m")`}, rootsOwn...), "main: (): i32 = (run() + m.run()) / 2")),
			"m/m.oak":  joined(append([]string{"package m", ""}, below...)),
		})
		module := append(append([]string{"module m {"}, indented(below)...), "}")
		add(t, RootsOwn, NestedInRoot, false, map[string]string{
			"main.oak": joined(append(append(append([]string{"package main", ""}, module...), rootsOwn...), "main: (): i32 = (run() + m.run()) / 2")),
		})
	}
	// One declaration in two packages: each uses its own.
	seen := map[string]bool{}
	for _, t := range Things {
		kind := strings.SplitN(t.Name, "-", 2)[0]
		if seen[kind] {
			continue
		}
		seen[kind] = true
		own := func(run string) []string { return t.inside(false, run) }
		add(t, Twice, RootAndPackage, false, map[string]string{
			"main.oak": joined(append(append([]string{"package main", "", `import("` + path + `/m")`}, own("run")...), "main: (): i32 = (run() + m.run()) / 2")),
			"m/m.oak":  joined(append([]string{"package m", ""}, own("pub run")...)),
		})
		add(t, Twice, TwoPackages, false, map[string]string{
			"main.oak": joined([]string{"package main", "", `import("` + path + `/a")`, `import("` + path + `/m")`, "main: (): i32 = (a.run() + m.run()) / 2"}),
			"a/a.oak":  joined(append([]string{"package a", ""}, own("pub run")...)),
			"m/m.oak":  joined(append([]string{"package m", ""}, own("pub run")...)),
		})
		nested := func(name string) []string {
			return append(append([]string{"module " + name + " {"}, indented(own("pub run"))...), "}")
		}
		add(t, Twice, RootAndPackage+"-nested", false, map[string]string{
			"main.oak": joined(append(append(append([]string{"package main", ""}, nested("m")...), own("run")...), "main: (): i32 = (run() + m.run()) / 2")),
		})
		add(t, Twice, TwoPackages+"-nested", false, map[string]string{
			"main.oak": joined(append(append(append([]string{"package main", ""}, nested("a")...), nested("m")...), "main: (): i32 = (a.run() + m.run()) / 2")),
		})
	}
	return out
}
