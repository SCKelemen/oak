package tryshapes

import (
	"regexp"
	"strings"
)

// A program of the table placed in a module (library request D86).
//
// What a text means as one file it means in every package: the root is
// the reference. The lowering of `try` read the spelling of the function's
// result after the module pass had given a package's own declarations
// their internal names, so a `try` over the package's own Result was
// accepted in the root and refused in any other package. The reading of a
// fallible transition of a protocol (docs/spec/112-protocols.md section
// 5a) took the same name the same way: Transitions are its programs.
//
// Placed puts each program of the table seven ways: the root as one file,
// the root beside a second package, a package that is not the root, a
// module nested in the root's file (docs/spec/83-modules.md section 3.5:
// a package without a directory, so one file shows the difference), a
// root that imports the program's types selectively, a root that opens
// the package that declares them, and a root that names them through the
// package's alias. The last three exist for the programs that declare a
// type; the last one for those of them in which no parameter is spelled
// like a type of the program, since `held.Result` cannot be a parameter.

// Placements are the seven ways, in the table's order.
var Placements = []string{"root", "root-beside-a-package", "package", "nested-module", "types-imported-selectively", "types-opened", "types-qualified"}

// Module is one program in one placement: the files of a module, by
// their paths under its root.
type Module struct {
	// Name is the program's name and the placement.
	Name, Program, Shape, Site, Placement string
	Files                                 map[string]string
	// Refused, Says and Other are the program's verdict in the root
	// (Program.Refused, Program.Says, Program.Other): the reference.
	Refused, Says, Other string
	// Value is what the program gives where it is built.
	Value int
}

const (
	modulePath = "example.com/placed"
	manifest   = "module " + modulePath + "\noak 0.1.0\n"
)

var typeDeclaration = regexp.MustCompile(`^([A-Z][A-Za-z0-9]*)(\[[^\]]*\])?: type = `)

// besideItsProtocol ends the declaration of a type that stays with the
// code where the other types are held by another package: the resource
// of a protocol, which the protocol names.
const besideItsProtocol = " // the protocol's resource"

// parts cuts a program of the table into its imports, the declarations
// of its types, its functions and theorems, and its main.
func parts(source string) (imports, types []string, names []string, code []string, main []string) {
	inMain := false
	for _, line := range strings.Split(strings.TrimSuffix(source, "\n"), "\n") {
		switch {
		case inMain:
			main = append(main, line)
		case strings.HasPrefix(line, "import("):
			imports = append(imports, line)
		case typeDeclaration.MatchString(line) && !strings.HasSuffix(line, besideItsProtocol):
			types = append(types, line)
			names = append(names, typeDeclaration.FindStringSubmatch(line)[1])
		case strings.HasPrefix(line, "main: (): i32"):
			inMain = true
			main = append(main, line)
		default:
			code = append(code, line)
		}
	}
	return imports, types, names, code, main
}

// indented is the lines two columns in: the body of a nested module.
func indented(groups ...[]string) []string {
	var out []string
	for _, group := range groups {
		for _, line := range group {
			if line != "" {
				line = "  " + line
			}
			out = append(out, line)
		}
	}
	return out
}

// qualified is the lines with each of the names written through the
// alias `held`, and whether a line binds one of the names as a parameter,
// which the alias cannot spell.
func qualified(names []string, groups ...[]string) (out []string, binds bool) {
	for _, group := range groups {
		for _, line := range group {
			for _, name := range names {
				if strings.Contains(line, "["+name+"]: (") {
					binds = true
				}
				line = regexp.MustCompile(`(^|[^A-Za-z0-9_.])`+name+`\b`).ReplaceAllString(line, "${1}held."+name)
			}
			out = append(out, line)
		}
	}
	return out, binds
}

func lines(groups ...[]string) string {
	var b strings.Builder
	for _, group := range groups {
		for _, line := range group {
			b.WriteString(line + "\n")
		}
	}
	return b.String()
}

// Placed are the programs of the table in their placements.
func Placed() []Module { return place(Programs()) }

// Transitions are four programs of a protocol with a fallible transition,
// `Result[Handle[To], Handle[From]]`, in their placements: over the
// program's own Result and over the library's, each alone and with a
// `try` that re-raises the handle in the state the transition left it in.
// Each gives 42.
func Transitions() []Module { return place(transitions()) }

func transitions() []Program {
	const custody = `Segment[S]: type = struct { id: u32, generation: u32 }` + besideItsProtocol + `
Custody: protocol = {
  resource Segment
  initial Fresh
  publish: Fresh -> Published via try_publish(consumed s)
  evict: Published -> Evicted via evict(consumed s)
}
try_publish: (s: Segment[Fresh]): Result[Segment[Published], Segment[Fresh]] =
  s.id == u32(0) ? { .Err(s) } | { .Ok(Segment { id: s.id, generation: s.generation + u32(1) }) }
evict: (s: Segment[Published]): Segment[Evicted] = Segment { id: s.id, generation: s.generation + u32(1) }
`
	const direct = `main: (): i32 {
  fresh: Segment[Fresh] = Segment { id: u32(7), generation: u32(0) }
  r: Result[Segment[Published], Segment[Fresh]] = try_publish(fresh)
  r ? | .Ok(p) => { gone: Segment[Evicted] = evict(p); gone.generation == u32(2) ? 42 | 1 } | .Err(f) => { f.generation == u32(0) ? 50 | 2 }
}
`
	const chained = `publish_then_evict: (s: Segment[Fresh]): Result[Segment[Evicted], Segment[Fresh]] {
  p: Segment[Published] = try try_publish(s)
  .Ok(evict(p))
}
main: (): i32 {
  fresh: Segment[Fresh] = Segment { id: u32(7), generation: u32(0) }
  publish_then_evict(fresh) ? | .Ok(g) => { g.generation == u32(2) ? 42 | 3 } | .Err(f) => { f.id == u32(0) ? 5 | 4 }
}
`
	var out []Program
	for _, result := range []struct{ name, about, decls string }{
		{"transition-own-result", "a fallible transition over the program's own Result", ownResult},
		{"transition-lib-result", "a fallible transition over the library's Result", std},
	} {
		out = append(out,
			Program{Name: result.name + ".matched", Shape: result.name, Site: "matched", About: result.about + ", matched where it is called",
				Source: result.decls + custody + direct, Value: 42},
			Program{Name: result.name + ".tried", Shape: result.name, Site: "tried", About: result.about + ", under a try that re-raises the handle",
				Source: result.decls + custody + chained, Value: 42})
	}
	return out
}

// place puts each program in its placements.
func place(programs []Program) []Module {
	var out []Module
	for _, p := range programs {
		imports, types, names, code, main := parts(p.Source)
		public := make([]string, len(types))
		for i, declaration := range types {
			public[i] = "pub " + declaration
		}
		// main as the exported function of a package.
		run := append([]string{"pub run" + strings.TrimPrefix(main[0], "main")}, main[1:]...)
		const root = "package main\n\n"
		importOf := func(pkg string) []string { return []string{`import("` + modulePath + "/" + pkg + `")`} }
		placed := map[string]map[string]string{
			"root": {"main.oak": root + lines(imports, types, code, main)},
			"root-beside-a-package": {
				"main.oak":      root + lines(importOf("side"), imports, types, code, []string{"beside: (n: u32): u32 = side.same(n)"}, main),
				"side/side.oak": "package side\n\npub same: (n: u32): u32 = n\n",
			},
			"package": {
				"main.oak": root + lines(importOf("m"), []string{"", "main: (): i32 = m.run()"}),
				"m/m.oak":  "package m\n\n" + lines(imports, types, code, run),
			},
			"nested-module": {
				"main.oak": root + lines([]string{"module m {"}, indented(imports, types, code, run), []string{"}", "", "main: (): i32 = m.run()"}),
			},
		}
		if len(types) != 0 {
			held := "package m\n\n" + lines(imports, public)
			placed["types-imported-selectively"] = map[string]string{
				"main.oak": root + lines(imports, []string{"{ " + strings.Join(names, ", ") + ` } := import("` + modulePath + `/m")`}, code, main),
				"m/m.oak":  held,
			}
			placed["types-opened"] = map[string]string{
				"main.oak": root + lines(imports, []string{`open import("` + modulePath + `/m")`}, code, main),
				"m/m.oak":  held,
			}
			if named, binds := qualified(names, code, main); !binds {
				placed["types-qualified"] = map[string]string{
					"main.oak": root + lines(imports, []string{`held := import("` + modulePath + `/m")`}, named),
					"m/m.oak":  held,
				}
			}
		}
		for _, placement := range Placements {
			files := placed[placement]
			if files == nil {
				continue
			}
			files["oak.mod"] = manifest
			out = append(out, Module{Name: p.Name + "." + placement, Program: p.Name, Shape: p.Shape, Site: p.Site, Placement: placement,
				Files: files, Refused: p.Refused, Says: p.Says, Other: p.Other, Value: p.Value})
		}
	}
	return out
}
