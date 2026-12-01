package compiler

import (
	"fmt"
	"reflect"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/stdlib"
	"github.com/SCKelemen/oak/typechecker"
)

// The table of what the standard library exports (stdlibExportTable) parses
// a package only when a name it spells after pub is asked about. These
// tests hold the three things that makes true: the answers are the ones a
// parse of every package gives, the advice built on them is still given for
// every registered package, and a program that is given no advice parses
// nothing.

// parsedStdlibExports is the table as it was built before: every registered
// package parsed, in path order. It is what the lazy table must agree with.
func parsedStdlibExports(t *testing.T) (exporters map[string][]stdlibExport, owners map[string]string, members map[string][]stdlibMember) {
	t.Helper()
	exporters = map[string][]stdlibExport{}
	owners = map[string]string{}
	members = map[string][]stdlibMember{}
	for _, path := range stdlibPackagePaths() {
		tree, err := New().WithSource(path+".oak", stdlib.Packages[path]).Parse().Get()
		if err != nil {
			t.Fatalf("library package %q does not parse: %v", path, err)
		}
		for _, stmt := range tree.Root.Statements {
			name, kind, exported, _, _ := declarationMember(stmt)
			if name == "" || !exported {
				continue
			}
			exporters[name] = append(exporters[name], stdlibExport{Package: path, Kind: kind})
			members[path] = append(members[path], stdlibMember{Name: name, Kind: kind})
			if sugarPackage(path) {
				owners[name] = path
			}
		}
		for _, compatibility := range stdlib.CompatibilityNames[path] {
			owners[compatibility.Name] = path
		}
	}
	return exporters, owners, members
}

// freshStdlibExports begins the export table again for one test, so that
// what the test counts is its own.
func freshStdlibExports(t *testing.T) {
	t.Helper()
	stdlibExports = &stdlibExportTable{}
	t.Cleanup(func() { stdlibExports = &stdlibExportTable{} })
}

// TestStdlibExportTableAgreesWithTheParser asks the lazy table about every
// name any library package exports or spells after pub, and requires the
// answer a parse of every package gives: the same packages, in the same
// order, with the same kinds, and the same owner for a flat sugar name. An
// exported declaration the text pass cannot see fails here, with its name.
func TestStdlibExportTableAgreesWithTheParser(t *testing.T) {
	exporters, owners, members := parsedStdlibExports(t)
	freshStdlibExports(t)

	names := map[string]bool{}
	for name := range exporters {
		names[name] = true
	}
	for name := range owners {
		names[name] = true
	}
	stdlibExports.spellings()
	for name := range stdlibExports.spelled {
		names[name] = true
	}
	// Names every program asks about and no package exports.
	for _, name := range []string{"", "*", "()", "T", "E", "K", "pub", "opaque", "no_such_member"} {
		names[name] = true
	}
	sorted := make([]string, 0, len(names))
	for name := range names {
		sorted = append(sorted, name)
	}
	sort.Strings(sorted)

	for _, name := range sorted {
		if got, want := stdlibExporters(name), exporters[name]; !reflect.DeepEqual(got, want) {
			t.Errorf("stdlibExporters(%q) = %v, a parse of every package gives %v", name, got, want)
		}
		gotOwner, gotOwned := sugarOwner(name)
		wantOwner, wantOwned := owners[name]
		if gotOwner != wantOwner || gotOwned != wantOwned {
			t.Errorf("sugarOwner(%q) = (%q, %v), a parse of every package gives (%q, %v)", name, gotOwner, gotOwned, wantOwner, wantOwned)
		}
	}

	exporting := 0
	for _, path := range stdlibPackagePaths() {
		if len(members[path]) != 0 {
			exporting++
		}
	}
	t.Logf("%d names asked: %d exported by %d of %d packages, %d flat sugar names", len(sorted), len(exporters), exporting, len(stdlib.Packages), len(owners))
	if len(exporters) == 0 || len(owners) == 0 {
		t.Fatal("the library exports nothing: the test compares nothing")
	}
}

// TestExportSpellings pins what the text pass reads as a name the text may
// export, form by form.
func TestExportSpellings(t *testing.T) {
	for _, c := range []struct {
		text string
		want []string
	}{
		{"pub area: (r: f64): f64 = r\n", []string{"area"}},
		{"pub Shape: type = Circle(f64) | Square(f64)\n", []string{"Shape"}},
		{"pub(opaque) Handle: type = struct { fd: i32 }\n", []string{"Handle"}},
		{"pub ( opaque )\n  Handle[N: u32]: type = struct { fd: i32 }\n", []string{"Handle"}},
		{"pub first[T]: (xs: []T): T = xs[0]\n", []string{"first"}},
		{"export(\"oak_area\") pub area: (r: f64): f64 = r\n", []string{"area"}},
		{"  pub indented: u32 = u32(1)\npub\tafter_tab: u32 = u32(2)\n", []string{"indented", "after_tab"}},
		{"pub größe: u32 = u32(1)\n", []string{"größe"}},
		{"public: u32 = u32(1)\nrepub name: u32 = u32(2)\npub_name: u32 = u32(3)\n", nil},
		{"area: (r: f64): f64 = r\npub", nil},
		{"pub (opaque", nil},
		{"pub (opaque\npub later: u32 = u32(1)\n", []string{"later"}},
		{"// pub in_a_comment: a name the parser never sees\n", []string{"in_a_comment"}},
	} {
		var got []string
		exportSpellings(c.text, func(name string) { got = append(got, name) })
		if !reflect.DeepEqual(got, c.want) {
			t.Errorf("exportSpellings(%q) = %q, want %q", c.text, got, c.want)
		}
	}
}

// adviceProbe is a program that imports one library package and names, one
// to a line, members of packages it does not import.
type adviceProbe struct {
	// imported is the package the program imports, and use a statement of
	// main that uses it: an unused import is itself rejected.
	imported, use string
	// packages are the packages whose members are named.
	packages []string
}

// suggested lists, from a parse of every package, the packages that export
// name with one of the kinds and that the probe does not import, as the
// advice lists them: in path order, with the spelling the import gives.
func (p adviceProbe) suggested(exporters map[string][]stdlibExport, name string, kinds map[modules.MemberKind]bool) []memberSuggestion {
	var found []memberSuggestion
	for _, export := range exporters[name] {
		if export.Package == p.imported || (kinds != nil && !kinds[export.Kind]) {
			continue
		}
		found = append(found, memberSuggestion{Spelling: modules.LastSegment(export.Package) + "." + name, Package: export.Package})
	}
	return found
}

// names lists the distinct members of the probe's packages that have one of
// the kinds, leaving out a name the imported package exports itself: that
// name is advised with the qualifier the program already has.
func (p adviceProbe) names(members map[string][]stdlibMember, kinds map[modules.MemberKind]bool) []string {
	own := map[string]bool{}
	for _, member := range members[p.imported] {
		own[member.Name] = true
	}
	seen := map[string]bool{}
	var names []string
	for _, path := range p.packages {
		for _, member := range members[path] {
			if kinds[member.Kind] && !own[member.Name] && !seen[member.Name] {
				seen[member.Name] = true
				names = append(names, member.Name)
			}
		}
	}
	sort.Strings(names)
	return names
}

// program writes the probe and returns the number of its first naming line,
// counted from zero. line gives the line that names the i-th name; head and
// tail wrap the lines in a function when they are statements.
func (p adviceProbe) program(names []string, head string, line func(i int, name string) string, tail string) (text string, first int) {
	var b strings.Builder
	fmt.Fprintf(&b, "package main\nimport(%q)\n\n", p.imported)
	first = 3
	if head != "" {
		b.WriteString(head)
		first++
	}
	for i, name := range names {
		b.WriteString(line(i, name))
	}
	b.WriteString(tail)
	fmt.Fprintf(&b, "\nmain: (): i32 {\n  %s\n  0\n}\n", p.use)
	return b.String(), first
}

// TestImportAdviceNamesEveryLibraryPackage names every exported member of
// every registered library package in a program that does not import its
// package, and requires the advice a parse of every package gives, word for
// word: OAK-M0117 with the import to add for a type or an interface in a
// signature, and the same advice as help on the checker's diagnostic for a
// value. Every registered package must be named by some advice.
func TestImportAdviceNamesEveryLibraryPackage(t *testing.T) {
	exporters, _, members := parsedStdlibExports(t)
	freshStdlibExports(t)

	all := stdlibPackagePaths()
	probes := []adviceProbe{
		{imported: "host", use: `host.host_write_all(host.host_stdout(), text_literal("hi\n"))`, packages: all},
		// The first probe imports host, so host's own members are named here.
		{imported: "bytes", use: `fits: Bool = bytes.range_fits(u32(8), u32(1), u32(2))`, packages: []string{"host"}},
	}
	valueKinds := map[modules.MemberKind]bool{modules.KindValue: true}
	advised := map[string]bool{}
	typesNamed, typesAdvised, valuesNamed, valuesAdvised := 0, 0, 0, 0
	for _, probe := range probes {
		// Types and interfaces, each in the signature of a declaration.
		names := probe.names(members, typeMemberKinds)
		text, first := probe.program(names, "", func(i int, name string) string {
			return fmt.Sprintf("oak_probe_%d: (x: %s): i32 = 0\n", i, name)
		}, "")
		var diagnostics []*diagnostic.Diagnostic
		if len(names) != 0 {
			rejected := packageDiagnostics(t, map[string]string{"main.oak": text})
			if rejected.Phase != "modules" {
				t.Fatalf("import(%q): types rejected in phase %q, want modules: %v", probe.imported, rejected.Phase, rejected)
			}
			diagnostics = rejected.Diagnostics
		}
		reported := map[string]bool{}
		for _, d := range diagnostics {
			at := int(d.Range.Start.Line) - first
			if d.Code != CodeUnqualifiedMember || at < 0 || at >= len(names) {
				t.Errorf("import(%q): unexpected diagnostic %s at line %d: %s", probe.imported, d.Code, d.Range.Start.Line+1, d.Title)
				continue
			}
			name := names[at]
			suggestions := probe.suggested(exporters, name, typeMemberKinds)
			want := importableMemberDiagnostic(&ast.Identifier{Value: name}, suggestions)
			if d.Title != want.Title || adviceText(d) != adviceText(want) {
				t.Errorf("import(%q): %s for %s reads\n  %s\n  %s\na parse of every package gives\n  %s\n  %s", probe.imported, d.Code, name, d.Title, adviceText(d), want.Title, adviceText(want))
			}
			reported[name] = true
			packages, _ := suggestionLists(suggestions)
			for _, path := range packages {
				advised[path] = true
			}
		}
		// A type name is passed over only when the program declares it:
		// the core prelude's types are in every program.
		for _, name := range names {
			if !reported[name] {
				t.Logf("import(%q): no advice for type %s", probe.imported, name)
			}
		}
		typesNamed += len(names)
		typesAdvised += len(reported)

		// Values, each read by a statement of one function.
		names = probe.names(members, valueKinds)
		text, first = probe.program(names, "oak_probe: (): i32 {\n", func(i int, name string) string {
			return fmt.Sprintf("  v%d := %s\n", i, name)
		}, "  0\n}\n")
		diagnostics = nil
		if len(names) != 0 {
			rejected := packageDiagnostics(t, map[string]string{"main.oak": text})
			if rejected.Phase != "typecheck" {
				t.Fatalf("import(%q): values rejected in phase %q, want typecheck: %v", probe.imported, rejected.Phase, rejected)
			}
			diagnostics = rejected.Diagnostics
		}
		reported = map[string]bool{}
		for _, d := range diagnostics {
			at := int(d.Range.Start.Line) - first
			if at < 0 || at >= len(names) || (d.Code != typechecker.CodeUndefinedName && d.Code != typechecker.CodeUnknownType) {
				continue
			}
			name := names[at]
			suggestions := probe.suggested(exporters, name, nil)
			want := importableAdvice(name, suggestions)
			helped := false
			for _, advice := range d.Advice {
				helped = helped || advice.Message == want
			}
			if !helped {
				t.Errorf("import(%q): %s for %s has the advice\n  %s\na parse of every package gives\n  %s", probe.imported, d.Code, name, adviceText(d), want)
			}
			reported[name] = true
			packages, _ := suggestionLists(suggestions)
			for _, path := range packages {
				advised[path] = true
			}
		}
		// A value name is passed over only when it is bound without an
		// import: a builtin's name, or a name of the core prelude.
		for _, name := range names {
			if !reported[name] {
				t.Logf("import(%q): no advice for value %s", probe.imported, name)
			}
		}
		valuesNamed += len(names)
		valuesAdvised += len(reported)
	}
	t.Logf("advice checked for %d of %d types and interfaces and %d of %d values", typesAdvised, typesNamed, valuesAdvised, valuesNamed)
	if 20*(typesNamed-typesAdvised) > typesNamed || 20*(valuesNamed-valuesAdvised) > valuesNamed {
		t.Errorf("more than one name in twenty is given no advice: %d of %d types and interfaces and %d of %d values are advised on", typesAdvised, typesNamed, valuesAdvised, valuesNamed)
	}
	for _, path := range all {
		if !advised[path] {
			t.Errorf("no advice names the library package %q: the import to add is not suggested for any of its %d exported members", path, len(members[path]))
		}
	}
}

// exportTableParsesFor compiles one accepted program to C and returns the
// number of library packages the export table parsed for it.
func exportTableParsesFor(t *testing.T, source string) uint64 {
	t.Helper()
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": source})
	before := stdlibExportParses.Load()
	if _, err := New().WithPackageDir(root).EmitC().Get(); err != nil {
		t.Fatalf("the program is rejected: %v", err)
	}
	return stdlibExportParses.Load() - before
}

// TestExportTableParsesNothingForAcceptedPrograms holds the cost of the
// export table where a compile pays it. The table used to parse every
// library package the first time a name was asked about, and every program
// that imports a library package asks, about the type parameters of the
// library's own generics: 2.4 of the 2.9 billion instructions of building a
// hello world, and 98 percent of the bytes it allocated. The count here is
// the packages the table parses, which depends on the program alone: none
// for a program that is given no advice, and for a program that is given
// some, the packages that spell the name after pub and no other.
func TestExportTableParsesNothingForAcceptedPrograms(t *testing.T) {
	freshStdlibExports(t)
	for _, program := range []struct{ name, source string }{
		{"hello", `package main
import("host")

main: (): i32 {
  host.host_write_all(host.host_stdout(), text_literal("hi\n"))
  0
}
`},
		{"strings", `package main
import("strings")

main: (): i32 {
  src: []u8 = text_literal("Strasse 12345")
  strings.utf8_validate(src) ? 0 | 1
}
`},
		{"json", `package main
import("json")

main: (): i32 {
  src: []u8 = text_literal("\"abc\"")
  json.json_string_run(src, u32(1)) == u32(4) ? 0 | 1
}
`},
	} {
		if parses := exportTableParsesFor(t, program.source); parses != 0 {
			t.Errorf("%s: the export table parsed %d library packages for a program that is given no advice", program.name, parses)
		}
	}
	if len(stdlibExports.spelled) == 0 {
		t.Fatal("the export table was never asked: the accepted programs measure nothing")
	}

	// A program that is given advice pays for the packages that could
	// export the name, not for the library.
	spelling := stdlibExports.spelled["Builder"]
	if len(spelling) == 0 || len(spelling) >= len(stdlib.Packages)/4 {
		t.Fatalf("%d of %d library packages spell Builder after pub: choose another name for this test", len(spelling), len(stdlib.Packages))
	}
	before := stdlibExportParses.Load()
	rejected := packageDiagnostics(t, map[string]string{"main.oak": `package main
import("host")

render: (b: Builder): i32 = 0

main: (): i32 {
  host.host_write_all(host.host_stdout(), text_literal("hi\n"))
  0
}
`})
	if findDiagnostic(rejected, CodeUnqualifiedMember) == nil {
		t.Fatalf("expected %s for an unimported Builder, got: %v", CodeUnqualifiedMember, rejected)
	}
	if parses := stdlibExportParses.Load() - before; parses != uint64(len(spelling)) {
		t.Errorf("the export table parsed %d library packages to advise on Builder; %d spell it after pub (%s)", parses, len(spelling), strings.Join(spelling, ", "))
	}
}
