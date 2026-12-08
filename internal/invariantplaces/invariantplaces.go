// Package invariantplaces generates programs in which a protocol stands
// in each kind of package and a theorem over its state and data stands in
// each place a program can state one.
//
// A theorem whose parameters are a protocol's projected state and data is
// an invariant of the protocol (docs/spec/125-verification.md section 2a):
// `oak prove` decides it on the reachable states, wherever it stands and
// however its package writes the two types. Every other reader of a
// protocol's invariants is held to the prover by these rows: the model
// checker's module and its configuration (`oak protocol --tla --cfg`,
// docs/spec/112-protocols.md section 4), the conformance of a
// hand-written module (section 4a), the explorer (`oak prove --explore`)
// and the language server's lens over the protocol (library request
// D105). They read the theorems in one place, the elaborated program
// (compiler.InvariantTheorems).
//
// The protocol is the root's (`R`), a module's nested in the root's file
// (`N`), or a package's in a directory that the root imports (`D`). The
// theorem stands beside it; in another file or a test file of its
// package; in the package that encloses or imports its own, which writes
// the types through the name of the module or of the import, through an
// alias, or with no qualifier under a selective or an open import; in a
// module beside it, in the same four ways; and in another package of a
// directory. Two rows write the types with no qualifier and no import
// that binds them, which no package may: their program does not check.
//
// A package's one function is named `answer`: the explorer writes a
// program of its own around the protocol and names a parameter of it
// `run`, which a function of that name in the root meets (it is refused
// with the checker's words about text the program did not write). That
// is the explorer's to repair; the rows are about which theorems are
// read, and keep clear of it.
//
// Each row is written twice. Broken, the protocol's one step lets the
// count reach five and the theorem says it stays at most three: the
// prover refutes the invariant at a reachable state, and so does a model
// checker that is asked it. Kept, the step stops at three: the theorem
// holds on the reachable states and on no others, so a reader that takes
// it for a plain theorem over every value of the state refutes it.
package invariantplaces

import (
	"fmt"
	"strings"
)

// Theorem is the name of the theorem every row states.
const Theorem = "bounded"

// module is the path of the module the rows are written in.
const module = "example.com/held"

// Argument names a program and the protocol in it, as a command is given
// them.
type Argument struct {
	// Target is the program: a file of the row, or a directory of it.
	Target string
	// Protocol is the protocol's name there: `Gate` in the root, `m.Gate`
	// through the name the root binds the package to, or through the
	// package's import path.
	Protocol string
	// Reads says the prover reads the theorem as the protocol's invariant
	// in that program.
	Reads bool
}

// Row is one place of the theorem for one place of the protocol.
type Row struct {
	// Name is the row's name, and What says what it places.
	Name, What string
	// Files are the program's files, by their path below its directory.
	Files map[string]string
	// Argument is the program that holds the protocol and, in every row
	// that checks, the theorem.
	Argument
	// Checks says the program of Argument checks. Where it does not, the
	// prover has no program to read.
	Checks bool
	// Others name other programs that hold the protocol: the package's
	// directory, and a file of the package given alone, which is the root
	// package of one file.
	Others []Argument
	// Document is the file that declares the protocol and Line the line of
	// the declaration, where the language server shows the protocol's
	// lens. InPackage says the program of the document's own package,
	// which the server proves, holds the theorem as the invariant.
	Document  string
	Line      int
	InPackage bool
}

// Rows are the rows: broken, with a protocol whose program breaks the
// invariant, or kept.
func Rows(broken bool) []Row {
	limit := 3
	if broken {
		limit = 5
	}
	gate := func(indent, pub string) string {
		lines := []string{
			pub + "Gate: protocol = {",
			"  data { n: u8 }",
			"  init { n: u8(0) }",
			"  initial Run",
			fmt.Sprintf("  up: Run -> Run when data.n < u8(%d) then { data.n = data.n + u8(1) }", limit),
			"}",
		}
		return indent + strings.Join(lines, "\n"+indent) + "\n"
	}
	theorem := func(indent, qualifier string) string {
		return fmt.Sprintf("%s%s: invariant (s: %sGateState, d: %sGateData) { d.n <= u8(3) }\n", indent, Theorem, qualifier, qualifier)
	}
	const imported = `import("` + module + `/m")`
	nested := func(inside string) string {
		return "module m {\n" + gate("  ", "pub ") + inside + "  pub answer: (): i32 = 42\n}\n"
	}
	beside := func(binding, qualifier string) string {
		return "module u {\n  " + binding + "\n" + theorem("  ", qualifier) + "  pub answer_u: (): i32 = 42\n}\n"
	}
	const (
		head     = "package main\n\n"
		mainOne  = "main: (): i32 = 42\n"
		mainM    = "main: (): i32 = m.answer()\n"
		mainBoth = "main: (): i32 = (m.answer() + u.answer_u()) / 2\n"
		manifest = "module " + module + "\noak 0.1.0\n"
	)
	packageM := "package m\n\n" + gate("", "pub ") + "pub answer: (): i32 = 42\n"
	importer := head + imported + "\n" + mainM
	file := func(target string) Argument { return Argument{Target: target, Protocol: "Gate"} }
	inFile := func(protocol string) Argument { return Argument{Target: "main.oak", Protocol: protocol, Reads: true} }
	inRoot := func(protocol string) Argument { return Argument{Target: ".", Protocol: protocol, Reads: true} }
	rows := []Row{
		// The protocol is the root's.
		{Name: "R-one", What: "the root's protocol, the theorem beside it in one file", Argument: inFile("Gate"), InPackage: true,
			Files: map[string]string{"main.oak": head + gate("", "") + theorem("", "") + mainOne}},
		{Name: "R-file", What: "the root's protocol, the theorem in another file of the root", Argument: inRoot("Gate"), InPackage: true,
			Others: []Argument{file("main.oak")},
			Files:  map[string]string{"main.oak": head + gate("", "") + mainOne, "laws.oak": head + theorem("", "")}},
		{Name: "R-test", What: "the root's protocol, the theorem in a test file of the root", Argument: inRoot("Gate"), InPackage: true,
			Others: []Argument{file("main.oak")},
			Files:  map[string]string{"main.oak": head + gate("", "") + mainOne, "laws_test.oak": head + theorem("", "")}},
		// The protocol is a module's, nested in the root's file.
		{Name: "N-own", What: "a nested module's protocol, the theorem in the module", Argument: inFile("m.Gate"), InPackage: true,
			Files: map[string]string{"main.oak": head + nested(theorem("  ", "")) + mainM}},
		{Name: "N-root", What: "a nested module's protocol, the theorem in the enclosing package through the module's name", Argument: inFile("m.Gate"), InPackage: true,
			Files: map[string]string{"main.oak": head + nested("") + theorem("", "m.") + mainM}},
		{Name: "N-root-sel", What: "a nested module's protocol, the theorem in the enclosing package through its selective import of the module", Argument: inFile("m.Gate"), InPackage: true,
			Files: map[string]string{"main.oak": head + "{ GateState, GateData } := " + imported + "\n" + nested("") + theorem("", "") + mainM}},
		{Name: "N-root-open", What: "a nested module's protocol, the theorem in the enclosing package through its open import of the module", Argument: inFile("m.Gate"), InPackage: true,
			Files: map[string]string{"main.oak": head + "open " + imported + "\n" + nested("") + theorem("", "") + mainM}},
		{Name: "N-root-bare", What: "a nested module's protocol, the theorem in the enclosing package with no qualifier and no import that binds the types", Argument: Argument{Target: "main.oak", Protocol: "m.Gate"},
			Files: map[string]string{"main.oak": head + nested("") + theorem("", "") + mainM}},
		{Name: "N-sib-q", What: "a nested module's protocol, the theorem in a module beside it through its import", Argument: inFile("m.Gate"), InPackage: true,
			Files: map[string]string{"main.oak": head + nested("") + beside(imported, "m.") + mainBoth}},
		{Name: "N-sib-alias", What: "a nested module's protocol, the theorem in a module beside it through an alias", Argument: inFile("m.Gate"), InPackage: true,
			Files: map[string]string{"main.oak": head + nested("") + beside("x := "+imported, "x.") + mainBoth}},
		{Name: "N-sib-sel", What: "a nested module's protocol, the theorem in a module beside it through a selective import", Argument: inFile("m.Gate"), InPackage: true,
			Files: map[string]string{"main.oak": head + nested("") + beside("{ GateState, GateData } := "+imported, "") + mainBoth}},
		{Name: "N-sib-open", What: "a nested module's protocol, the theorem in a module beside it through an open import", Argument: inFile("m.Gate"), InPackage: true,
			Files: map[string]string{"main.oak": head + nested("") + beside("open "+imported, "") + mainBoth}},
		{Name: "N-pkg", What: "a nested module's protocol, the theorem in a package in a directory that imports the module", Argument: inFile("m.Gate"), InPackage: true,
			Others: []Argument{inRoot("m.Gate")},
			Files: map[string]string{
				"main.oak":      head + `import("` + module + `/laws")` + "\n" + nested("") + "main: (): i32 = (m.answer() + laws.answer_l()) / 2\n",
				"laws/laws.oak": "package laws\n\n" + imported + "\n" + theorem("", "m.") + "pub answer_l: (): i32 = 42\n",
			}},
		// The protocol is a package's in a directory, which the root imports.
		{Name: "D-own", What: "a directory package's protocol, the theorem beside it in the package's file", Argument: inRoot("m.Gate"), InPackage: true,
			Others: []Argument{{Target: "m", Protocol: "Gate", Reads: true}, {Target: "m/m.oak", Protocol: "Gate", Reads: true}},
			Files:  map[string]string{"main.oak": importer, "m/m.oak": "package m\n\n" + gate("", "pub ") + theorem("", "") + "pub answer: (): i32 = 42\n"}},
		{Name: "D-file", What: "a directory package's protocol, the theorem in another file of the package", Argument: inRoot("m.Gate"), InPackage: true,
			Others: []Argument{{Target: "m", Protocol: "Gate", Reads: true}, file("m/m.oak")},
			Files:  map[string]string{"main.oak": importer, "m/m.oak": packageM, "m/laws.oak": "package m\n\n" + theorem("", "")}},
		{Name: "D-test", What: "a directory package's protocol, the theorem in a test file of the package", Argument: Argument{Target: "m", Protocol: "Gate", Reads: true}, InPackage: true,
			Others: []Argument{{Target: ".", Protocol: "m.Gate"}, file("m/m.oak")},
			Files:  map[string]string{"main.oak": importer, "m/m.oak": packageM, "m/laws_test.oak": "package m\n\n" + theorem("", "")}},
		{Name: "D-root-q", What: "a directory package's protocol, the theorem in its importer through the qualifier", Argument: inRoot("m.Gate"),
			Others: []Argument{inFile("m.Gate"), file("m"), file("m/m.oak")},
			Files:  map[string]string{"main.oak": head + imported + "\n" + theorem("", "m.") + mainM, "m/m.oak": packageM}},
		{Name: "D-root-alias", What: "a directory package's protocol, the theorem in its importer through an alias", Argument: inRoot("x.Gate"),
			Others: []Argument{file("m/m.oak")},
			Files:  map[string]string{"main.oak": head + "x := " + imported + "\n" + theorem("", "x.") + "main: (): i32 = x.answer()\n", "m/m.oak": packageM}},
		{Name: "D-root-sel", What: "a directory package's protocol, the theorem in its importer through a selective import", Argument: inRoot(module + "/m.Gate"),
			Others: []Argument{file("m/m.oak")},
			Files:  map[string]string{"main.oak": head + "{ GateState, GateData, answer } := " + imported + "\n" + theorem("", "") + "main: (): i32 = answer()\n", "m/m.oak": packageM}},
		{Name: "D-root-open", What: "a directory package's protocol, the theorem in its importer through an open import", Argument: inRoot(module + "/m.Gate"),
			Others: []Argument{file("m/m.oak")},
			Files:  map[string]string{"main.oak": head + "open " + imported + "\n" + theorem("", "") + "main: (): i32 = answer()\n", "m/m.oak": packageM}},
		{Name: "D-root-bare", What: "a directory package's protocol, the theorem in its importer with no qualifier and an import that binds the alias alone", Argument: Argument{Target: ".", Protocol: "m.Gate"},
			Others: []Argument{file("m/m.oak")},
			Files:  map[string]string{"main.oak": head + imported + "\n" + theorem("", "") + mainM, "m/m.oak": packageM}},
		{Name: "D-pkg-q", What: "a directory package's protocol, the theorem in another package that imports it", Argument: inRoot("m.Gate"),
			Others: []Argument{file("m/m.oak")},
			Files: map[string]string{
				"main.oak": head + imported + "\n" + `import("` + module + `/u")` + "\n" + mainBoth,
				"m/m.oak":  packageM,
				"u/u.oak":  "package u\n\n" + imported + "\n" + theorem("", "m.") + "pub answer_u: (): i32 = 42\n",
			}},
	}
	for i := range rows {
		row := &rows[i]
		row.Checks = row.Reads
		row.Files["oak.mod"] = manifest
		row.Document = "main.oak"
		if strings.HasPrefix(row.Name, "D-") {
			row.Document = "m/m.oak"
		}
		for number, line := range strings.Split(row.Files[row.Document], "\n") {
			if strings.Contains(line, "Gate: protocol = {") {
				row.Line = number + 1
			}
		}
	}
	return rows
}
