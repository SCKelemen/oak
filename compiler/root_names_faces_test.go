package compiler_test

import (
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/internal/rootnames"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/prove"
	"github.com/SCKelemen/oak/scanner"
)

// The faces of library request D94 (docs/notes/library-language-requests-
// 2026-11.md): what a declaration of the root package under a name the
// language means did to the text of another package, of an instance of a
// generic package and of the standard library, one module for each. Each
// is a row of the table of internal/rootnames, named here by what was
// found, and held to what `oak vet` says of it, to the value its main
// gives in the interpreter, and to what the decider written in Go says
// of its theorem, which states that value. The table holds every row to
// its twin; a face says what the row is told, so that the rule is read
// here without the twin.
var rootNameFaces = []struct {
	// code is the refusal the rule gives, "" where the module is
	// accepted and gives 42. was is what the compilers before the
	// repair made of the module.
	name, row, code, was string
}{
	{"a conversion's name under a refinement of the root", "called-builtin/u8_trunc_u32/refinement-above/package/calls-it", "", "accepted, 1 for 42"},
	{"a constructor under a refinement of the root that refuses the argument", "builtin-type-name/u8/refinement-below/package/calls-it", "", "accepted, main stops at the root's guard"},
	{"the same in a module nested in the root's file", "builtin-type-name/u8/refinement-below/nested/calls-it", "", "accepted, main stops at the root's guard"},
	{"the same in an instance of a generic package", "builtin-type-name/u16/refinement-below/instance/calls-it", "", "accepted, main stops at the root's guard"},
	{"an instance at the builtin whose text calls its parameter", "builtin-type-name/u16/refinement-below/instance-at-the-builtin/calls-it", "", "accepted, main stops at the root's guard"},
	{"a conversion two imports away under a refinement of another base", "builtin-type-name/i64/refinement-below/two-away/converts-with-it", "", "OAK-T0000 in the package"},
	{"a record literal that named the root's record", "builtin-type-name/u8/struct/nested/a-record-literal", "OAK-T1002", "accepted, 42"},
	{"a variant that named the root's sum type", "builtin-type-name/u8/sum/package/a-variant", "OAK-T1001", "accepted, 42"},
	{"a pattern that named the root's sum type", "builtin-type-name/u8/sum/two-away/a-pattern", "OAK-T1001", "accepted, 42"},
	{"the root's binding read as a value", "builtin-type-name/u8/binding/instance/as-a-value", "OAK-T1001", "accepted, 42"},
	{"an application that named the root's generic record", "builtin-type-name/u8/generic-record/package/the-base-of-an-application", "OAK-T1004", "accepted, 42"},
	{"an application of a layout query's name that constructed the root's generic refinement", "called-builtin/size_of/generic-refinement/package/its-call-at-a-literal", "OAK-T0000", "accepted, 42"},
	{"the same in a module nested in the root's file", "called-builtin/align_of/generic-refinement/nested/its-call-at-a-literal", "OAK-T0000", "accepted, 42"},
	{"a layout query in a package beside the root's generic refinement under its name", "called-builtin/offset_of/generic-refinement/package/its-call", "", "accepted, 42, and the same now"},
	{"len under a refinement of the root", "called-builtin/len/refinement-above/package/calls-it", "", "OAK-T0000 in the package"},
	{"assert under a refinement of the root", "called-builtin/assert/refinement-above/nested/calls-it", "", "OAK-T0000 in the package"},
	{"a checked operation under a refinement of the root", "called-builtin/u32_saturating_add/refinement-above/two-away/calls-it", "", "OAK-T0000 in the package"},
	{"a parameter of function type under the name of a record of the root", "bound-name/len/struct/package/a-parameter-that-holds-a-function", "", "accepted; refused under the function's spelling (OAK-T1003)"},
	{"a local that holds a function under the name of a binding of the root", "bound-name/len/binding/instance/a-local-that-holds-a-function", "", "OAK-T0000 in the package"},
	{"a local that holds a function under the name of a refinement of the root", "bound-name/len/refinement-above/nested/a-local-that-holds-a-function", "", "OAK-T1101 in the package"},
	{"a parameter under the name of a record of the root", "bound-name/u8/struct/two-away/a-parameter", "", "OAK-T1003 in the package"},
	{"a local under the name of a refinement of the root", "bound-name/u8/refinement-above/package/a-local", "", "OAK-T1003 in the package"},
	{"the library's text beside a refinement under u8", "library-builtin/u8/refinement-above/spliced-library/its-own-text", "", "OAK-T1103 in the library's file"},
	{"the testing library's text beside a refinement under u8", "library-builtin/u8/refinement-above/spliced-testing-library/its-own-text", "", "OAK-T1101 in the library's file"},
	{"a library package's text beside a refinement under u8", "library-builtin/u8/refinement-above/library-packages/its-own-text", "", "OAK-T1103 in the library's file"},
	{"a record under a parameter of a library function", "library-bound-name/value/struct/spliced-library/its-own-text", "", "OAK-T1003 in the library's file"},
	{"a refinement under a parameter of the core prelude", "library-bound-name/item/refinement-above/library-packages/its-own-text", "", "an internal error of the compiler"},
	{"a record under a parameter of the core prelude", "library-bound-name/item/struct/library-packages/its-own-text", "", "an internal error of the compiler"},
}

// TestADeclarationOfTheRootIsTheRoots holds each face to what the
// language says of it (docs/spec/83-modules.md section 3.4).
func TestADeclarationOfTheRootIsTheRoots(t *testing.T) {
	rows := map[string]rootnames.Row{}
	for _, row := range rootnames.Rows() {
		rows[row.Label()] = row
	}
	for _, face := range rootNameFaces {
		face := face
		t.Run(strings.ReplaceAll(face.name, " ", "_"), func(t *testing.T) {
			row, listed := rows[face.row]
			if !listed {
				t.Fatalf("the table has no row %s", face.row)
			}
			checkRootNamesModule(t, row.Files, false, face.code, face.was)
		})
	}
	if len(rootNameFaces) < 25 {
		t.Fatalf("%d faces: the list lost some", len(rootNameFaces))
	}
}

// checkRootNamesModule writes a module and holds it to a refusal with
// the code given, or, where code is "", to being accepted, to main
// giving 42 in the interpreter and to the decider written in Go deciding
// the theorem `gives`. withTests reads the module's test files too, as
// `oak prove` and `oak test` do.
func checkRootNamesModule(t *testing.T, files map[string]string, withTests bool, code, was string) {
	t.Helper()
	dir := t.TempDir()
	for name, text := range files {
		file := filepath.Join(dir, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	module := func() compiler.Compilation {
		return compiler.New().WithPackageDir(dir).WithTestFiles(withTests)
	}
	// What `oak vet` says.
	model, err := module().WithCodegenChecks().SemanticModel().Get()
	if code != "" {
		if err == nil {
			t.Fatalf("accepted, and the chapter refuses it with %s (before: %s)", code, was)
		}
		if got := faceCode.FindString(err.Error()); got != code {
			t.Fatalf("refused with %s, want %s (before: %s)\n%v", got, code, was, err)
		}
		return
	}
	if err != nil {
		t.Fatalf("refused (before: %s)\n%v", was, err)
	}
	if _, err := module().WithCodegenChecks().EmitC().Get(); err != nil {
		t.Fatalf("checked, and no C is emitted (before: %s)\n%v", was, err)
	}
	// What main gives.
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if stopped, isError := evaluator.Eval(model.Tree.Root, env).(*object.Error); isError {
		t.Fatalf("the interpreter stopped: %s (before: %s)", stopped.Message, was)
	}
	result := evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env)
	if value, isInteger := result.(*object.Integer); !isInteger || value.Value != 42 {
		t.Fatalf("main gives %s, want 42 (before: %s)", result.Inspect(), was)
	}
	// What the decider says of the theorem that states it.
	proved, err := module().WithSyntaxRewrite(prove.Obligations).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	results, err := prove.Theorems(proved, prove.DefaultCases)
	if err != nil {
		t.Fatal(err)
	}
	verdict := "not stated"
	for _, result := range results {
		if result.Name == "gives" {
			verdict = string(result.Status)
		}
	}
	if verdict != string(prove.Decided) {
		t.Fatalf("the theorem gives is %s, want %s (before: %s)", verdict, prove.Decided, was)
	}
}

// The three rows of the table of generic package arguments
// (internal/genericargs) that met this request before the table named
// them off the library: a module that `oak vet` and a build accepted,
// and that `oak prove` and `oak test` refused, because they read the
// module's test file, whose `import(testing)` splices the testing
// library beside the root's declarations. The library binds `count` as a
// parameter and as a local, and calls `len`: beside the root's
// refinement under either name its own text was refused.
var rootNamesBesideATestFile = []struct {
	name  string
	files map[string]string
}{
	{"an argument under the name of a parameter of a library function", map[string]string{
		"g/g.oak":  "package g[T]\n\npub probe: (count: u32): u32 = count + u32(size_of[T]())\n",
		"main.oak": "package main\n\ninst := import(\"example.com/d94/g\")[count]\n\ncount: type = u16 where value > 5\nrun: (): u32 = inst.probe(u32(40))\n\nmain: (): i32 = i32(u8_trunc_u32(run()))\n\ngives: theorem () { run() == u32(42) }\n",
	}},
	{"an argument under the name of a local of a library function", map[string]string{
		"g/g.oak":  "package g[T]\n\npub probe: (): u32 {\n  count: u32 = 40\n  count + u32(size_of[T]())\n}\n",
		"main.oak": "package main\n\ninst := import(\"example.com/d94/g\")[count]\n\ncount: type = u16 where value > 5\nrun: (): u32 = inst.probe()\n\nmain: (): i32 = i32(u8_trunc_u32(run()))\n\ngives: theorem () { run() == u32(42) }\n",
	}},
	{"an argument under the name of a builtin the library calls", map[string]string{
		"g/g.oak":  "package g[T]\n\npub probe: (len: (u32) -> u32): u32 = u32(size_of[T]()) + len(u32(0))\n",
		"main.oak": "package main\n\ninst := import(\"example.com/d94/g\")[len]\n\nlen: type = u16 where value > 5\nforty: (x: u32): u32 = x + 40\nrun: (): u32 = inst.probe(forty) - 0\n\nmain: (): i32 = i32(u8_trunc_u32(run()))\n\ngives: theorem () { run() == u32(42) }\n",
	}},
}

// TestTheTestingLibraryMeansWhatItMeansBesideAnyRoot holds each of the
// three modules, with its test file read, to what it is without it.
func TestTheTestingLibraryMeansWhatItMeansBesideAnyRoot(t *testing.T) {
	for _, module := range rootNamesBesideATestFile {
		module := module
		t.Run(strings.ReplaceAll(module.name, " ", "_"), func(t *testing.T) {
			files := map[string]string{
				"oak.mod":       rootnames.Manifest,
				"main_test.oak": "package main\n\nimport(testing)\n\nTestGives: (): () {\n  test_check(run() == u32(42), u32(1))\n}\n",
			}
			for name, text := range module.files {
				files[name] = text
			}
			checkRootNamesModule(t, files, true, "", "refused in the library's file where the test file is read (OAK-T1003, OAK-T0000)")
		})
	}
}

// What the root is refused for where its declaration stands alone is
// what it was: the name it gives up is given up for the other texts of
// the program, and the root's own text is read as one file was read.
var rootNamesRefusedAlone = []struct {
	name, source, code string
}{
	{"a record whose field is of its own builtin name", "u32: type = struct { v: u32 }\n\nmain: (): i32 = 42\n", "OAK-T0902"},
	{"a refinement of its own builtin name", "u8: type = u8 where value > 5\n\nmain: (): i32 = 42\n", "OAK-T0902"},
	{"a type declared as its own builtin name", "u8: type = u8\n\nmain: (): i32 = 42\n", "OAK-T0902"},
	{"two declarations under each other's builtin names", "u8: type = struct { v: u16 }\nu16: type = struct { v: u8 }\n\nmain: (): i32 = 42\n", "OAK-T0902"},
	{"a binding under the name the checker's scope holds", "byte: u32 = 7\n\nmain: (): i32 = 42\n", "OAK-T1003"},
	{"a function under a builtin type's name", "u8: (x: u32): u32 = x + 1\n\nmain: (): i32 = 42\n", "OAK-T1003"},
}

// TestTheRootIsRefusedForItsOwnDeclarationAsItWas holds each of them to
// its code, as a module and as a source compiled without the loader.
func TestTheRootIsRefusedForItsOwnDeclarationAsItWas(t *testing.T) {
	for _, refused := range rootNamesRefusedAlone {
		refused := refused
		t.Run(strings.ReplaceAll(refused.name, " ", "_"), func(t *testing.T) {
			checkRootNamesModule(t, map[string]string{"oak.mod": rootnames.Manifest, "main.oak": "package main\n\n" + refused.source}, false, refused.code, "refused with the same code")
			_, err := compiler.New().WithSource("main.oak", refused.source).WithCodegenChecks().SemanticModel().Get()
			if err == nil {
				t.Fatalf("the source alone is accepted, and was refused with %s", refused.code)
			}
			if got := faceCode.FindString(err.Error()); got != refused.code {
				t.Fatalf("the source alone is refused with %s, want %s\n%v", got, refused.code, err)
			}
			// A type declared as itself is refused for the lanes that lay a
			// type out, in their words (compiler/self_named_types.go), and
			// not as a type that holds itself.
			if strings.HasPrefix(refused.name, "a type declared as its own") && !strings.Contains(err.Error(), "is declared as itself") {
				t.Fatalf("refused in other words than it was\n%v", err)
			}
		})
	}
}

// A diagnostic that prints two different types under one spelling says
// which is which (typechecker, spellTypes), and it compares the spellings
// as the program wrote them: a type the root declares under a name it
// gives up stands under an internal spelling, and beside the builtin of
// its name the two were printed alike. The comparison as written holds
// for every name, and so one line is told to a program that declares no
// name the language means: an identifier of a package that is spelled
// like a member of the root stands under a spelling of the compiler's
// too (compiler/modules.go, outOfPackageName), and where its type and
// the root's are printed together the line says that the package's name
// has no declaration. With the comparison on the names the compiler
// holds, the line was "argument 1: expected Cmd, got Cmd".
var rootNamesToldApart = []struct {
	name, source, line string
	// loaded says the program has a package besides the root, a module
	// nested in its file: a source compiled without the loader has none
	// (OAK-M0119), and the program is read as a module alone.
	loaded bool
}{
	{
		name:   "a nested module that writes the root's type without declaring it",
		source: "module m {\n  pub first: (v: Cmd): u8 = v.slot\n}\nCmd: type = struct { slot: u8, on: Bool }\nmain: (): i32 = i32(m.first(Cmd { slot: u8(42), on: true }))\n",
		line:   "argument 1: expected Cmd (Cmd is a type name with no declaration), got Cmd",
		loaded: true,
	},
	{
		name:   "a value of the root's refinement under a builtin type's name where the builtin is expected",
		source: "u8: type = u16 where value < 300\n\ntake: (x: u8): u32 = u32(x)\n\nmain: (): i32 = i32_bits_u32(take(u8(257)))\n",
		line:   "argument 1: expected u8 (type 1 of the 2 spelled this way), got u8 (type 2 of the 2 spelled this way)",
	},
}

// TestTwoTypesUnderOneSpellingAreToldApart holds each program, as a
// module and, where it has no other package, as a source compiled
// without the loader, to its refusal and to the line that tells the two
// types apart.
func TestTwoTypesUnderOneSpellingAreToldApart(t *testing.T) {
	for _, program := range rootNamesToldApart {
		program := program
		t.Run(strings.ReplaceAll(program.name, " ", "_"), func(t *testing.T) {
			dir := t.TempDir()
			for name, text := range map[string]string{"oak.mod": rootnames.Manifest, "main.oak": "package main\n\n" + program.source} {
				if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			forms := map[string]compiler.Compilation{"a module": compiler.New().WithPackageDir(dir)}
			if !program.loaded {
				forms["a source alone"] = compiler.New().WithSource("main.oak", program.source)
			}
			for form, compilation := range forms {
				_, err := compilation.WithCodegenChecks().SemanticModel().Get()
				if err == nil {
					t.Errorf("%s: accepted, and the program passes a value of one type where another of its spelling is expected", form)
					continue
				}
				if !strings.Contains(err.Error(), program.line) {
					t.Errorf("%s: the refusal does not say %q\n%v", form, program.line, err)
				}
			}
		})
	}
}

// A refinement written over the builtin type of its own name is refused
// where it stands (OAK-T0902), and nothing is constructed under the
// name: a call of it is the builtin's conversion, as beside any type
// that is no refinement, and one file is told of the declaration and of
// nothing more. Read as the construction of the refused declaration,
// each call was an undefined name (OAK-T1001), and the predicate of the
// second program lost what one file says of it (OAK-T0602).
var rootNamesOverItself = []struct {
	name, source string
	codes        []string
}{
	{"a call of the name in the predicate and in a function", "u8: type = u8 where value >= u8(1)\n\nkeep: (x: u8): u8 = u8(x)\n\nmain: (): i32 = 42\n", []string{"OAK-T0902"}},
	{"a predicate that is no Bool", "u8: type = u8 where value + u8(1)\n\nmain: (): i32 = 0\n", []string{"OAK-T0902", "OAK-T0602"}},
}

// TestACallBesideARefinementOverItsOwnNameIsTheBuiltins holds each
// program, as a module and as a source compiled without the loader, to
// the codes one file is refused with, each once and no other.
func TestACallBesideARefinementOverItsOwnNameIsTheBuiltins(t *testing.T) {
	for _, program := range rootNamesOverItself {
		program := program
		t.Run(strings.ReplaceAll(program.name, " ", "_"), func(t *testing.T) {
			dir := t.TempDir()
			for name, text := range map[string]string{"oak.mod": rootnames.Manifest, "main.oak": "package main\n\n" + program.source} {
				if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			for form, compilation := range map[string]compiler.Compilation{
				"a module":       compiler.New().WithPackageDir(dir),
				"a source alone": compiler.New().WithSource("main.oak", program.source),
			} {
				_, err := compilation.WithCodegenChecks().SemanticModel().Get()
				var refused *compiler.DiagnosticError
				if !errors.As(err, &refused) {
					t.Fatalf("%s: not refused with diagnostics: %v", form, err)
				}
				var codes []string
				for _, d := range refused.Diagnostics {
					if d.Severity == diagnostic.SeverityError {
						codes = append(codes, d.Code)
					}
				}
				if strings.Join(codes, " ") != strings.Join(program.codes, " ") {
					t.Errorf("%s: refused with %s, and one file is refused with %s\n%v", form, strings.Join(codes, " "), strings.Join(program.codes, " "), err)
				}
			}
		})
	}
}

// A declaration the root gave up stands under a spelling of the
// compiler's (ast.GivenUpName), and no text the compiler hands a user
// holds it: the emitted C and its header, the Lean extraction, the API
// snapshot, the provers' rows, the native lane's report, the words of a
// refusal and every diagnostic of an accepted program, a warning with
// its notes, name the declaration as the program wrote it.
var rootNamesPrinted = []struct {
	name, source string
}{
	{"an exported record", "pub i16: type = struct { v: Bool, w: u32 }\n\npub run: (): u32 {\n  p := i16 { v: true, w: 42 }\n  p.v == true ? p.w | 1\n}\n\ngives: theorem () { run() == 42 }\n\nmain: (): i32 = i32_bits_u32(run())\n"},
	{"an exported refinement and its construction", "pub u8: type = u16 where value < 300\n\npub construct: (n: u16): u16 = u8(n)\n\npub run: (): u32 = construct(257) == 257 ? 42 | 17\n\ngives: theorem () { run() == 42 }\n\nmain: (): i32 = i32_bits_u32(run())\n"},
	{"an exported value", "pub i16: u32 = 7\n\npub run: (): u32 = i16 + 35\n\ngives: theorem () { run() == 42 }\n\nmain: (): i32 = i32_bits_u32(run())\n"},
	{"an exported generic record", "pub u8[T]: type = struct { v: T }\n\npub make: (x: u16): u8[u16] = u8 { v: x }\n\npub run: (): u32 {\n  b := make(42)\n  b.v == 42 ? 42 | 1\n}\n\ngives: theorem () { run() == 42 }\n\nmain: (): i32 = i32_bits_u32(run())\n"},
	{"an exported type that is another type", "pub u8: type = u64\n\npub run: (): u32 {\n  f := u8.u8(42)\n  f ? .u8(w) => (w == 42 ? 42 | 1)\n}\n\ngives: theorem () { run() == 42 }\n\nmain: (): i32 = i32_bits_u32(run())\n"},
	{"an exported sum type", "pub u8: type = Left: u32 | Right: u32\n\nsame: (a: u32): u32 = a == 42 ? 42 | 1\n\npub run: (): u32 {\n  f := u8.Left(42)\n  f ? u8.Left(a) => same(a) | u8.Right(b) => same(b)\n}\n\ngives: theorem () { run() == 42 }\n\nmain: (): i32 = i32_bits_u32(run())\n"},
	{"a refusal of the refinement's construction", "u8: type = u16 where value < 300\n\nbad: (): u16 = u8(true)\n\nmain: (): i32 = 42\n"},
	{"a refusal of a record literal and of a field", "i16: type = struct { v: Bool }\ni64: u32 = 7\n\nbad: (): u32 {\n  p := i16 { w: 1 }\n  i64.missing\n}\n\nmain: (): i32 = 42\n"},
	{"a refusal of a second declaration", "u8: type = struct { v: Bool }\n\npick: (u8: u32): u32 = u8 + 2\n\nmain: (): i32 = i32_bits_u32(pick(40))\n"},
	{"a refinement constructed in the initializer of a binding", "u8: type = u16 where value < 300\n\nstored := u8(257)\n\npub run: (): u32 = stored == 257 ? 42 | 17\n\ngives: theorem () { run() == 42 }\n\nmain: (): i32 = i32_bits_u32(run())\n"},
	{"a refinement under a conversion's name constructed in an initializer", "u8_trunc_u32: type = u32 where value > 5\n\nstored := u8_trunc_u32(7)\n\npub run: (): u32 = stored == 7 ? 42 | 17\n\ngives: theorem () { run() == 42 }\n\nmain: (): i32 = i32_bits_u32(run())\n"},
	{"a value under a float type's name read by a function", "f32: u32 = 40\n\nseed: u32 = f32 + 1\n\npub run: (): u32 = f32 + seed - 39\n\ngives: theorem () { run() == 42 }\n\nmain: (): i32 = i32_bits_u32(run())\n"},
	{"an argument of a generic record in an exported signature", "pub len: type = struct { v: u32 }\n\npub Pair[T]: type = struct { a: T, b: T }\n\npub mk: (x: u32): Pair[len] = Pair { a: len { v: x }, b: len { v: x + 1 } }\n\npub run: (): u32 {\n  p := mk(41)\n  p.b.v\n}\n\ngives: theorem () { run() == 42 }\n\nmain: (): i32 = i32_bits_u32(run())\n"},
	{"a derived equality and a method", "len: type = struct { v: u32 }\n\nalike: (a: len, b: len): Bool = derive.equal\n\npub assert: type = | A | B: u32\n\nfn (s: assert) held() -> u32 = u32(42)\n\npub run: (): u32 {\n  p := len { v: 42 }\n  s: assert = .A\n  alike(p, p) ? s.held() | 1\n}\n\ngives: theorem () { run() == 42 }\n\nmain: (): i32 = i32_bits_u32(run())\n"},
	{"an instance at the root's refinement and at the builtin type", "u8: type = u16 where value < 300\n\nBox[T]: type = struct { held: T }\n\nwrap[T]: (x: T): Box[T] = Box { held: x }\n\npub run: (): u32 {\n  a: Box[u8] = Box { held: 200 }\n  b := wrap(u8(257))\n  (u16(b.held) == 257 && a.held == 200) ? 42 | 1\n}\n\ngives: theorem () { run() == 42 }\n\nmain: (): i32 = i32_bits_u32(run())\n"},
}

// rootNamesWarned are programs the compiler accepts with a warning that
// names what a generator made for a declaration the root gave up, each
// with the line it is told. The text a generator gives the syntax it
// makes ("the JSON reader of len") is put into a message in place of the
// generated function's name after the message was spelled, and the
// warning of the reader's loop said "loop in the JSON reader of
// 0own_len" (compiler/generated.go, generatedFor).
var rootNamesWarned = []struct {
	name, source, warned string
}{
	{"a JSON reader of a record", "import(std)\n\nlen: type = struct { v: Bool }\n\nread: (src: []u8): Result[len, JsonDecodeError] = decode[len, Json](src)\n\npub run: (): u32 = 42\n\ngives: theorem () { run() == 42 }\n\nmain: (): i32 = i32_bits_u32(run())\n", "loop in the JSON reader of len has no statically evident bound"},
	{"a JSON reader of a record under a layout query's name", "import(std)\n\nsize_of: type = struct { v: Bool }\n\nread: (src: []u8): Result[size_of, JsonDecodeError] = decode[size_of, Json](src)\n\npub run: (): u32 = 42\n\ngives: theorem () { run() == 42 }\n\nmain: (): i32 = i32_bits_u32(run())\n", "loop in the JSON reader of size_of has no statically evident bound"},
}

// TestAnAcceptedProgramIsWarnedInTheWordsItWrote holds each of them, as a
// module and as a source compiled without the loader, to its line, and
// every diagnostic of it to the names the program wrote. It asks the
// front end alone: the programs import the standard library, and the
// lanes of TestAGivenUpNameIsPrintedAsTheProgramWroteIt would each read
// the whole of it.
func TestAnAcceptedProgramIsWarnedInTheWordsItWrote(t *testing.T) {
	internal := ast.GivenUpName("")
	for _, program := range rootNamesWarned {
		program := program
		t.Run(strings.ReplaceAll(program.name, " ", "_"), func(t *testing.T) {
			dir := t.TempDir()
			for name, text := range map[string]string{"oak.mod": rootnames.Manifest, "main.oak": "package main\n\n" + program.source} {
				if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			for form, compilation := range map[string]compiler.Compilation{
				"a module":       compiler.New().WithPackageDir(dir),
				"a source alone": compiler.New().WithSource("main.oak", program.source),
			} {
				model, err := compilation.WithCodegenChecks().SemanticModel().Get()
				if err != nil {
					t.Fatalf("%s: refused, and the program is one the compiler accepts\n%v", form, err)
				}
				warned := false
				for _, d := range model.Diagnostics {
					text := d.Code + ": " + d.PlainText() + "\n" + d.Message
					if at := strings.Index(text, internal); at >= 0 {
						from, to := max(at-60, 0), min(at+60, len(text))
						t.Errorf("%s: the internal spelling %s is printed: ...%s...", form, internal, strings.Join(strings.Fields(text[from:to]), " "))
					}
					warned = warned || strings.Contains(d.PlainText(), program.warned)
				}
				if !warned {
					t.Errorf("%s: the program is not told %q", form, program.warned)
				}
			}
		})
	}
}

// TestAGivenUpNameIsPrintedAsTheProgramWroteIt holds each program, as a
// module and as a source compiled without the loader, to that.
func TestAGivenUpNameIsPrintedAsTheProgramWroteIt(t *testing.T) {
	internal := ast.GivenUpName("")
	for _, program := range rootNamesPrinted {
		program := program
		t.Run(strings.ReplaceAll(program.name, " ", "_"), func(t *testing.T) {
			dir := t.TempDir()
			for name, text := range map[string]string{"oak.mod": rootnames.Manifest, "main.oak": "package main\n\n" + program.source} {
				if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			forms := map[string]func() compiler.Compilation{
				"a module":       func() compiler.Compilation { return compiler.New().WithPackageDir(dir) },
				"a source alone": func() compiler.Compilation { return compiler.New().WithSource("main.oak", program.source) },
			}
			for form, compilation := range forms {
				holds := func(what, text string) {
					t.Helper()
					if at := strings.Index(text, internal); at >= 0 {
						from, to := max(at-60, 0), min(at+60, len(text))
						t.Errorf("%s, %s: the internal spelling %s is printed: ...%s...", form, what, internal, strings.Join(strings.Fields(text[from:to]), " "))
					}
				}
				said := func(what string, err error) {
					t.Helper()
					var refused *compiler.DiagnosticError
					if errors.As(err, &refused) {
						for _, d := range refused.Diagnostics {
							holds(what, d.Code+": "+d.PlainText())
						}
					}
					holds(what, err.Error())
				}
				var native []string
				model, err := compilation().WithCodegenChecks().WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
					native = append(native, d.Message)
				}).SemanticModel().Get()
				holds("what the compilation says, the native lane's report in it", strings.Join(native, "\n"))
				if err != nil {
					said("the refusal", err)
					continue
				}
				if model == nil {
					t.Fatalf("%s: no model and no error", form)
				}
				// Every diagnostic of the accepted program, a warning
				// with its notes: what the model keeps, where the sink
				// above reads what passes the gate.
				for _, d := range model.Diagnostics {
					holds("a diagnostic of the accepted program", d.Code+": "+d.PlainText()+"\n"+d.Message)
				}
				// What the language server, a layout note and a report ask
				// the checker for: the spelling of a declared type's name.
				for _, stmt := range model.Tree.Root.Statements {
					if declared, isType := stmt.(*ast.ADTType); isType && declared.Name != nil {
						holds("the checker's spelling of a declared type", model.TypeChecker.SourceSpellingOfName(declared.Name.Value))
					}
				}
				for what, emit := range map[string]func() (string, error){
					"the emitted C":       func() (string, error) { return compilation().WithCodegenChecks().EmitC().Get() },
					"the header":          func() (string, error) { return compilation().WithCodegenChecks().EmitHeader().Get() },
					"the Lean extraction": func() (string, error) { return compilation().WithCodegenChecks().EmitLean("Probe").Get() },
					"the API snapshot": func() (string, error) {
						snapshot, err := compilation().APISnapshot("0.1.0").Get()
						if err != nil {
							return "", err
						}
						text, err := json.Marshal(snapshot)
						return string(text), err
					},
					// The Wasm lane's refusals are its own words, printed as
					// they stand: a module it takes says nothing here.
					"the Wasm lane's refusal": func() (string, error) {
						_, err := compilation().EmitWasm().Get()
						return "", err
					},
					"the decider's rows": func() (string, error) {
						proved, err := compilation().WithSyntaxRewrite(prove.Obligations).Check().Get()
						if err != nil {
							return "", err
						}
						results, err := prove.Theorems(proved, prove.DefaultCases)
						if err != nil {
							return "", err
						}
						text, err := json.Marshal(results)
						return string(text), err
					},
				} {
					text, err := emit()
					if err != nil {
						said(what, err)
						continue
					}
					holds(what, text)
				}
			}
		})
	}
}

// The extraction for the proof assistant keeps a program's records
// under the names the tree has, and finds one by the spelling a type of
// the extraction has for it where a field of a local is assigned, where
// a field of a parameter is, and where the zero value of a local is
// made. A record the root declares under a name it gives up stands
// under an internal spelling (ast.GivenUpName), and was "len is not an
// extracted record" there, where the same program is extracted. %N is
// the record's name.
var rootNamesExtracted = []struct {
	name, source string
}{
	{"a field of a local declared without a value is assigned", "%N: type = struct { a: [4]u8, b: [4]u8 }\n\nminus: (k: i32): i32 = k - 2\n\npub run: (): u32 {\n  p: %N\n  i: i32 = minus(3)\n  i < 4 ? { p.b[i] = 42 } | {}\n  u32(p.b[1])\n}\n\nmain: (): i32 = i32_bits_u32(run())\n"},
	{"a field of a parameter is assigned in a loop", "%N: type = struct {\n  a: u64\n  tag: u8\n}\n\nbump: (w: %N, k: u64, n: u32) -> %N {\n  i: u32 = u32(0)\n  while i < n {\n    w.a = w.a + k\n    w.tag = w.tag + u8(1)\n    i = i + u32(1)\n  }\n  w\n}\n\npub run: (): u32 {\n  w: %N = bump(%N { a: u64(1), tag: u8(39) }, u64(10), u32(3))\n  u32(w.tag)\n}\n\nmain: (): i32 = i32_bits_u32(run())\n"},
	{"a field of an element of a span is assigned", "%N: type = struct { a: u8, b: u32 }\n\npub run: (): u32 {\n  storage: [2]%N\n  s: [*]%N = span(&storage)\n  s[1] = %N { a: 9, b: 9 }\n  s[1].a = u8(1)\n  s[1].b = u32(41)\n  y: %N = s[1]\n  u32(y.a) + y.b\n}\n\nmain: (): i32 = i32_bits_u32(run())\n"},
}

// TestARecordTheRootGaveUpIsExtractedAsItWas holds each program under
// the name of a builtin that is called and under a layout query's to the
// same program under a name of its own: where the one is extracted the
// other is, with no internal spelling in the text.
func TestARecordTheRootGaveUpIsExtractedAsItWas(t *testing.T) {
	internal := ast.GivenUpName("")
	for _, program := range rootNamesExtracted {
		program := program
		t.Run(strings.ReplaceAll(program.name, " ", "_"), func(t *testing.T) {
			extract := func(name string) (string, error) {
				return compiler.New().WithSource("main.oak", strings.ReplaceAll(program.source, "%N", name)).WithCodegenChecks().EmitLean("Probe").Get()
			}
			if _, err := extract(rootnames.OwnName); err != nil {
				t.Fatalf("under a name of its own the program is not extracted, and the face holds nothing\n%v", err)
			}
			for _, name := range []string{"len", "size_of", "assert"} {
				text, err := extract(name)
				if err != nil {
					t.Errorf("under %s the program is not extracted: %v", name, err)
					continue
				}
				if strings.Contains(text, internal) {
					t.Errorf("under %s the extraction holds the internal spelling %s", name, internal)
				}
				if !strings.Contains(text, "structure "+name) {
					t.Errorf("under %s the extraction declares no structure of the name", name)
				}
			}
		})
	}
}

// The root's declaration under a builtin's name and its own text that
// means it may stand in different files of the root: the name is given
// up for the package, and each file is read as one file is.
var rootNamesAcrossFiles = []struct {
	name          string
	declares, use string
}{
	{"a record declared in another file", "u8: type = struct { v: Bool, w: u32 }\n", "run: (): u32 {\n  p := u8 { v: true, w: 42 }\n  p.v == true ? p.w | 1\n}\n"},
	{"a refinement declared in another file", "u8: type = u16 where value < 300\n", "keep: (x: u8): u8 = x\nrun: (): u32 = u8(257) == 257 && keep(7) == 7 ? 42 | 17\n"},
	{"a value declared in another file", "i16: u32 = 7\n", "run: (): u32 = i16 + 35 + size_of[i16]() - 2\n"},
	{"a type that is another type declared in another file", "u8: type = u64\n", "run: (): u32 {\n  f := u8.u8(42)\n  f ? .u8(w) => (w == 42 ? 42 | 1)\n}\n"},
}

// TestARootOfSeveralFilesGivesANameUpInEachOfThem holds each to its
// value and to its theorem.
func TestARootOfSeveralFilesGivesANameUpInEachOfThem(t *testing.T) {
	for _, module := range rootNamesAcrossFiles {
		module := module
		t.Run(strings.ReplaceAll(module.name, " ", "_"), func(t *testing.T) {
			checkRootNamesModule(t, map[string]string{
				"oak.mod":      rootnames.Manifest,
				"declared.oak": "package main\n\n" + module.declares,
				"main.oak":     "package main\n\n" + module.use + "\ngives: theorem () { run() == 42 }\n\nmain: (): i32 = i32_bits_u32(run())\n",
			}, false, "", "accepted, 42")
		})
	}
}

// The names the compiler makes from the name of a declaration: the symbol
// of an instance of a generic type or function, a derived helper's, a
// codec's, a method's, the path of an instance of a generic package. A
// declaration the root gave up stands under an internal spelling, and a
// name made from that spelling went into the emitted C, the header and
// the Lean extraction as it stood, `oak_Pair_0own_len` where the same
// program had `oak_Pair_len`; and an instance beside a declaration under
// its customary spelling was not given the generated one. Each is a row
// of the part composed-name of internal/rootnames, whose Emits are the
// names the program's own name gives.
var rootNamesMade = []struct {
	name, row, was string
}{
	{"an instance of a generic record at a record under len", "composed-name/len/struct/the-root-itself/an-argument-of-a-generic-record", "accepted, 42, as oak_Pair_0own_len"},
	{"an instance of a generic sum type at a refinement under len", "composed-name/len/refinement-above/the-root-itself/an-argument-of-a-generic-sum", "accepted, 42, as oak_Opt_0own_len"},
	{"an instance of a generic function at a record under assert", "composed-name/assert/struct/the-root-itself/an-argument-of-a-generic-function", "accepted, 42, as oak_same_0own_assert"},
	{"an array of a record under len as an argument", "composed-name/len/struct/the-root-itself/in-an-array-that-is-an-argument", "accepted, 42, as oak_Box_arr_0own_len_2"},
	{"an instance of a generic package at a record under len", "composed-name/len/struct/the-root-itself/the-argument-of-a-generic-package", "accepted, 42, with 0own_ in the symbol of every member of the instance"},
	{"a derived equality of a record under a conversion's name", "composed-name/u8_trunc_u32/struct/the-root-itself/under-a-derived-equality", "accepted, 42, as oak___derive_equal_0own_u8_trunc_u32"},
	{"a derived order of a record under len", "composed-name/len/struct/the-root-itself/under-a-derived-order", "accepted, 42, as oak___derive_compare_0own_len"},
	{"the JSON codec of a record under len", "composed-name/len/struct/the-root-itself/under-the-json-codec", "accepted, 42, as oak___oak_json_decode_0own_len"},
	{"a method of a sum type under len", "composed-name/len/sum/the-root-itself/the-receiver-of-a-method", "OAK-C0304 once the root's declaration stood under an internal name"},
	{"a generic record under u8 beside a declaration of its instance's spelling", "composed-name/u8/generic-record/the-root-itself/beside-a-declaration-of-its-instances-spelling", "accepted, 42, the instance named by the C backend's own rule for a symbol that is taken"},
	{"an instance at a refinement under u8", "composed-name/u8/refinement-above/the-root-itself/an-inferred-argument-of-a-generic", "OAK-T1101 where the root's declaration stood under its own name"},
	{"an instance at a record under i64 beside the instance at the builtin type", "composed-name/i64/struct/the-root-itself/an-inferred-argument-beside-the-builtin-types", "OAK-T1101 where the root's declaration stood under its own name"},
}

// TestANameMadeOfAGivenUpNameIsTheProgramsOwn holds each to its value and
// its theorem, its emitted C to the names the program's own name gives,
// and its header and its Lean extraction to holding no internal spelling
// (docs/spec/83-modules.md section 3.4).
func TestANameMadeOfAGivenUpNameIsTheProgramsOwn(t *testing.T) {
	rows := map[string]rootnames.Row{}
	for _, row := range rootnames.Rows() {
		rows[row.Label()] = row
	}
	internal := ast.GivenUpName("")
	for _, made := range rootNamesMade {
		made := made
		t.Run(strings.ReplaceAll(made.name, " ", "_"), func(t *testing.T) {
			row, listed := rows[made.row]
			if !listed {
				t.Fatalf("the table has no row %s", made.row)
			}
			if len(row.Emits) == 0 {
				t.Fatalf("the row %s names nothing its C holds", made.row)
			}
			checkRootNamesModule(t, row.Files, false, "", made.was)
			dir := t.TempDir()
			for name, text := range row.Files {
				file := filepath.Join(dir, filepath.FromSlash(name))
				if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			module := func() compiler.Compilation { return compiler.New().WithPackageDir(dir).WithCodegenChecks() }
			c, err := module().EmitC().Get()
			if err != nil {
				t.Fatal(err)
			}
			for _, name := range row.Emits {
				if !strings.Contains(c, name) {
					t.Errorf("the emitted C does not hold %s (before: %s)", strings.TrimSpace(name), made.was)
				}
			}
			texts := map[string]string{"the emitted C": c}
			if header, err := module().EmitHeader().Get(); err == nil {
				texts["the header"] = header
			}
			if lean, err := module().EmitLean("Probe").Get(); err == nil {
				texts["the Lean extraction"] = lean
			}
			for what, text := range texts {
				if at := strings.Index(text, internal); at >= 0 {
					from, to := max(at-60, 0), min(at+60, len(text))
					t.Errorf("%s holds the internal spelling %s: ...%s...", what, internal, strings.Join(strings.Fields(text[from:to]), " "))
				}
			}
		})
	}
	if len(rootNamesMade) < 12 {
		t.Fatalf("%d faces: the list lost some", len(rootNamesMade))
	}
}

// An index expression spelled like a layout query or a reinterpreting
// cast, in the root's own text (docs/spec/83-modules.md section 3.4). A
// query and a cast are calls: the name before the bracket of the call is
// the language's whatever the root declares under it, and without a call
// the same spelling is the subscript of a value or the application of a
// type. Beside a generic refinement of the root under a cast's name, the
// checker reads the bracket of a called `view_as[...]` as it reads every
// application of a generic refinement (typechecker/refinement_templates.go):
// integer literals are the refinement's instance, a name is left to the
// cast, and any other expression is refused as an argument of the
// refinement and then read as the cast, two lines. The accepted faces
// are written with `view_as`: the interpreter, which gives a face its
// value, does not run `span_as`.
var rootNamesBeforeABracket = []struct {
	name, source string
	// refused are parts of the lines the program is refused with, in
	// their order; none where it is accepted and gives 42. was is what
	// the first form of the root's reading made of it.
	refused []string
	was     string
}{
	{"a value under a query's name subscripted by a binding under a builtin type's name",
		"size_of: [3]u32 = [40, 42, 1]\nu8: u32 = 1\n\npub run: (): u32 = size_of[u8]\n", nil,
		"OAK-T1001, undefined variable: u8"},
	{"the same beside the query of the builtin type",
		"size_of: [3]u32 = [40, 42, 1]\nu8: u32 = 1\n\npub run: (): u32 = size_of[u8]() == 1 ? size_of[u8] | 7\n", nil,
		"OAK-T1001, undefined variable: u8"},
	{"a value under a cast's name subscripted by a binding under a builtin type's name",
		"view_as: [3]u32 = [40, 42, 1]\nu16: u32 = 1\n\npub run: (): u32 = view_as[u16]\n", nil,
		"OAK-T1001, undefined variable: u16"},
	{"a value under a query's name subscripted by a record under a builtin type's name",
		"size_of: [3]u32 = [40, 42, 1]\nu8: type = struct { v: Bool }\n\npub run: (): u32 = size_of[u8]\n",
		[]string{"OAK-T1001", "u8 is a type, and its name stands where a value is evaluated"},
		"OAK-T1001 in other words, undefined variable: u8"},
	{"the cast beside a record under its name",
		"Pt: type = struct { a: u16, b: u16 }\nview_as: type = struct { v: Bool }\n\npub run: (): u32 {\n  cache: [2]Pt = [Pt { a: 7, b: 7 }, Pt { a: 7, b: 7 }]\n  flat: []u16 = view_as[u16](view(&cache))\n  p := view_as { v: true }\n  (flat[3] == 7 && p.v) ? 42 | 1\n}\n", nil,
		"OAK-T1001, view_as is a type, and its name stands where a value is evaluated"},
	{"the cast beside a refinement under its name and the refinement's construction",
		"Pt: type = struct { a: u16, b: u16 }\nview_as: type = u32 where value < 50\n\npub run: (): u32 {\n  cache: [2]Pt = [Pt { a: 7, b: 7 }, Pt { a: 7, b: 7 }]\n  flat: []u16 = view_as[u16](view(&cache))\n  x := view_as(42)\n  flat[3] == 7 ? u32(x) | 1\n}\n", nil,
		"OAK-T1001, view_as is a type, and its name stands where a value is evaluated"},
	{"the cast beside a generic sum type under its name",
		"Pt: type = struct { a: u16, b: u16 }\nview_as[T]: type = Some: T | None\n\npick: (x: u32): view_as[u32] = x > 5 ? .Some(x) | .None\n\npub run: (): u32 {\n  cache: [2]Pt = [Pt { a: 7, b: 7 }, Pt { a: 7, b: 7 }]\n  flat: []u16 = view_as[u16](view(&cache))\n  flat[3] == 7 ? (pick(42) ? .Some(n) => n | .None => 1) | 1\n}\n", nil,
		"OAK-T1001, undefined variable: view_as"},
	{"a generic refinement under a cast's name constructed by its application",
		"view_as[K: u32]: type = u32 where value < K\n\npub run: (): u32 {\n  x: view_as[50] = view_as[50](42)\n  u32(x)\n}\n", nil,
		"accepted, 42; refused as a cast (OAK-T0000) where the callee was kept for the cast by the reader alone"},
	{"the cast beside a generic refinement under its name that is constructed",
		"Pt: type = struct { a: u16, b: u16 }\nview_as[K: u32]: type = u32 where value < K\n\npub run: (): u32 {\n  cache: [2]Pt = [Pt { a: 7, b: 7 }, Pt { a: 7, b: 7 }]\n  flat: []u16 = view_as[u16](view(&cache))\n  x := view_as[50](42)\n  flat[3] == 7 ? u32(x) | 1\n}\n", nil,
		"OAK-T1001, undefined variable: view_as"},
	{"a generic refinement under a cast's name applied to a constant expression",
		"view_as[K: u32]: type = u32 where value < K\n\npub run: (): u32 {\n  x := view_as[25 + 25](42)\n  u32(x)\n}\n",
		[]string{"OAK-T0602", "refinement view_as: argument (25 + 25) for K must be an integer literal", "OAK-T0000", "view_as: the target is a fixed-width integer or floating-point type, got (25 + 25)"},
		"OAK-T0602, and then OAK-T1001 undefined variable: view_as, where the tip reads the cast"},
	{"a generic refinement under a cast's name applied to a named constant",
		"LIMIT: u32 = 50\nspan_as[K: u32]: type = u32 where value < K\n\npub run: (): u32 {\n  x := span_as[LIMIT](42)\n  u32(x)\n}\n",
		[]string{"OAK-T1002", "LIMIT is no type", "OAK-T0000", "span_as requires a view or span of records"},
		"OAK-T1001, undefined variable: span_as, where the tip reads the cast"},
}

// TestTheNameBeforeACallsBracketIsReadAsOneFileReadsIt holds each of them,
// as a module and as a source compiled without the loader, to its value
// and its theorem, or to the lines of its refusal in their order.
func TestTheNameBeforeACallsBracketIsReadAsOneFileReadsIt(t *testing.T) {
	for _, face := range rootNamesBeforeABracket {
		face := face
		t.Run(strings.ReplaceAll(face.name, " ", "_"), func(t *testing.T) {
			holdRootNamesFace(t, face.source, face.refused, face.was)
		})
	}
	if len(rootNamesBeforeABracket) < 11 {
		t.Fatalf("%d faces: the list lost some", len(rootNamesBeforeABracket))
	}
}

// holdRootNamesFace holds the text of a root that declares `run`, as a
// module and as a source compiled without the loader, to its value 42 and
// its theorem, or where refused holds parts, to the lines of its refusal
// in their order. was is what the root's reading made of it before.
func holdRootNamesFace(t *testing.T, text string, refused []string, was string) {
	t.Helper()
	source := text + "\ngives: theorem () { run() == 42 }\n\nmain: (): i32 = i32_bits_u32(run())\n"
	_, alone := compiler.New().WithSource("main.oak", source).WithCodegenChecks().SemanticModel().Get()
	if len(refused) == 0 {
		checkRootNamesModule(t, map[string]string{"oak.mod": rootnames.Manifest, "main.oak": "package main\n\n" + source}, false, "", was)
		if alone != nil {
			t.Fatalf("the source alone is refused (before: %s)\n%v", was, alone)
		}
		return
	}
	dir := t.TempDir()
	for name, text := range map[string]string{"oak.mod": rootnames.Manifest, "main.oak": "package main\n\n" + source} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	_, module := compiler.New().WithPackageDir(dir).WithCodegenChecks().SemanticModel().Get()
	for what, err := range map[string]error{"the module": module, "the source alone": alone} {
		if err == nil {
			t.Fatalf("%s is accepted, and one file refuses it with %s (before: %s)", what, refused[0], was)
		}
		rest := err.Error()
		for _, part := range refused {
			at := strings.Index(rest, part)
			if at < 0 {
				t.Fatalf("%s is refused without %q, or with it out of its order (before: %s)\n%v", what, part, was, err)
			}
			rest = rest[at+len(part):]
		}
	}
}

// An identifier of the root's own text that is no name in scope
// (compiler/unscoped_names.go) is read off the syntax and looked up by no
// stage: the field an offset_of query names, and the names a protocol
// gives its own vocabulary. Beside a declaration of the root that stands
// under an internal name, one that gave its name up or a function under a
// builtin's name, the walks that rewrite the identifiers that mean the
// declaration renamed the label with them, and one file was refused. The
// custody state of an owned buffer is the other way about: the checker
// looks it up among the declarations and refuses a state that names one,
// and read as a builtin type written alone it missed the root's.
var rootNamesLabels = []struct {
	name, source string
	// refused are parts of the lines the program is refused with, in
	// their order; none where it is accepted and gives 42. was is what
	// the root's reading made of it before.
	refused []string
	was     string
}{
	{"the field an offset query names beside a binding under a builtin type's name",
		"u8: u32 = 7\nRec: type = struct { a: u32, u8: u32 }\n\npub run: (): u32 = offset_of[Rec](u8) == 4 ? 42 | 1\n", nil,
		"OAK-T0000, offset_of: Rec has no field u8"},
	{"the same field read and written beside a record under a called builtin's name",
		"len: type = struct { v: Bool }\nRec: type = struct { a: u32, len: u32 }\n\npub run: (): u32 {\n  r := Rec { a: 1, len: 37 }\n  p := len { v: true }\n  p.v ? r.len + r.a + offset_of[Rec](len) | 1\n}\n", nil,
		"OAK-T0000, offset_of: Rec has no field len"},
	{"the field beside a function of the root under a builtin's name",
		"len: (x: u32): u32 = x + 1\nRec: type = struct { a: u32, len: u32 }\n\npub run: (): u32 = len(37) + offset_of[Rec](len)\n", nil,
		"OAK-T0000, offset_of: Rec has no field len, before this change too"},
	{"the field beside a function under a layout query's name",
		"size_of: (x: u32): u32 = x + 1\nRec: type = struct { a: u32, size_of: u32 }\n\npub run: (): u32 = size_of(37) + offset_of[Rec](size_of)\n", nil,
		"OAK-T0000, offset_of: Rec has no field size_of, before this change too"},
	{"the field beside a parameter that holds a function",
		"Rec: type = struct { a: u32, len: u32 }\ntwice: (x: u32): u32 = x + 2\napply: (len: (u32) -> u32, x: u32): u32 = len(x) + offset_of[Rec](len)\n\npub run: (): u32 = apply(twice, 36)\n", nil,
		"OAK-T0000, offset_of: Rec has no field len, before this change too"},
	{"the field beside a function declared in a body",
		"Rec: type = struct { a: u32, len: u32 }\n\npub run: (): u32 {\n  len: (x: u32): u32 = x + 2\n  len(36) + offset_of[Rec](len)\n}\n", nil,
		"OAK-T0000, offset_of: Rec has no field len, before this change too"},
	{"the argument of an element called after two brackets is a value",
		"inc: (x: u32): u32 = x + 35\nu8: u32 = 7\n\npub run: (): u32 {\n  offset_of: [1][1](u32) -> u32 = [[inc]]\n  offset_of[0][0](u8)\n}\n", nil,
		"accepted, 42; refused where the field is told after any number of brackets"},
	{"a protocol's transition and its fairness step beside a binding under a builtin type's name",
		"u8: u32 = 7\nGate: protocol = {\n  data { level: u16 }\n  init { level: u16(9) }\n  initial Idle\n  u8(to: u16): Idle -> Idle then { data.level = to }\n  fair u8\n}\n\npub run: (): u32 {\n  store: [1]GateData\n  data: [*]GateData = span(&store)\n  data[0] = gate_initial_data()\n  s: GateState = gate_initial()\n  s = gate_next(s, data, .U8(u16(35)))\n  u32(data[0].level) + u8\n}\n", nil,
		"OAK-T1401, variant U8 not found in ADT GateStep"},
	{"a protocol's transition beside a function of the root under a builtin's name",
		"len: (x: u32): u32 = x + 1\nGate: protocol = {\n  data { level: u16 }\n  init { level: u16(9) }\n  initial Idle\n  len(to: u16): Idle -> Idle then { data.level = to }\n}\n\npub run: (): u32 {\n  store: [1]GateData\n  data: [*]GateData = span(&store)\n  data[0] = gate_initial_data()\n  s: GateState = gate_initial()\n  s = gate_next(s, data, .Len(u16(41)))\n  len(u32(data[0].level))\n}\n", nil,
		"OAK-T1401, variant Len not found in ADT GateStep, before this change too"},
	{"a protocol's state and a liveness property of it beside a binding under Bool",
		"Bool: u32 = 7\nGate: protocol = {\n  data { level: u8 }\n  init { level: u8(9) }\n  initial Bool\n  set(to: u8): Bool -> Bool then { data.level = to }\n  eventually Bool\n}\n\npub run: (): u32 {\n  store: [1]GateData\n  data: [*]GateData = span(&store)\n  data[0] = gate_initial_data()\n  s: GateState = gate_initial()\n  s = gate_next(s, data, .Set(u8(35)))\n  u32(data[0].level) + Bool\n}\n", nil,
		"OAK-M0301, state Bool: states are spelled like variants, with an initial capital"},
	{"the custody state of a buffer names the root's record under a builtin type's name",
		"u8: type = struct { v: Bool }\nsubmit: (b: Buffer[f32, Host]): Buffer[f32, u8] = c.extern(\"mlrt_submit\")\ncomplete: (b: Buffer[f32, u8]): Buffer[f32, Host] = c.extern(\"mlrt_complete\")\n\npub run: (): u32 = 42\n",
		[]string{"OAK-T0000", "Buffer[T, u8]: the custody state names a state, not the declared type u8"},
		"accepted, 42"},
	{"the name of a record after a dot and itself, called",
		"len: type = struct { v: Bool }\n\npub run: (): u32 {\n  f := len.len(42)\n  42\n}\n",
		[]string{"OAK-T1002", "ADT type len not found"},
		"OAK-T1001, undefined variable: len"},
	// Open, and held as it is: a local whose type the checker infers to
	// be a function's takes its internal name from the checker, which
	// renames the local's scope itself (typechecker/called_binders.go,
	// ast.RenameUses) and knows no label there. The field is refused in
	// false words, as it was before this change; under a name of the
	// program's own the same text gives 42. A repair of that walk turns
	// the first of these two into the second.
	{"open: the field after an inferred local that holds a function under a builtin's name",
		"Rec: type = struct { a: u32, len: u32 }\ntwice: (x: u32): u32 = x + 2\n\npub run: (): u32 {\n  len := twice\n  len(36) + offset_of[Rec](len)\n}\n",
		[]string{"OAK-T0000", "offset_of: Rec has no field len"},
		"the same, before this change too"},
	{"the field after an inferred local that holds a function under a name of its own",
		"Rec: type = struct { a: u32, held: u32 }\ntwice: (x: u32): u32 = x + 2\n\npub run: (): u32 {\n  held := twice\n  held(36) + offset_of[Rec](held)\n}\n", nil,
		"accepted, 42"},
	{"the custody state of a buffer beside a sum type under a builtin type's name",
		"u8: type = Left: u32 | Right: u32\nsubmit: (b: Buffer[f32, Host]): Buffer[f32, u8] = c.extern(\"mlrt_submit\")\ncomplete: (b: Buffer[f32, u8]): Buffer[f32, Host] = c.extern(\"mlrt_complete\")\n\npub run: (): u32 = 42\n", nil,
		"accepted, 42, and the same now"},
}

// TestALabelOfTheRootsTextKeepsItsSpelling holds each of them, as a module
// and as a source compiled without the loader, to its value and its
// theorem, or to the lines of its refusal in their order.
func TestALabelOfTheRootsTextKeepsItsSpelling(t *testing.T) {
	for _, face := range rootNamesLabels {
		face := face
		t.Run(strings.ReplaceAll(face.name, " ", "_"), func(t *testing.T) {
			holdRootNamesFace(t, face.source, face.refused, face.was)
		})
	}
	if len(rootNamesLabels) < 15 {
		t.Fatalf("%d faces: the list lost some", len(rootNamesLabels))
	}
}

// Inside the declaration that has it, the name of a type parameter is the
// parameter in every use (docs/spec/20-types.md section 11.0b), and an
// instance replaces each with the parameter's argument. Beside a
// declaration of the root under the name, the root's reading took the
// uses that are no type position one by one: a callee kept the builtin's
// spelling beside a parameter that took the root's, and the name of a
// record literal, of a variant's type and a value took the root's beside
// a parameter that kept the builtin type's. An instance then read another
// program than one file reads.
var rootNamesParameters = []struct {
	name, source string
	refused      []string
	was          string
}{
	{"the callee of a type parameter's spelling is replaced with the argument",
		"len: type = struct { v: Bool }\ng[len]: (x: len): u32 {\n  xs: [3]u32 = [40, 1, 1]\n  len(xs) + 39\n}\n\npub run: (): u32 = g[u16](7)\n",
		[]string{"OAK-T0000", "primitive constructor u16 requires a primitive integer argument"},
		"accepted, 42: the callee stayed the builtin's"},
	{"a call of a type parameter's name converts to the argument",
		"len: type = struct { v: Bool }\ng[len]: (x: u32): u32 {\n  y := len(x)\n  u32(y) + 35\n}\n\npub run: (): u32 = g[u32](7)\n", nil,
		"OAK-T0000: the builtin's call of a number"},
	{"a call of a type parameter spelled Bool converts to the argument",
		"Bool: type = Left: u32 | Right: u32\ng[Bool]: (x: u32): u32 {\n  y := Bool(x)\n  u32(y) + 35\n}\n\npub run: (): u32 = g[u32](7)\n", nil,
		"OAK-T1001: the callee named the root's sum type"},
	{"a value of a type parameter's spelling is the parameter",
		"u8: u32 = 7\ng[u8]: (x: u32): u32 = u8 + 35\n\npub run: (): u32 = g[u32](7)\n",
		[]string{"OAK-T1001", "undefined variable: u32"},
		"accepted, 42: the value read the root's binding"},
	{"the name of a record literal of a type parameter's spelling is the parameter",
		"u8: type = struct { v: Bool }\ng[u8]: (x: u32): u32 {\n  p := u8 { v: true }\n  42\n}\n\npub run: (): u32 = g[u32](7)\n",
		[]string{"OAK-T1002", "type u32 not found"},
		"accepted, 42: the literal made the root's record"},
	{"a record applied to a type parameter spelled like the root's type, in a payload",
		"len: type = struct { v: Bool }\nBox[T]: type = struct { held: T }\nPlain[len, B]: type = Hold: Box[len] | Other: B\n\npub run: (): u32 = 42\n",
		[]string{"OAK-T1003", "type parameter len cannot be told from the type len that the program declares where the record Box is applied to it"},
		"the same"},
	{"a function of its own type parameter beside the root's type of the name",
		"len: type = struct { v: Bool }\nfirst[len]: (v: len): len = v\n\npub run: (): u32 {\n  p := len { v: true }\n  p.v ? first(u32(42)) | 1\n}\n", nil,
		"the same"},
}

// TestATypeParameterIsTheParameterInEveryUse holds each of them, as a
// module and as a source compiled without the loader.
func TestATypeParameterIsTheParameterInEveryUse(t *testing.T) {
	for _, face := range rootNamesParameters {
		face := face
		t.Run(strings.ReplaceAll(face.name, " ", "_"), func(t *testing.T) {
			holdRootNamesFace(t, face.source, face.refused, face.was)
		})
	}
	if len(rootNamesParameters) < 7 {
		t.Fatalf("%d faces: the list lost some", len(rootNamesParameters))
	}
}

// A build copies a private helper into its caller and names the helper's
// locals in the copy, each from the local's own name
// (docs/spec/90-backend.md section 12). A local of the root's text that is
// spelled like a declaration the root gave up is renamed with that
// declaration, and the copy of `len: u32 = 40` beside a sum type `len`
// was `__inl1_l_0own_len` in the emitted C, where the same program had
// `__inl1_l_len`: other bytes than before, and the compiler's spelling in
// a text it hands out.
func TestACopiedLocalIsNamedAsTheProgramWroteIt(t *testing.T) {
	internal := ast.GivenUpName("")
	for name, declared := range map[string]string{
		"len":     "len: type = Left: u32 | Right: u32\n",
		"view_as": "view_as: type = u64\n",
		"u8":      "u8: type = Left: u32 | Right: u32\n",
	} {
		source := declared + "\nrun: (): u32 {\n  " + name + ": u32 = 40\n  " + name + " + 2\n}\n\nmain: (): i32 = i32_bits_u32(run())\n"
		dir := t.TempDir()
		for file, text := range map[string]string{"oak.mod": rootnames.Manifest, "main.oak": "package main\n\n" + source} {
			if err := os.WriteFile(filepath.Join(dir, file), []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		for what, program := range map[string]func() compiler.Compilation{
			"the module":       func() compiler.Compilation { return compiler.New().WithPackageDir(dir).WithCodegenChecks() },
			"the source alone": func() compiler.Compilation { return compiler.New().WithSource("main.oak", source).WithCodegenChecks() },
		} {
			c, err := program().EmitC().Get()
			if err != nil {
				t.Fatalf("%s under %s: no C is emitted\n%v", what, name, err)
			}
			if !strings.Contains(c, "_l_"+name+" ") {
				t.Errorf("%s under %s: the emitted C holds no copied local named from %s: the helper was not copied, or the copy is named otherwise", what, name, name)
			}
			if at := strings.Index(c, internal); at >= 0 {
				from, to := max(at-60, 0), min(at+60, len(c))
				t.Errorf("%s under %s: the emitted C holds the internal spelling %s: ...%s...", what, name, internal, strings.Join(strings.Fields(c[from:to]), " "))
			}
		}
	}
}

// A measured constant (docs/spec/60-effects-allocation.md section 10b) is
// supplied at load under its name, which is data of the program: the
// emitted C asks the hook for it by a string, and the interpreter reads
// the environment variable of the same name. Under a builtin type's name
// the root's constant stands under an internal spelling, and the built
// program read OAK_MEASURED_0own_u8: with OAK_MEASURED_u8 set it ran with
// the pinned value, 7 for 42 here. It is asked for by the name the
// program gave it.
func TestAMeasuredConstantUnderABuiltinTypesNameIsAskedForByItsName(t *testing.T) {
	source := "u8: u32 (measured: 16, 1024) = 128\n\npub run: (): u32 = u8 == 20 ? 42 | (u8 == 128 ? 7 | 1)\n\nmain: (): i32 = i32_bits_u32(run())\n"
	dir := t.TempDir()
	for name, text := range map[string]string{"oak.mod": rootnames.Manifest, "main.oak": "package main\n\n" + source} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	t.Setenv("OAK_MEASURED_u8", "20")
	internal := ast.GivenUpName("")
	for what, program := range map[string]func() compiler.Compilation{
		"the module":       func() compiler.Compilation { return compiler.New().WithPackageDir(dir).WithCodegenChecks() },
		"the source alone": func() compiler.Compilation { return compiler.New().WithSource("main.oak", source).WithCodegenChecks() },
	} {
		model, err := program().SemanticModel().Get()
		if err != nil {
			t.Fatalf("%s is refused\n%v", what, err)
		}
		env := object.NewEnvironment()
		env.SetCheckedTypes(model.TypeChecker)
		if stopped, isError := evaluator.Eval(model.Tree.Root, env).(*object.Error); isError {
			t.Fatalf("%s: the interpreter stopped: %s", what, stopped.Message)
		}
		result := evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env)
		if value, isInteger := result.(*object.Integer); !isInteger || value.Value != 42 {
			t.Errorf("%s: main gives %s with OAK_MEASURED_u8=20, want 42: the constant is asked for under another name", what, result.Inspect())
		}
		c, err := program().EmitC().Get()
		if err != nil {
			t.Fatalf("%s: no C is emitted\n%v", what, err)
		}
		if !strings.Contains(c, `oak_measured_value("u8"`) {
			t.Errorf("%s: the emitted C does not ask the hook for \"u8\"", what)
		}
		if at := strings.Index(c, internal); at >= 0 {
			from, to := max(at-60, 0), min(at+60, len(c))
			t.Errorf("%s: the emitted C holds the internal spelling %s: ...%s...", what, internal, strings.Join(strings.Fields(c[from:to]), " "))
		}
	}
}

// The lines of a protocol read some of what they hold by its spelling
// and look nothing up (docs/spec/112-protocols.md section 1): the callee
// of a quantifier form, the label its two-argument form names, and a
// width conversion; and the lowering writes the function of a predicate
// form as text, with the form's binder and the type of the element it
// binds. Beside a declaration of the root that stands under an internal
// spelling, an identifier of a line that is spelled like it took that
// spelling with the identifiers that mean the declaration, and the line
// read another program than one file reads: a form was a call of the
// declaration, a label named a field the record does not have, the text
// of a helper held a spelling no text can hold, and a conversion beside a
// refinement under its name was a call the lowering does not know.
var rootNamesInAProtocolsLine = []struct {
	name, source string
	// refused are parts of the lines the program is refused with, in
	// their order; none where it is accepted and gives 42. was is what
	// the root's reading made of it before.
	refused []string
	was     string
}{
	{"a quantifier in a guard beside a value under its name",
		"any: u32 = 7\n" + protocolOverAcks("go: Idle -> Idle when any(data.acks)") + stepIsLegal, nil,
		"OAK-T1202, attempting to call non-function type: u32"},
	{"a quantifier in an effect beside a record under its name",
		"any: type = struct { v: Bool }\nGate: protocol = {\n  data { acks: [3]Bool, on: Bool }\n  init { acks: [3]Bool{ true, true, true }, on: false }\n  initial Idle\n  go: Idle -> Idle then { data.on = any(data.acks) }\n}\n\n" +
			"pub run: (): u32 {\n  store: [1]GateData\n  data: [*]GateData = span(&store)\n  data[0] = gate_initial_data()\n  s: GateState = gate_initial()\n  s = gate_next(s, data, .Go)\n  data[0].on ? 42 | 1\n}\n", nil,
		"OAK-T1001, any is a type, and its name stands where a value is evaluated"},
	{"a quantifier in a liveness side beside a refinement under its name",
		"any: type = u32 where value < 300\n" + protocolOverAcks("go: Idle -> Idle", "eventually Idle -> any(data.acks)") + stepIsLegal, nil,
		"OAK-T0000, refinement any checks a u32, got [3]Bool"},
	{"a quantifier beside a generic refinement under its name",
		"any[K: u32]: type = u32 where value < K\n" + protocolOverAcks("go: Idle -> Idle when any(data.acks)") + stepIsLegal, nil,
		"OAK-T1001, undefined variable: any"},
	{"the field of a two-argument quantifier beside a record under a called builtin's name",
		"len: type = struct { v: Bool }\n" + protocolOverPeers("len", "go: Idle -> Idle when all(data.peers, len)") + stepIsLegal, nil,
		"OAK-M0301, all over data.peers, len: Peer has no Bool field len"},
	{"the field beside a value under a builtin type's name",
		"u8: u32 = 7\n" + protocolOverPeers("u8", "go: Idle -> Idle when all(data.peers, u8)") + stepIsLegal, nil,
		"OAK-M0301, all over data.peers, u8: Peer has no Bool field u8"},
	{"the field beside a function of the root under a builtin's name",
		"len: (x: u32): u32 = x + 1\n" + protocolOverPeers("len", "go: Idle -> Idle when all(data.peers, len)") + stepIsLegal, nil,
		"OAK-M0301, all over data.peers, len: Peer has no Bool field len, before this change too"},
	{"the field beside a function under a layout query's name",
		"size_of: (x: u32): u32 = x + 1\n" + protocolOverPeers("size_of", "go: Idle -> Idle when all(data.peers, size_of)") + stepIsLegal, nil,
		"OAK-M0301, all over data.peers, size_of: Peer has no Bool field size_of, before this change too"},
	{"the binder of a predicate quantifier beside a generic record under a called builtin's name",
		"len[T]: type = struct { v: T }\n" + protocolOverPeers("acked", "go: Idle -> Idle when count(data.peers, len, len.acked) >= 2") + stepIsLegal, nil,
		"OAK-T1001, undefined variable: len"},
	{"the binder beside a value under a builtin type's name declares the name twice",
		"u8: u32 = 7\n" + protocolOverPeers("acked", "go: Idle -> Idle when count(data.peers, u8, u8.acked) >= 2") + stepIsLegal,
		[]string{"OAK-T1003", "variable u8 already declared"},
		"OAK-T1104, index expression not supported for type: u32"},
	{"the elements of a predicate quantifier are a record under a called builtin's name",
		"len: type = struct { acked: Bool }\nGate: protocol = {\n  data { peers: [2]len }\n  init { peers: [2]len{ len { acked: true }, len { acked: true } } }\n  initial Idle\n  go: Idle -> Idle when count(data.peers, p, p.acked) >= 2\n}\n\n" + stepIsLegal, nil,
		"OAK-T1001, undefined variable: gate_count_peers_p1"},
	{"the binder is no fresh name beside a field of the data that is spelled like it",
		"len[T]: type = struct { v: T }\nPeer: type = struct { acked: Bool }\nGate: protocol = {\n  data { peers: [2]Peer, len: u32 }\n  init { peers: [2]Peer{ Peer { acked: true }, Peer { acked: true } }, len: 0 }\n  initial Idle\n" +
			"  go: Idle -> Idle when count(data.peers, len, len.acked) >= 2\n}\n\n" + stepIsLegal,
		[]string{"OAK-M0301", "count over data.peers binds len, which is not a fresh name"},
		"accepted, 42"},
	{"a width conversion in a predicate beside a refinement under its name",
		"u32: type = u16 where value < 300\nPeer: type = struct { acked: Bool, term: u8 }\nGate: protocol = {\n  data { peers: [2]Peer, view: u32 }\n  init { peers: [2]Peer{ Peer { acked: true, term: u8(1) }, Peer { acked: true, term: u8(1) } }, view: u32(1) }\n  initial Idle\n" +
			"  go: Idle -> Idle when count(data.peers, p, p.acked && u32(p.term) == data.view) >= u32(2)\n}\n\n" + stepIsLegal, nil,
		"OAK-M0301, the predicate calls u32; only width conversions apply inside it"},
}

// stepIsLegal gives 42 where the step `go` of the protocol Gate is legal
// in its initial state.
const stepIsLegal = "pub run: (): u32 = gate_legal(gate_initial(), gate_initial_data(), .Go) ? 42 | 1\n"

// protocolOverAcks is a protocol Gate over three Bools that are all set,
// with the lines given.
func protocolOverAcks(lines ...string) string {
	return "Gate: protocol = {\n  data { acks: [3]Bool }\n  init { acks: [3]Bool{ true, true, true } }\n  initial Idle\n  " + strings.Join(lines, "\n  ") + "\n}\n\n"
}

// protocolOverPeers is a protocol Gate over two records whose one Bool
// field has the label given and is set, with the lines given.
func protocolOverPeers(label string, lines ...string) string {
	return "Peer: type = struct { " + label + ": Bool }\nGate: protocol = {\n  data { peers: [2]Peer }\n  init { peers: [2]Peer{ Peer { " + label + ": true }, Peer { " + label + ": true } } }\n  initial Idle\n  " +
		strings.Join(lines, "\n  ") + "\n}\n\n"
}

// TestAProtocolsLineBesideAGivenUpNameReadsWhatOneFileReads holds each of
// them, as a module and as a source compiled without the loader, to its
// value and its theorem, or to the lines of its refusal in their order.
func TestAProtocolsLineBesideAGivenUpNameReadsWhatOneFileReads(t *testing.T) {
	for _, face := range rootNamesInAProtocolsLine {
		face := face
		t.Run(strings.ReplaceAll(face.name, " ", "_"), func(t *testing.T) {
			holdRootNamesFace(t, face.source, face.refused, face.was)
		})
	}
	if len(rootNamesInAProtocolsLine) < 13 {
		t.Fatalf("%d faces: the list lost some", len(rootNamesInAProtocolsLine))
	}
}

// The model checker's module of a protocol tells a width conversion by
// the spelling of its callee and writes the argument for the call. Beside
// a refinement of the root under `u32` the checker reads `u32(1)` as the
// refinement's construction, and the callee stands under the spelling the
// declaration gave its name up for: the module of a guard that indexes by
// `u32(1)` was not written ("calls other than width conversions and
// count/all/any/none do not translate"), where the same file with no
// pass before the checker gives the module below.
func TestTheModuleReadsAConversionBesideARefinementUnderItsName(t *testing.T) {
	source := "u32: type = u16 where value < 300\n" + protocolOverAcks("go: Idle -> Idle when data.acks[u32(1)]") +
		"main: (): i32 = gate_legal(gate_initial(), gate_initial_data(), .Go) ? 42 | 7\n"
	model, err := compiler.New().WithSource("gate.oak", source).WithCodegenChecks().SemanticModel().Get()
	if err != nil {
		t.Fatalf("the source is refused:\n%v", err)
	}
	gate := compiler.ProtocolNamed(model.Tree, "Gate")
	if gate == nil {
		t.Fatal("the program has no protocol Gate")
	}
	module, err := compiler.ProtocolTLADeclared(gate, "gate.oak", compiler.ProtocolDeclarationsOf(model.Tree.Root), nil)
	if err != nil {
		t.Fatalf("the module is not written: %v", err)
	}
	if want := "state = \"Idle\" /\\ acks[1] /\\ state' = \"Idle\""; !strings.Contains(module, want) {
		t.Fatalf("the module lacks %q:\n%s", want, module)
	}
	if internal := ast.GivenUpName(""); strings.Contains(module, internal) {
		t.Fatalf("the module holds the internal spelling %s:\n%s", internal, module)
	}
}

// The module prints the names of a protocol: a payload, and the constant
// of its domain, which is the payload's name with an initial capital. A
// payload is a binder, and beside a declaration of the root that gave its
// name up the root's reading renames a binder of that name with its uses.
// The module of `go(any: u16)` beside a generic record `any` said
// `CONSTANTS 0own_any` and `\E 0own_any \in 0own_any : Go(0own_any)`.
func TestTheModulePrintsAPayloadAsTheProgramSpelledIt(t *testing.T) {
	source := "any[T]: type = struct { slot: T }\nGate: protocol = {\n  data { level: u16 }\n  init { level: 9 }\n  initial Idle\n  go(any: u16): Idle -> Idle when any < 3 then { data.level = any }\n}\n" +
		"main: (): i32 = gate_legal(gate_initial(), gate_initial_data(), .Go(1)) ? 42 | 7\n"
	model, err := compiler.New().WithSource("gate.oak", source).WithCodegenChecks().SemanticModel().Get()
	if err != nil {
		t.Fatalf("the source is refused:\n%v", err)
	}
	gate := compiler.ProtocolNamed(model.Tree, "Gate")
	if gate == nil {
		t.Fatal("the program has no protocol Gate")
	}
	declarations := compiler.ProtocolDeclarationsOf(model.Tree.Root)
	module, err := compiler.ProtocolTLADeclared(gate, "gate.oak", declarations, nil)
	if err != nil {
		t.Fatalf("the module is not written: %v", err)
	}
	configuration := compiler.ProtocolTLCConfigDeclared(gate, declarations, nil)
	for _, want := range []string{"CONSTANTS Any\n", "Go(any) ==\n", "(any < 3)", "level' = any", "(\\E any \\in Any : Go(any))"} {
		if !strings.Contains(module, want) {
			t.Fatalf("the module lacks %q:\n%s", want, module)
		}
	}
	if !strings.Contains(configuration, "Any") {
		t.Fatalf("the configuration names no constant Any:\n%s", configuration)
	}
	if internal := ast.GivenUpName(""); strings.Contains(module, internal) || strings.Contains(configuration, internal) {
		t.Fatalf("the module or its configuration holds the internal spelling %s:\n%s\n%s", internal, module, configuration)
	}
}

// A machine without data is built as a table where every guard can be
// evaluated for every value of the payload
// (docs/spec/112-protocols.md section 2a), and the evaluator tells a
// width conversion by the spelling of its callee. Beside a refinement of
// the root under the conversion's name the callee stands under the
// spelling the declaration gave its name up for: the guard was not
// evaluated, and the machine was built as the tree of branches, which
// constructs the refinement, where one file builds the table.
func TestAMachineIsATableBesideARefinementUnderAConversionsName(t *testing.T) {
	source := "u16: type = u32 where value < 100\nGate: protocol = {\n  initial Idle\n  go(x: u8): Idle -> Idle when u16(x) < 200\n}\n" +
		"main: (): i32 = gate_legal(gate_initial(), .Go(150)) ? 42 | 7\n"
	model, err := compiler.New().WithSource("gate.oak", source).WithCodegenChecks().SemanticModel().Get()
	if err != nil {
		t.Fatalf("the source is refused:\n%v", err)
	}
	tables := 0
	for _, stmt := range model.Tree.Root.Statements {
		if fn, isFunction := stmt.(*ast.FunctionStatement); isFunction && fn.Lowering != nil {
			tables++
		}
	}
	if tables == 0 {
		t.Fatal("no function of the machine is built as a table")
	}
}
