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
		})
	}
}

// A declaration the root gave up stands under a spelling of the
// compiler's (ast.GivenUpName), and no text the compiler hands a user
// holds it: the emitted C and its header, the Lean extraction, the API
// snapshot, the provers' rows, the native lane's report and the words of
// a refusal name the declaration as the program wrote it.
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
