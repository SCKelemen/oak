package compiler

import (
	"errors"
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// The import rules of a file hold whether the program is a directory or a
// single file (docs/spec/83-modules.md sections 3.2 and 3.3;
// import_rules.go). A single file escaped two of them: `oak vet` and `oak
// build` accepted a file whose only mention of a package was its import,
// and a file that imported the standard library after a declaration, where
// a directory holding the same file was refused (the items #1054 left
// open).

// importRejection returns the diagnostics of err when err is a rejection
// of the modules phase and every diagnostic of it carries code, names a
// file and validates; nil otherwise.
func importRejection(err error, code string) []*diagnostic.Diagnostic {
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) || rejected.Phase != "modules" {
		return nil
	}
	for _, d := range rejected.Diagnostics {
		if d.Code != code || d.File == "" || d.Validate() != nil {
			return nil
		}
	}
	return rejected.Diagnostics
}

// place is where a diagnostic is expected, 1-based.
type importPlace struct{ line, column int }

// expectImportDiagnostics holds err to one diagnostic of code at each place
// in file, each rendered `error[CODE]: file:line:column: message`.
func expectImportDiagnostics(t *testing.T, where string, err error, code, file, message string, places []importPlace) {
	t.Helper()
	diagnostics := importRejection(err, code)
	if len(diagnostics) != len(places) {
		t.Errorf("%s: want %d %s of the modules phase, got %v", where, len(places), code, err)
		return
	}
	for i, want := range places {
		d := diagnostics[i]
		if d.File != file || d.Range.Start.Line+1 != want.line || d.Range.Start.Character+1 != want.column {
			t.Errorf("%s: diagnostic %d is at %s:%d:%d, want %s:%d:%d", where, i, d.File, d.Range.Start.Line+1, d.Range.Start.Character+1, file, want.line, want.column)
		}
		if rendered := fmt.Sprintf("error[%s]: %s:%d:%d: %s", code, file, want.line, want.column, message); !strings.Contains(err.Error(), rendered) {
			t.Errorf("%s: want the line %q, got:\n%v", where, rendered, err)
		}
	}
}

// Imports precede declarations in a file (section 3.2), whichever import
// it is and however the file reaches the compiler: alone, as the file of a
// package directory, or as the one file of an in-memory package. The
// review's file imported the standard library after a function, and vetted
// and built.
func TestImportAfterADeclarationIsRejectedOnEveryRoute(t *testing.T) {
	const usesHost = "main: (): i32 {\n  host.host_write_all(host.host_stdout(), text_literal(\"x\\n\"))\n  f()\n}\n"
	for _, tc := range []struct {
		name, text string
		wants      []importPlace
	}{
		{"the standard library after a function", "f: (): i32 = 1\n\nimport(std)\n\nmain: (): i32 = f()\n", []importPlace{{3, 1}}},
		{"the testing library after a binding", "limit: i32 = 3\nimport(testing)\nmain: (): i32 = limit\n", []importPlace{{2, 1}}},
		{"after a type", "import(std)\nPair: type = struct { low: u16, high: u16 }\nimport(testing)\nmain: (): i32 = 0\n", []importPlace{{3, 1}}},
		{"after a static claim", "static_assert(size_of[u32]() == u32(4))\nimport(std)\nmain: (): i32 = 0\n", []importPlace{{2, 1}}},
		{"under a package clause", "package main\n\nf: (): i32 = 1\nimport(std)\nmain: (): i32 = f()\n", []importPlace{{4, 1}}},
		{"each late import", "f: (): i32 = 1\nimport(std)\nimport(testing)\nmain: (): i32 = f()\n", []importPlace{{2, 1}, {3, 1}}},
		{"a package after a function", "f: (): i32 = 1\nimport(\"host\")\n" + usesHost, []importPlace{{2, 1}}},
		{"a bound package after a function", "f: (): i32 = 1\nhost := import(\"host\")\n" + usesHost, []importPlace{{2, 9}}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			for _, route := range syntaxRoutes(t, tc.text) {
				for stage, err := range map[string]error{
					"Check": route.comp.Check().Err(),
					"EmitC": route.comp.EmitC().Err(),
				} {
					expectImportDiagnostics(t, route.name+"/"+stage, err, CodeImportPlacement, route.file, "imports must precede declarations", tc.wants)
				}
				if help := "move the import above the first declaration of the file"; !strings.Contains(fmt.Sprint(route.comp.Check().Err()), help) {
					t.Errorf("%s: the diagnostic does not say what to do (%q)", route.name, help)
				}
			}
		})
	}
}

// What stands in its place compiles as before: imports ahead of every
// declaration, with or without a package clause, and a file without any.
// The bootstrap imports bind no alias, so the unused-import rule has
// nothing to report for one: a file and a directory alike accept an
// import(std) none of whose names is used.
func TestImportsBeforeDeclarationsStillCompile(t *testing.T) {
	for name, text := range map[string]string{
		"the standard library first":   "import(std)\n\nf: (): i32 = 1\n\nmain: (): i32 = f()\n",
		"a comment before the import":  "// A program.\n\nimport(std)\nmain: (): i32 = i32_bits_u32(option_or[u32](.None, u32(7)))\n",
		"under a package clause":       "package main\n\nimport(std)\n\nmain: (): i32 = 0\n",
		"both bootstrap imports":       "import(std)\nimport(testing)\n\nmain: (): i32 = 0\n",
		"no import":                    "main: (): i32 = 0\n",
		"the standard library, unused": "import(std)\nmain: (): i32 = 0\n",
	} {
		t.Run(name, func(t *testing.T) {
			for _, route := range syntaxRoutes(t, text) {
				if err := route.comp.Check().Err(); err != nil {
					t.Errorf("%s: %v", route.name, err)
				}
			}
		})
	}
}

// A file that compiles alone is parsed before the rule is applied, as a
// package's file is by the loader: Parse returns the tree, so a tool that
// only reads the syntax (`oak fmt`) still reads the file, and the stage
// that splices the library in reports the import.
func TestLateImportOfAFileAloneIsReportedByTheCheckStage(t *testing.T) {
	comp := New().WithSource("late.oak", "f: (): i32 = 1\nimport(std)\nmain: (): i32 = f()\n")
	if _, err := comp.Parse().Get(); err != nil {
		t.Fatalf("Parse: %v", err)
	}
	expectImportDiagnostics(t, "Check", comp.Check().Err(), CodeImportPlacement, "late.oak", "imports must precede declarations", []importPlace{{2, 1}})
}

// `oak test` compiles a package whose files carry no package clause as its
// files joined in name order (docs/spec/110-testing.md, "Entry points and
// discovery"): an import of the second file follows the declarations of the
// first. The rule is a file's, so the joined text is not held to it, and it
// says what it is (WithJoinedFiles). The same text given as one file is
// refused.
func TestJoinedFilesAreNotOneFile(t *testing.T) {
	const joined = "\n// oak test source: a.oak\nimport(std)\n\nhalf: (n: u32): u32 = n / u32(2)\n\n// oak test source: a_test.oak\nimport(std)\nimport(testing)\n\nTestHalf: (): () { test_check(half(u32(4)) == u32(2), u32(1)) }\n"
	path := filepath.Join("pkg", "<oak-test-package>")
	if err := New().WithSource(path, joined).WithJoinedFiles().Check().Err(); err != nil {
		t.Errorf("joined files: %v", err)
	}
	expectImportDiagnostics(t, "one file", New().WithSource(path, joined).Check().Err(), CodeImportPlacement, path, "imports must precede declarations", []importPlace{{8, 1}, {9, 1}})
}

// An import that nothing uses is an error (section 3.3) in a single file
// as in a directory. A file that imports a package by path is compiled as
// a one-file in-memory package (internal/pkgargs), and that route waived
// the rule for every root it built: the review's file, whose only mention
// of `host` was its import, vetted and built.
func TestUnusedImportIsRejectedInASingleFile(t *testing.T) {
	for _, tc := range []struct {
		name, text, path string
		want             importPlace
	}{
		{"the review's file", "import(\"host\")\n\nmain: (): i32 = 0\n", "host", importPlace{1, 1}},
		{"a bound import", "h := import(\"host\")\n\nmain: (): i32 = 0\n", "host", importPlace{1, 6}},
		{"a selective import", "{ host_stdout } := import(\"host\")\n\nmain: (): i32 = 0\n", "host", importPlace{1, 20}},
		{"an open import", "open import(\"host\")\n\nmain: (): i32 = 0\n", "host", importPlace{1, 6}},
		{"beside one that is used", "import(\"host\")\nimport(\"bytes\")\n\nmain: (): i32 {\n  host.host_write_all(host.host_stdout(), text_literal(\"x\\n\"))\n  0\n}\n", "bytes", importPlace{2, 1}},
		{"used without its qualifier", "import(\"bytes\")\n\nmain: (): i32 { range_fits(u32(4), u32(1), u32(2)) ? 42 | 1 }\n", "bytes", importPlace{1, 1}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			message := fmt.Sprintf("import %q is unused", tc.path)
			for _, route := range syntaxRoutes(t, tc.text) {
				if route.name == "source" {
					// A file that compiles alone imports no package.
					continue
				}
				for stage, err := range map[string]error{
					"Parse": route.comp.Parse().Err(),
					"Check": route.comp.Check().Err(),
					"EmitC": route.comp.EmitC().Err(),
				} {
					expectImportDiagnostics(t, route.name+"/"+stage, err, CodeImportAlias, route.file, message, []importPlace{tc.want})
				}
				if help := "remove the import or use one of its members"; !strings.Contains(fmt.Sprint(route.comp.Check().Err()), help) {
					t.Errorf("%s: the diagnostic does not say what to do (%q)", route.name, help)
				}
			}
		})
	}
}

// A REPL session submits an import before the input that uses it
// (docs/spec/83-modules.md section 10), and asks for that
// (WithImportsBeforeUse). The waiver is for the session's own source: a
// package directory that asks gets nothing, and a package the session
// imports is held to the rule like any other.
func TestOnlyASessionImportsBeforeItUses(t *testing.T) {
	const unused = "import(\"host\")\n\nmain: (): i32 = 0\n"
	dir := writeModule(t, map[string]string{"main.oak": unused})
	if err := New().WithSessionSources(dir, map[string]string{"repl.oak": unused}).WithImportsBeforeUse().Check().Err(); err != nil {
		t.Errorf("a session that asked: %v", err)
	}
	expectImportDiagnostics(t, "a session that did not ask", New().WithSessionSources(dir, map[string]string{"repl.oak": unused}).Check().Err(),
		CodeImportAlias, "repl.oak", `import "host" is unused`, []importPlace{{1, 1}})
	expectImportDiagnostics(t, "a package directory that asked", New().WithPackageDir(dir).WithImportsBeforeUse().Check().Err(),
		CodeImportAlias, filepath.Join(dir, "main.oak"), `import "host" is unused`, []importPlace{{1, 1}})

	root := writeModule(t, map[string]string{
		"oak.mod":            helloManifest,
		"geometry/shape.oak": "package geometry\n\nimport(\"host\")\n\npub one: (): i32 = 1\n",
	})
	session := map[string]string{"repl.oak": "import(\"example.com/hello/geometry\")\n\nmain: (): i32 = geometry.one()\n"}
	expectImportDiagnostics(t, "a package the session imports", New().WithSessionSources(root, session).WithImportsBeforeUse().Check().Err(),
		CodeImportAlias, filepath.Join(root, "geometry", "shape.oak"), `import "host" is unused`, []importPlace{{3, 1}})
}
