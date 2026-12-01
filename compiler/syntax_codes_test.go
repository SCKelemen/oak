package compiler

import (
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
	"unicode/utf16"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/parser"
)

// syntaxMessages returns the messages of the parser's rejection err, in the
// parser's order, and nil when err is not one. The parser's rejection is a
// DiagnosticError of the syntax phase: what Compilation.Parse, and every
// stage after it, returns for source that does not parse.
func syntaxMessages(err error) []string {
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) || rejected.Phase != syntaxPhase {
		return nil
	}
	messages := make([]string, 0, len(rejected.Diagnostics))
	for _, d := range rejected.Diagnostics {
		messages = append(messages, d.Message)
	}
	return messages
}

// rejectedAtSyntax reports whether err is the parser's rejection.
func rejectedAtSyntax(err error) bool {
	return len(syntaxMessages(err)) != 0
}

// syntaxRoute is one way source reaches the parser: a single source, a
// package directory, or a session's in-memory package. file is the name the
// route gives the source in a diagnostic.
type syntaxRoute struct {
	name string
	comp Compilation
	file string
}

// syntaxRoutes compiles text on every route. A single source keeps the path
// it was given; a package directory names its files by absolute path, as its
// type errors do; a session names its sources as they were handed over.
func syntaxRoutes(t *testing.T, text string) []syntaxRoute {
	t.Helper()
	dir := writeModule(t, map[string]string{"main.oak": text})
	return []syntaxRoute{
		{"source", New().WithSource("given/case.oak", text), "given/case.oak"},
		{"package", New().WithPackageDir(dir), filepath.Join(dir, "main.oak")},
		{"session", New().WithSessionSources(dir, map[string]string{"case.oak": text}), "case.oak"},
	}
}

// TestCoreSyntaxCodesReachThePipeline is the public-pipeline half of
// parser/codes_test.go (docs/spec/15-diagnostics.md sections 2 and 10). Each
// of that test's cases is rejected on every route and at every stage with the
// diagnostics the parser recorded: the stable code, the position and the
// file. Rendered, each is `error[CODE]: file:line:column: message`; nothing
// is reduced to a `parse failed:` line or restamped OAK-P0000.
func TestCoreSyntaxCodesReachThePipeline(t *testing.T) {
	cases := []struct {
		code, input  string
		line, column int    // 1-based start of the primary range
		message      string // a fragment of the current wording
	}{
		{parser.CodeUnexpectedToken, "x := foo(1 2)", 1, 12, "expected next token to be ')'"},
		{parser.CodeExpectedExpression, "x := 1 +", 1, 9, "expected an expression, found end of input"},
		{parser.CodeExpectedExpression, "x := 1 + )", 1, 8, `expected operand after "+"`},
		{parser.CodeStrayToken, "}", 1, 1, "no block is open here"},
		{parser.CodeUnclosedBlock, "fn f(): () = {", 1, 14, "missing closing brace"},
		{parser.CodeMalformedToken, `s := "hello`, 1, 6, "unclosed string literal"},
		{parser.CodeMalformedNumber, "x := 99999999999999999999999", 1, 6, "integer literal out of range"},
		{parser.CodeMalformedNumber, "x := 2r102", 1, 6, "invalid radix literal"},
		{parser.CodeExpectedType, "x: = 1", 1, 4, "unexpected token in type expression: '='"},
		{parser.CodeExpectedType, "T: type = 3", 1, 11, "expected record type, type alias, or variant list after '=', got '3'"},
		{parser.CodeReturnRule, "x: i32 = true ? { return 3 } | 0", 1, 19, "return is only allowed inside a function body"},
		{parser.CodeReturnRule, "f: (): u32 {\n  return\n}", 2, 3, "return needs the function's value"},
		{parser.CodeConditionalThirdArm, "x := c ? a | b | d", 1, 16, "a `?` conditional has two arms and this `|` would start a third"},
		{parser.CodeUnexpectedToken, "p := P { x: 1 y: 2 }", 1, 15, "expected ',' or '}' after record field value"},
	}
	for _, tc := range cases {
		t.Run(tc.code+"/"+tc.input, func(t *testing.T) {
			for _, route := range syntaxRoutes(t, tc.input) {
				for stage, err := range map[string]error{
					"Parse": route.comp.Parse().Err(),
					"Check": route.comp.Check().Err(),
					"EmitC": route.comp.EmitC().Err(),
				} {
					where := route.name + "/" + stage
					var rejected *DiagnosticError
					if !errors.As(err, &rejected) {
						t.Errorf("%s: want a diagnostic rejection, got %v", where, err)
						continue
					}
					if rejected.Phase != syntaxPhase {
						t.Errorf("%s: phase %q, want %q", where, rejected.Phase, syntaxPhase)
					}
					found := false
					for _, d := range rejected.Diagnostics {
						if err := d.Validate(); err != nil {
							t.Errorf("%s: invalid diagnostic: %v", where, err)
						}
						if d.Category != diagnostic.CategoryParser || !strings.HasPrefix(d.Code, "OAK-P1") {
							t.Errorf("%s: %s [%s] is not a core syntax diagnostic: %s", where, d.Code, d.Category, d.Message)
						}
						if d.File != route.file {
							t.Errorf("%s: %s names the file %q, want %q", where, d.Code, d.File, route.file)
						}
						if d.Code == tc.code && strings.Contains(d.Message, tc.message) &&
							d.Range.Start.Line+1 == tc.line && d.Range.Start.Character+1 == tc.column {
							found = true
						}
					}
					if !found {
						t.Errorf("%s: no %s %q at %d:%d among:\n%v", where, tc.code, tc.message, tc.line, tc.column, err)
					}
					rendered := err.Error()
					want := fmt.Sprintf("error[%s]: %s:%d:%d: ", tc.code, route.file, tc.line, tc.column)
					if !strings.Contains(rendered, want) {
						t.Errorf("%s: want a line that begins %q, got:\n%s", where, want, rendered)
					}
					for _, lost := range []string{"parse failed", string(diagnostic.CodeParserGeneric)} {
						if strings.Contains(rendered, lost) {
							t.Errorf("%s: the rendering contains %q:\n%s", where, lost, rendered)
						}
					}
				}
			}
		})
	}
}

// A REPL directive in source text is a syntax error at the colon on every
// route, in words that do not name the REPL (docs/spec/10-syntax.md
// section 1).
func TestREPLDirectiveIsASyntaxErrorOnEveryRoute(t *testing.T) {
	for _, tc := range []struct {
		name, text   string
		line, column int
	}{
		{"first line", ":help\nmain: (): i32 = 0\n", 1, 1},
		{"in a body", "main: (): i32 = {\n  :typeof 3\n  0\n}\n", 2, 3},
	} {
		t.Run(tc.name, func(t *testing.T) {
			for _, route := range syntaxRoutes(t, tc.text) {
				err := route.comp.Check().Err()
				var rejected *DiagnosticError
				if !errors.As(err, &rejected) || rejected.Phase != syntaxPhase || len(rejected.Diagnostics) != 1 {
					t.Errorf("%s: want one syntax error, got %v", route.name, err)
					continue
				}
				d := rejected.Diagnostics[0]
				if d.Code != parser.CodeStrayToken || d.File != route.file || d.Range.Start.Line+1 != tc.line || d.Range.Start.Character+1 != tc.column {
					t.Errorf("%s: want %s at %s:%d:%d, got:\n%v", route.name, parser.CodeStrayToken, route.file, tc.line, tc.column, err)
				}
				if strings.Contains(d.Message, "REPL") {
					t.Errorf("%s: the message names the REPL: %s", route.name, d.Message)
				}
			}
		})
	}
}

// Many of the parser's errors carry no specific code yet, the defer rules
// among them (docs/spec/10-syntax.md section 4b); the rules of early return
// share one (section 2e, parser.CodeReturnRule). They take the same path:
// whatever code the parser assigned, the error reaches every route with its
// file and its position.
func TestUncodedSyntaxErrorsKeepTheirPosition(t *testing.T) {
	for _, tc := range []struct {
		text         string
		line, column int
		message      string
	}{
		{"g: (): () {\n  return u32(1)\n}\n", 2, 3, "a unit function returns no value"},
		{"h: (): u32 {\n  return\n}\n", 2, 3, "return needs the function's value"},
		{"k: () = fn(n: u32) {\n  while n > u32(0) {\n    return n\n  }\n}\n", 3, 5, "inside a loop needs the function's return type annotated"},
		{"k: () = fn(n: u8) {\n  forall (x: u8) {\n    x == n ? { return x } | {}\n    true\n  }\n}\n", 2, 3, "quantified iteration needs the function's return type annotated"},
		{"global: i32 = true ? { return 3 } | 0\n", 1, 24, "return is only allowed inside a function body"},
		{"f: (): () {}\ndefer f()\n", 2, 1, "defer is only allowed inside a block"},
		{"f: (): () {}\nmain: (): i32 {\n  defer 0\n  0\n}\n", 3, 3, "defer takes a call, an assignment, or a discard"},
		{"f: (): () {}\nmain: (): i32 {\n  defer defer f()\n  0\n}\n", 3, 3, "defer cannot be nested"},
	} {
		t.Run(tc.message, func(t *testing.T) {
			for _, route := range syntaxRoutes(t, tc.text) {
				err := route.comp.Check().Err()
				var rejected *DiagnosticError
				if !errors.As(err, &rejected) || rejected.Phase != syntaxPhase || len(rejected.Diagnostics) != 1 {
					t.Errorf("%s: want one syntax error, got %v", route.name, err)
					continue
				}
				d := rejected.Diagnostics[0]
				if !strings.Contains(d.Message, tc.message) || d.File != route.file || d.Range.Start.Line+1 != tc.line || d.Range.Start.Character+1 != tc.column {
					t.Errorf("%s: want %q at %s:%d:%d, got:\n%v", route.name, tc.message, route.file, tc.line, tc.column, err)
				}
				if !strings.HasPrefix(d.Code, "OAK-P") {
					t.Errorf("%s: %s is not a syntax code", route.name, d.Code)
				}
				if want := fmt.Sprintf("]: %s:%d:%d: ", route.file, tc.line, tc.column); !strings.Contains(err.Error(), want) {
					t.Errorf("%s: want %q in the rendering, got:\n%v", route.name, want, err)
				}
			}
		})
	}
}

// A package build names the file of each syntax error, whichever package
// and file it is in, and stays in the syntax phase while syntax errors are
// all the loader found. Once the loader has a finding of its own, the
// rejection is the loader's, with the syntax errors intact beside it.
func TestPackageSyntaxErrorsNameTheirFiles(t *testing.T) {
	const broken = "package geometry\n\npub one: (): i32 = 1 }\n"
	position := func(d *diagnostic.Diagnostic) string {
		return fmt.Sprintf("%s %s:%d:%d", d.Code, d.File, d.Range.Start.Line+1, d.Range.Start.Character+1)
	}
	reject := func(t *testing.T, files map[string]string) (string, *DiagnosticError) {
		t.Helper()
		root := writeModule(t, files)
		err := New().WithPackageDir(root).Check().Err()
		var rejected *DiagnosticError
		if !errors.As(err, &rejected) {
			t.Fatalf("want a diagnostic rejection, got %v", err)
		}
		return root, rejected
	}

	t.Run("imported package", func(t *testing.T) {
		root, rejected := reject(t, map[string]string{
			"oak.mod":            helloManifest,
			"main.oak":           "package main\n\nimport(\"example.com/hello/geometry\")\n\nmain: (): i32 = geometry.one()\n",
			"geometry/shape.oak": broken,
		})
		want := parser.CodeStrayToken + " " + filepath.Join(root, "geometry", "shape.oak") + ":3:22"
		if rejected.Phase != syntaxPhase || len(rejected.Diagnostics) != 1 || position(rejected.Diagnostics[0]) != want {
			t.Fatalf("want the %s phase with %s, got:\n%v", syntaxPhase, want, rejected)
		}
	})

	t.Run("two files of one package", func(t *testing.T) {
		root, rejected := reject(t, map[string]string{
			"oak.mod":  helloManifest,
			"a.oak":    "package main\n\nhelper: (): i32 = 1 }\n",
			"main.oak": "package main\n\nmain: (): i32 = helper(\n",
		})
		got := map[string]bool{}
		for _, d := range rejected.Diagnostics {
			got[position(d)] = true
		}
		for _, want := range []string{
			parser.CodeStrayToken + " " + filepath.Join(root, "a.oak") + ":3:21",
			parser.CodeExpectedExpression + " " + filepath.Join(root, "main.oak") + ":4:1",
		} {
			if !got[want] {
				t.Errorf("no %s among:\n%v", want, rejected)
			}
		}
		if rejected.Phase != syntaxPhase {
			t.Errorf("phase %q, want %q", rejected.Phase, syntaxPhase)
		}
	})

	t.Run("beside a loader finding", func(t *testing.T) {
		root, rejected := reject(t, map[string]string{
			"oak.mod":            helloManifest,
			"main.oak":           "package main\n\nimport(\"example.com/hello/geometry\")\nimport(\"example.com/hello/absent\")\n\nmain: (): i32 = geometry.one()\n",
			"geometry/shape.oak": broken,
		})
		want := parser.CodeStrayToken + " " + filepath.Join(root, "geometry", "shape.oak") + ":3:22"
		syntax, loader := false, false
		for _, d := range rejected.Diagnostics {
			syntax = syntax || position(d) == want
			loader = loader || d.Code == CodeImportUnresolvable
		}
		if rejected.Phase != "modules" || !syntax || !loader {
			t.Fatalf("want the modules phase with %s and %s, got:\n%v", want, CodeImportUnresolvable, rejected)
		}
	})
}

// TestSyntaxErrorsNameAPlaceInTheSource cuts every file of the accepted
// syntax corpus at every character and compiles each prefix. Whatever the
// parser makes of a truncated source, each error it reports names the file
// and a line and column that exist in the text: a token required beyond the
// end of the input is reported at the end, never on a line 0
// (docs/spec/15-diagnostics.md section 10). And no message of a source file
// names the REPL (docs/spec/10-syntax.md section 1).
// syntaxTokenKindName matches the name the compiler gives a kind of token.
// No file of the accepted syntax corpus uses one as an identifier.
var syntaxTokenKindName = regexp.MustCompile(`\b(IDENTITY|INT|FLOAT|STRING|EOF|ILLEGAL|TRIVIA|COMMENT)\b`)

func TestSyntaxErrorsNameAPlaceInTheSource(t *testing.T) {
	root := filepath.Join("testdata", "syntax")
	prefixes, rejections := 0, 0
	err := filepath.WalkDir(root, func(path string, entry fs.DirEntry, walkErr error) error {
		if walkErr != nil || entry.IsDir() || !strings.HasSuffix(entry.Name(), ".oak") {
			return walkErr
		}
		source, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		name := filepath.ToSlash(path)
		text := string(source)
		for end := range text {
			prefix := text[:end]
			prefixes++
			err := New().WithSource(name, prefix).Parse().Err()
			if err == nil {
				continue
			}
			rejections++
			var rejected *DiagnosticError
			if !errors.As(err, &rejected) || rejected.Phase != syntaxPhase || len(rejected.Diagnostics) == 0 {
				t.Errorf("%s cut at byte %d: want syntax diagnostics, got %v", name, end, err)
				continue
			}
			lines := strings.Split(prefix, "\n")
			inSource := func(line, column int) bool {
				return line >= 1 && line <= len(lines) && column >= 1 && column <= len(utf16.Encode([]rune(lines[line-1])))+1
			}
			for _, d := range rejected.Diagnostics {
				line, column := d.Range.Start.Line+1, d.Range.Start.Character+1
				endLine, endColumn := d.Range.End.Line+1, d.Range.End.Character+1
				ordered := endLine > line || endLine == line && endColumn >= column
				if d.File != name || !inSource(line, column) || !inSource(endLine, endColumn) || !ordered {
					t.Errorf("%s cut at byte %d: %s at %s:%d:%d-%d:%d is not a place in the source: %s", name, end, d.Code, d.File, line, column, endLine, endColumn, d.Message)
				}
				if strings.Contains(d.Message, "REPL") {
					t.Errorf("%s cut at byte %d: the message names the REPL: %s", name, end, d.Message)
				}
				// A token is named as the source spells it, never by the
				// name of its kind ("expected next token to be 'INT',
				// received INT"), and no formatting verb is left without
				// its value (docs/spec/15-diagnostics.md section 4).
				if kind := syntaxTokenKindName.FindString(d.Message); kind != "" {
					t.Errorf("%s cut at byte %d: the message names the token kind %s: %s", name, end, kind, d.Message)
				}
				if strings.Contains(d.Message, "%!") {
					t.Errorf("%s cut at byte %d: the message has a formatting verb without a value: %s", name, end, d.Message)
				}
			}
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	if rejections == 0 {
		t.Fatalf("none of %d prefixes was rejected", prefixes)
	}
}
