package compiler

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// Where the module loader's diagnostics are (compiler/modules.go,
// docs/spec/15-diagnostics.md section 10).

// writeTree writes the files of a module under a new directory.
func writeTree(t *testing.T, files map[string]string) string {
	t.Helper()
	dir := t.TempDir()
	for name, text := range files {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

// The loader's diagnostics name their file as their file, and a place in
// it (compiler/modules.go). A member the imported package lacks was
// `5:21: /src/main.oak: package p has no member m`, and for a tag, which
// has no node, a message with no line.
func TestLoaderDiagnosticsNameTheirFile(t *testing.T) {
	files := map[string]string{
		"oak.mod":   "module example.com/app\n",
		"v/v.oak":   "package v\n\npub small: (x: u8): Bool = x < u8(4)\n",
		"main.oak":  "package main\n\nimport(\"example.com/app/v\")\n\nRec: type = struct { x(v.wire: \"px\"): u32 }\n\nmain: (): i32 = v.nope(u8(1)) ? 0 | 1\n",
		"other.oak": "package main\n\nhelper: (): i32 = 1\n",
	}
	diagnostics := checkedDiagnosticsOf(t, New().WithPackageDir(writeTree(t, files)))
	lines := strings.Split(files["main.oak"], "\n")
	for member, start := range map[string]string{"wire": "v.wire", "nope": "v.nope"} {
		d := diagnosticThatSays(t, diagnostics, CodeNoSuchMember, "has no member "+member)
		if d.Title != "package example.com/app/v has no member "+member {
			t.Errorf("the message is %q: the file belongs to the diagnostic, not to its text", d.Title)
		}
		if !strings.HasSuffix(d.File, "main.oak") || !d.HasPosition() {
			t.Errorf("the error is at %v in %q, want a place in main.oak: %s", d.Range, d.File, d.PlainText())
			continue
		}
		if at := lines[d.Range.Start.Line][d.Range.Start.Character:]; !strings.HasPrefix(at, start) && !strings.HasPrefix(at, "."+member) && !strings.HasPrefix(at, member) {
			t.Errorf("the error about %s is at %q", member, at)
		}
	}
}

// A defect of a manifest is at the directive that states it. The loader
// reported it with no file and no line: `module example.com/lib v0.1.0:
// /src/lib has no oak.mod`, which says neither which oak.mod asks for the
// module nor where.
func TestManifestDiagnosticsNameTheDirective(t *testing.T) {
	manifest := "module example.com/app\n\n// The library is beside the application.\nrequire example.com/lib v0.1.0\n  replace example.com/lib => ../lib\n"
	dir := writeTree(t, map[string]string{
		"app/oak.mod":  manifest,
		"app/main.oak": "package main\n\nimport(\"example.com/lib/v\")\n\nmain: (): i32 = v.one()\n",
	})
	d := diagnosticThatSays(t, checkedDiagnosticsOf(t, New().WithPackageDir(filepath.Join(dir, "app"))), CodeManifest, "has no oak.mod")
	if d.File != filepath.Join(dir, "app", "oak.mod") {
		t.Errorf("the error is in %q, want the manifest that asks for the module: %s", d.File, d.PlainText())
	}
	// The replace directive says where the module is: line 5, after its
	// indentation.
	line := strings.Split(manifest, "\n")[4]
	if d.Range.Start.Line != 4 || d.Range.Start.Character != 2 || d.Range.End.Line != 4 || d.Range.End.Character != len(line) {
		t.Errorf("the error is at %v, want the replace directive on line 5 (columns 3 to %d): %s", d.Range, len(line)+1, d.PlainText())
	}
	if strings.Contains(d.Title, "oak.mod:") {
		t.Errorf("the message carries a place: %q", d.Title)
	}
}

// A directive the manifest parser refuses is at its line.
func TestAMalformedManifestIsAtItsLine(t *testing.T) {
	dir := writeTree(t, map[string]string{
		"oak.mod":  "module example.com/app\noak 0.1.0\nmodule example.com/again\n",
		"main.oak": "package main\n\nmain: (): i32 = 0\n",
	})
	d := diagnosticThatSays(t, checkedDiagnosticsOf(t, New().WithPackageDir(dir)), CodeManifest, "duplicate module directive")
	if d.File != filepath.Join(dir, "oak.mod") || d.Range.Start.Line != 2 || d.Range.Start.Character != 0 || d.Range.End.Character != len("module example.com/again") {
		t.Errorf("the error is at %v in %q, want line 3 of the manifest: %s", d.Range, d.File, d.PlainText())
	}
	if d.Title != "duplicate module directive" {
		t.Errorf("the message is %q: the line belongs to the diagnostic, not to its text", d.Title)
	}
}

// A package directory that cannot be read is reported at the import that
// asks for it.
func TestAnEmptyPackageIsAtItsImport(t *testing.T) {
	files := map[string]string{
		"oak.mod":        "module example.com/app\n",
		"main.oak":       "package main\n\nimport(\"example.com/app/empty\")\n\nmain: (): i32 = 0\n",
		"empty/notes.md": "no source here\n",
	}
	d := diagnosticThatSays(t, checkedDiagnosticsOf(t, New().WithPackageDir(writeTree(t, files))), CodeImportUnresolvable, "contains no .oak files")
	if !strings.HasSuffix(d.File, "main.oak") || d.Range.Start.Line != 2 {
		t.Errorf("the error is at %v in %q, want the import on line 3 of main.oak: %s", d.Range, d.File, d.PlainText())
	}
}

// A file that is not UTF-8 is reported at the first byte that is not.
func TestInvalidUTF8IsAtItsByte(t *testing.T) {
	text := "package main\n\nmain: (): i32 = 0 // caf\xe9\n"
	dir := writeTree(t, map[string]string{"oak.mod": "module example.com/app\n", "main.oak": text})
	d := diagnosticThatSays(t, checkedDiagnosticsOf(t, New().WithPackageDir(dir)), CodeSourceEncoding, "not valid UTF-8")
	if want := strings.Index(strings.Split(text, "\n")[2], "\xe9"); !strings.HasSuffix(d.File, "main.oak") || d.Range.Start.Line != 2 || d.Range.Start.Character != want {
		t.Errorf("the error is at %v in %q, want line 3, column %d of main.oak: %s", d.Range, d.File, want+1, d.PlainText())
	}
}

// The loader reports through one helper for each kind of place. A report
// that goes around them (a bare report, or a place in a file without a
// node) is a diagnostic that names no place or no file.
func TestLoaderReportsGoThroughTheirHelpers(t *testing.T) {
	helpers := map[string]bool{"reportIn": true, "reportFile": true, "reportBuild": true}
	text, err := os.ReadFile("modules.go")
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "modules.go", text, 0)
	if err != nil {
		t.Fatal(err)
	}
	reports := 0
	for _, decl := range file.Decls {
		fn, isFunction := decl.(*ast.FuncDecl)
		if !isFunction || fn.Body == nil {
			continue
		}
		ast.Inspect(fn.Body, func(n ast.Node) bool {
			call, isCall := n.(*ast.CallExpr)
			if !isCall {
				return true
			}
			selector, isSelector := call.Fun.(*ast.SelectorExpr)
			if !isSelector {
				return true
			}
			receiver, isIdent := selector.X.(*ast.Ident)
			if !isIdent || receiver.Name != "l" {
				return true
			}
			switch selector.Sel.Name {
			case "report":
				if !helpers[fn.Name.Name] {
					t.Errorf("%s: %s reports without saying what kind of place the diagnostic has; use reportIn, reportDirective, reportFile or reportBuild", fset.Position(call.Pos()), fn.Name.Name)
				}
			case "reportIn", "reportAt":
				reports++
				if len(call.Args) > 2 {
					if node, isNil := call.Args[2].(*ast.Ident); isNil && node.Name == "nil" {
						t.Errorf("%s: %s is called without a node; a diagnostic about a file as a whole is reportFile's", fset.Position(call.Pos()), selector.Sel.Name)
					}
				}
			}
			return true
		})
	}
	if reports < 40 {
		t.Fatalf("found %d reports in a source file, which is too few to be the loader's", reports)
	}
	_ = diagnostic.SeverityError
}
