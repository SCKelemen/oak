package compiler

import (
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A bare source is a text that is compiled without the package loader
// (WithSource): one package of one text, which loads no other. A nested
// module is a package (docs/spec/83-modules.md section 3.5) and an import
// by path names one, so each is refused in such a source where it stands,
// with a code (OAK-M0119), and a bootstrap import that is bound with the
// loader's code for it (OAK-M0111).
//
// The checker met the module, which it does not know: `unknown statement
// type: *ast.ModuleDeclaration`, with the fallback code and the name of a
// type of the compiler. The splice of the library met the import and
// refused it in one line, `import: unsupported module "cmp"`, with no code
// and no place. A file given to a command took that way when it imported
// no package by path, so `oak vet`, `oak build`, `oak run` and `oak prove`
// said the first of a file its directory builds; a file is loaded as a
// package now (WithFile), and the sources below are accepted as one.
func TestBareSourceHoldsNoPackage(t *testing.T) {
	const nested = "module m {\n  pub g: (): u32 = u32(42)\n}\n\nmain: (): i32 = i32_bits_u32(m.g())\n"
	const imported = "import(\"cmp\")\n\nmain: (): i32 = cmp.is_equal(.Equal) ? 42 | 1\n"
	for _, c := range []struct {
		name, source, code string
		line, column       int
		// asFile says that the same text is accepted as a file given alone.
		asFile bool
	}{
		{"nested module", nested, CodeBareSource, 1, 8, true},
		{"package import", imported, CodeBareSource, 1, 1, true},
		{"bound package import", "geo := import(\"cmp\")\n\nmain: (): i32 = geo.is_equal(.Equal) ? 42 | 1\n", CodeBareSource, 1, 8, true},
		{"bound bootstrap import", "s := import(std)\n\nmain: (): i32 = 42\n", CodeImportPlacement, 1, 6, false},
	} {
		t.Run(c.name, func(t *testing.T) {
			for _, comp := range []Compilation{
				New().WithSource("bare.oak", c.source),
				// The files `oak test` joins are one bare source.
				New().WithSource("bare.oak", c.source).WithJoinedFiles(),
			} {
				_, err := comp.Check().Get()
				var rejected *DiagnosticError
				if !errors.As(err, &rejected) || rejected.Phase != "modules" {
					t.Fatalf("want a rejection by the modules phase, got %v", err)
				}
				var refusals []*diagnostic.Diagnostic
				for _, d := range rejected.Diagnostics {
					if d.Severity == diagnostic.SeverityError {
						refusals = append(refusals, d)
					}
				}
				if len(refusals) != 1 {
					t.Fatalf("want one error, got %d: %v", len(refusals), err)
				}
				d := refusals[0]
				if d.Code != c.code || d.File != "bare.oak" || int(d.Range.Start.Line)+1 != c.line || int(d.Range.Start.Character)+1 != c.column {
					t.Errorf("%s at %s:%d:%d, want %s at bare.oak:%d:%d: %v", d.Code, d.File, d.Range.Start.Line+1, d.Range.Start.Character+1, c.code, c.line, c.column, err)
				}
			}
			// The same text as a file given alone is the root package of
			// one file, which the loader loads.
			path := filepath.Join(t.TempDir(), "bare.oak")
			if err := os.WriteFile(path, []byte(c.source), 0o644); err != nil {
				t.Fatal(err)
			}
			_, err := New().WithFile(path, c.source).Check().Get()
			if c.asFile && err != nil {
				t.Errorf("as a file given alone: %v", err)
			}
			if !c.asFile {
				var rejected *DiagnosticError
				if !errors.As(err, &rejected) || len(rejected.Diagnostics) == 0 || rejected.Diagnostics[0].Code != c.code {
					t.Errorf("as a file given alone: want %s, got %v", c.code, err)
				}
			}
		})
	}
}

// The refusal quotes the name of the module and the path of the import as
// the program wrote them (docs/spec/15-diagnostics.md section 4): a name
// that holds the sequence an internal name is made with is not decoded
// into a member of a package the program does not have.
func TestBareSourceRefusalQuotesWhatTheProgramWrote(t *testing.T) {
	for source, want := range map[string]string{
		"module a__b {\n  pub g: (): u32 = u32(1)\n}\n\nmain: (): i32 = 0\n":                         "1:8: the nested module a__b is a package",
		"import(\"example.com/a__b\")\n\nmain: (): i32 = 0\n":                                        "1:1: import \"example.com/a__b\" names a package",
		"x := import(\"example.com/a__b\")\n\nmain: (): i32 = 0\n":                                   "1:6: import \"example.com/a__b\" names a package",
		"module deep {\n  module a__b {\n    pub g: (): u32 = u32(1)\n  }\n}\n\nmain: (): i32 = 0\n": "1:8: the nested module deep is a package",
	} {
		_, err := New().WithSource("bare.oak", source).Check().Get()
		if err == nil {
			t.Errorf("accepted:\n%s", source)
			continue
		}
		text := err.Error()
		if !strings.Contains(text, "error["+CodeBareSource+"]: bare.oak:"+want) {
			t.Errorf("want %s at bare.oak:%s, got\n%s", CodeBareSource, want, text)
		}
		if strings.Contains(text, "a.b") {
			t.Errorf("the rejection holds a.b, which the program did not write:\n%s", text)
		}
	}
}
