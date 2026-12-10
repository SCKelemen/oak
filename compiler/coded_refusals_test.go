package compiler

import (
	"errors"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/typechecker"
)

// rejectionOf is the diagnostic rejection a stage ends in. A refusal that
// is a plain error fails the test: it has no code, no place, and nothing
// for an editor to show.
func rejectionOf(t *testing.T, stage string, err error) *DiagnosticError {
	t.Helper()
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) {
		t.Fatalf("%s: want a rejection with diagnostics, got %v", stage, err)
	}
	return rejected
}

// A source file that is not valid UTF-8 was `source failed: source is not
// valid UTF-8 at byte offset 24`: one line with no code and no place. It is
// a diagnostic at the first byte that is not UTF-8, with the code the
// package loader prints for a file of a package (TestInvalidUTF8IsAtItsByte).
func TestInvalidUTF8InASingleFileIsADiagnostic(t *testing.T) {
	const text = "main: (): i32 {\n  // caf\xe9\n  0\n}\n"
	comp := New().WithSource("given/bad.oak", text)
	for stage, err := range map[string]error{
		"Parse": comp.Parse().Err(),
		"Check": comp.Check().Err(),
		"EmitC": comp.EmitC().Err(),
	} {
		rejected := rejectionOf(t, stage, err)
		if rejected.Phase != "source" || len(rejected.Diagnostics) != 1 {
			t.Fatalf("%s: want one diagnostic of the source phase, got:\n%v", stage, err)
		}
		d := rejected.Diagnostics[0]
		if err := d.Validate(); err != nil {
			t.Errorf("%s: invalid diagnostic: %v", stage, err)
		}
		if d.Code != CodeSourceEncoding || d.Category != diagnostic.CategorySource {
			t.Errorf("%s: %s [%s], want %s of the source family", stage, d.Code, d.Category, CodeSourceEncoding)
		}
		if d.File != "given/bad.oak" || d.Range.Start.Line != 1 || d.Range.Start.Character != 8 {
			t.Errorf("%s: at %v in %q, want line 2, column 9 of given/bad.oak", stage, d.Range, d.File)
		}
		if want := "source failed:\nerror[OAK-S0501]: given/bad.oak:2:9: source is not valid UTF-8 at byte offset 24"; err.Error() != want {
			t.Errorf("%s: rendered\n%v\nwant\n%s", stage, err, want)
		}
	}
}

// A declaration under a name the spliced standard library declares was
// `import: declaration "Option" conflicts with a standard library export`.
// The library's names are in scope unqualified and Oak has no shadowing
// (docs/spec/83-modules.md section 9), so it is a repeated binding, at the
// name that repeats.
func TestADeclarationThatRepeatsALibraryNameIsADiagnostic(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		line, column int // 1-based
	}{
		{"Option", "import(std)\n\nOption: type = Present | Absent\n\nmain: (): i32 = 0\n", 3, 1},
		{"ascii_lower", "import(std)\nascii_lower: (n: u8): u8 = n\nmain: (): i32 = 0\n", 2, 1},
		{"Ordering", "import(std)\nmain: (): i32 = 0\nOrdering: i32 = 1\n", 3, 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			err := New().WithSource("conflict.oak", tc.source).Check().Err()
			rejected := rejectionOf(t, "Check", err)
			if rejected.Phase != "typecheck" || len(rejected.Diagnostics) != 1 {
				t.Fatalf("want one diagnostic of the typecheck phase, got:\n%v", err)
			}
			d := rejected.Diagnostics[0]
			if err := d.Validate(); err != nil {
				t.Errorf("invalid diagnostic: %v", err)
			}
			if d.Code != typechecker.CodeRedeclared {
				t.Errorf("%s, want %s", d.Code, typechecker.CodeRedeclared)
			}
			if want := `declaration "` + tc.name + `" conflicts with a standard library export`; d.Title != want {
				t.Errorf("says %q, want %q", d.Title, want)
			}
			if d.Range.Start.Line+1 != tc.line || d.Range.Start.Character+1 != tc.column {
				t.Errorf("at %d:%d, want %d:%d: %s", d.Range.Start.Line+1, d.Range.Start.Character+1, tc.line, tc.column, d.PlainText())
			}
		})
	}
}

// A fluent builder call whose function belongs to a standard library
// package the program does not import was `fluent call .append_text:
// append_text belongs to the standard library package "strings"; add
// import("strings")`. It is a diagnostic at the name after the dot.
func TestAFluentCallWithoutItsImportIsADiagnostic(t *testing.T) {
	const source = "import(\"host\")\n\n" +
		"main: (): i32 {\n" +
		"  storage: [32]u8\n" +
		"  dst: [*]u8 = span(&storage)\n" +
		"  builder: TextBuilder = text_builder().append_text(dst, text_literal(\"n=\"))\n" +
		"  host.host_write_all(host.host_stdout(), text_literal(\"x\\n\"))\n" +
		"  i32_bits_u32(text_result_value(builder.finish_text()))\n" +
		"}\n"
	comp := New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": source})
	for stage, err := range map[string]error{
		"Check": comp.Check().Err(),
		"EmitC": comp.EmitC().Err(),
	} {
		rejected := rejectionOf(t, stage, err)
		if rejected.Phase != "modules" || len(rejected.Diagnostics) != 1 {
			t.Fatalf("%s: want one diagnostic of the modules phase, got:\n%v", stage, err)
		}
		d := rejected.Diagnostics[0]
		if err := d.Validate(); err != nil {
			t.Errorf("%s: invalid diagnostic: %v", stage, err)
		}
		if d.Code != CodeSugarImport {
			t.Errorf("%s: %s, want %s", stage, d.Code, CodeSugarImport)
		}
		if want := `fluent call .append_text: append_text belongs to the standard library package "strings"; add import("strings")`; d.Title != want {
			t.Errorf("%s: says %q, want %q", stage, d.Title, want)
		}
		line := strings.Split(source, "\n")[5]
		if d.File != "main.oak" || d.Range.Start.Line != 5 || d.Range.Start.Character != strings.Index(line, "append_text") {
			t.Errorf("%s: at %v in %q, want `append_text` on line 6 of main.oak: %s", stage, d.Range, d.File, d.PlainText())
		}
	}
}

// A program that names is_valid_utf8 loads the standard library's utf8
// package (docs/spec/70-strings.md section 8). Once a library package is
// loaded, a fluent builder call resolves through the packages and needs
// import("strings"), even though import(std) provides the flat spelling
// (docs/spec/83-modules.md section 9).
func TestAFluentCallBesideALoadedLibraryPackageIsADiagnostic(t *testing.T) {
	const source = `import(std)

main: (): i32 {
  input: [2]u8
  input[0] = u8(104)
  input[1] = u8(105)
  bytes: []u8 = view(&input)
  assert(is_valid_utf8(bytes))
  output: [16]u8
  written: u32 = 0
  true ? {
    destination: [*]u8 = span(&output)
    builder: TextBuilder = text_builder().append_u64(destination, u64(42))
    written = text_result_value(builder.finish_text())
  }
  written == u32(2) ? 42 | 1
}
`
	comp := New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": source})
	err := comp.Check().Err()
	rejected := rejectionOf(t, "Check", err)
	if rejected.Phase != "modules" || len(rejected.Diagnostics) != 1 {
		t.Fatalf("want one diagnostic of the modules phase, got:\n%v", err)
	}
	d := rejected.Diagnostics[0]
	if d.Code != CodeSugarImport {
		t.Errorf("Check: %s, want %s", d.Code, CodeSugarImport)
	}
	if want := `fluent call .append_u64: append_u64 belongs to the standard library package "strings"; add import("strings")`; d.Title != want {
		t.Errorf("says %q, want %q", d.Title, want)
	}
	line := strings.Split(source, "\n")[12]
	if d.File != "main.oak" || d.Range.Start.Line != 12 || d.Range.Start.Character != strings.Index(line, "append_u64") {
		t.Errorf("at %v in %q, want `append_u64` on line 13 of main.oak: %s", d.Range, d.File, d.PlainText())
	}
}

// A library-only package such as host sets PreludeCore but contributes no
// flat names, so import(std)'s flat prelude remains the route for generated
// sugar. Once a loaded package contributes a flat spelling (utf8 here), the
// same sugar is routed package-first and fails closed.
func TestLibraryNamesFlatPreludeOnlyWithoutFlatPackageNames(t *testing.T) {
	names := libraryNames{packages: true, flat: true}
	if got, err := names.resolve("finish_text"); err != nil || got != "finish_text" {
		t.Fatalf("resolve with only a library-only package = %q, %v, want the flat spelling", got, err)
	}
	names.internal = map[string]string{"utf8_valid": "utf8__utf8_valid"}
	if _, err := names.resolve("finish_text"); err == nil || !strings.Contains(err.Error(), `standard library package "strings"`) {
		t.Fatalf("resolve with a loaded flat package = %v, want the import(%q) diagnostic", err, "strings")
	}
	if got, err := names.resolve("utf8_valid"); err != nil || got != "utf8__utf8_valid" {
		t.Fatalf("resolve of a loaded package's flat name = %q, %v", got, err)
	}
}

// A derived codec generates calls of the library's functions by their flat
// names. Without the import of the package that owns one, the refusal was
// `JsonError belongs to the standard library package "json"; add
// import("json")`, about a name the program did not write. It is the same
// diagnostic as for a fluent call, at the clause that asked for the codec.
func TestGeneratedSugarWithoutItsImportIsADiagnostic(t *testing.T) {
	const source = "package main\n\n" +
		"import(\"strings\")\n\n" +
		"Point: type = struct { x: u32 }\n\n" +
		"main: (): i32 = {\n" +
		"  out: [64]u8\n" +
		"  dst: [*]u8 = span(&out)\n" +
		"  b: strings.TextBuilder = strings.text_builder()\n" +
		"  written: Result[u32, u8] = encode[Point, Json](Point { x: 4 }, dst)\n" +
		"  b.length == u32(0) ? 42 | 1\n" +
		"}\n"
	dir := writeTree(t, map[string]string{"oak.mod": "module example.com/app\n", "main.oak": source})
	err := New().WithPackageDir(dir).Check().Err()
	rejected := rejectionOf(t, "Check", err)
	if rejected.Phase != "modules" || len(rejected.Diagnostics) != 1 {
		t.Fatalf("want one diagnostic of the modules phase, got:\n%v", err)
	}
	d := rejected.Diagnostics[0]
	if d.Code != CodeSugarImport || !strings.Contains(d.Title, `belongs to the standard library package "json"; add import("json")`) {
		t.Errorf("want %s naming the import of json, got: %s", CodeSugarImport, d.PlainText())
	}
	line := strings.Split(source, "\n")[10]
	if !strings.HasSuffix(d.File, "main.oak") || d.Range.Start.Line != 10 || d.Range.Start.Character != strings.Index(line, "encode") {
		t.Errorf("at %v in %q, want the `encode` on line 11 of main.oak: %s", d.Range, d.File, d.PlainText())
	}
	if !hasNote(d, "in the code the compiler generated for the JSON writer of u32") {
		t.Errorf("the diagnostic does not say that the name is generated: %s", d.PlainText())
	}
}
