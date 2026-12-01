package compiler

import (
	"errors"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/stdlib"
	"github.com/SCKelemen/oak/typechecker"
)

// A qualified import binds its alias and nothing else
// (docs/spec/83-modules.md sections 1 and 3.2). These tests pin that rule for
// standard library packages, whose exports once leaked into the importer
// unqualified through the library sugar's name resolution.

// interpretScopedMain checks a package and evaluates main() in the
// tree-walking interpreter.
func interpretScopedMain(t *testing.T, comp Compilation) int64 {
	t.Helper()
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if result := evaluator.Eval(model.Tree.Root, env); result != nil {
		if evalErr, isErr := result.(*object.Error); isErr {
			t.Fatalf("interpreter error evaluating the package: %s", evalErr.Message)
		}
	}
	call := parser.New(layout.New(scanner.New("main()"))).ParseProgram()
	result := evaluator.Eval(call, env)
	if evalErr, isErr := result.(*object.Error); isErr {
		t.Fatalf("interpreter error in main: %s", evalErr.Message)
	}
	integer, ok := result.(*object.Integer)
	if !ok {
		t.Fatalf("interpreter returned %s", result.Inspect())
	}
	return integer.Value
}

// expectBothBackends runs a package through the C backend and the
// interpreter and requires the same exit value from both.
func expectBothBackends(t *testing.T, files map[string]string, want int) {
	t.Helper()
	if _, present := files["oak.mod"]; !present {
		files["oak.mod"] = helloManifest
	}
	root := writeModule(t, files)
	comp := New().WithPackageDir(root)
	if got := interpretScopedMain(t, comp); got != int64(want) {
		t.Fatalf("interpreter returned %d, want %d", got, want)
	}
	code, abnormal := buildPackageAndRun(t, comp)
	if abnormal || code != want {
		t.Fatalf("compiled program exited (%d, abnormal=%v), want %d", code, abnormal, want)
	}
}

// packageDiagnostics compiles a package that must be rejected and returns
// the rejecting diagnostics.
func packageDiagnostics(t *testing.T, files map[string]string) *DiagnosticError {
	t.Helper()
	if _, present := files["oak.mod"]; !present {
		files["oak.mod"] = helloManifest
	}
	_, err := New().WithPackageDir(writeModule(t, files)).EmitC().Get()
	if err == nil {
		t.Fatal("expected a rejection, but the package compiled")
	}
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) {
		t.Fatalf("expected a DiagnosticError, got: %v", err)
	}
	return rejected
}

// findDiagnostic returns the first diagnostic with the code, or nil.
func findDiagnostic(rejected *DiagnosticError, code string) *diagnostic.Diagnostic {
	for _, d := range rejected.Diagnostics {
		if d.Code == code {
			return d
		}
	}
	return nil
}

// adviceText joins a diagnostic's notes and help.
func adviceText(d *diagnostic.Diagnostic) string {
	var parts []string
	for _, advice := range d.Advice {
		parts = append(parts, advice.Message)
	}
	return strings.Join(parts, "\n")
}

// expectUnqualifiedMember asserts OAK-M0117 at the given 1-based line and
// column, with every fragment in its title.
func expectUnqualifiedMember(t *testing.T, files map[string]string, phase string, line, column int, fragments ...string) *diagnostic.Diagnostic {
	t.Helper()
	rejected := packageDiagnostics(t, files)
	d := findDiagnostic(rejected, CodeUnqualifiedMember)
	if d == nil {
		t.Fatalf("expected %s, got: %v", CodeUnqualifiedMember, rejected)
	}
	if err := d.Validate(); err != nil {
		t.Fatalf("invalid diagnostic: %v", err)
	}
	if rejected.Phase != phase {
		t.Fatalf("%s reported in phase %q, want %q", CodeUnqualifiedMember, rejected.Phase, phase)
	}
	if got := d.Range.Start; int(got.Line)+1 != line || int(got.Character)+1 != column {
		t.Fatalf("%s located at %d:%d, want %d:%d", CodeUnqualifiedMember, got.Line+1, got.Character+1, line, column)
	}
	if filepath.Base(d.File) != "main.oak" {
		t.Fatalf("%s names file %q, want main.oak", CodeUnqualifiedMember, d.File)
	}
	for _, fragment := range fragments {
		if !strings.Contains(d.Title, fragment) {
			t.Fatalf("%s title %q lacks %q", CodeUnqualifiedMember, d.Title, fragment)
		}
	}
	return d
}

// The reproduction: with bytes imported, a bare range_fits compiled and ran
// (`oak run main.oak` exited 42). It must be rejected, located, and told what
// to write.
func TestE2EModulesQualifiedImportBindsOnlyTheAlias(t *testing.T) {
	// The single-file route of `oak run` and `oak build` (internal/pkgargs)
	// is a one-file package under a package's import rules. Nothing in the
	// reproduction uses the import through its qualifier, so it stops at
	// the unused import, as a package directory that holds it does
	// (import_rules.go).
	const reproduction = `package main
import("bytes")
main: (): i32 { range_fits(u32(4), u32(1), u32(2)) ? 42 | 1 }
`
	_, err := New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": reproduction}).EmitC().Get()
	var session *DiagnosticError
	if !errors.As(err, &session) || findDiagnostic(session, CodeImportAlias) == nil {
		t.Fatalf("the reproduction must be rejected with %s, got: %v", CodeImportAlias, err)
	}
	if _, err := New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": reproduction}).Check().Get(); err == nil {
		t.Fatal("the reproduction passed the checker the interpreter runs behind")
	}
	// A session imports before it uses, and there the bare name is what is
	// wrong with the reproduction.
	_, err = New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": reproduction}).WithImportsBeforeUse().EmitC().Get()
	if !errors.As(err, &session) || findDiagnostic(session, CodeUnqualifiedMember) == nil {
		t.Fatalf("in a session the reproduction must be rejected with %s, got: %v", CodeUnqualifiedMember, err)
	}
	// And so it is on the single-file route once the import is used
	// through its qualifier.
	_, err = New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": `package main
import("bytes")
main: (): i32 { range_fits(u32(4), u32(1), u32(2)) ? 42 | (bytes.range_fits(u32(4), u32(1), u32(2)) ? 1 | 2) }
`}).EmitC().Get()
	if !errors.As(err, &session) || findDiagnostic(session, CodeUnqualifiedMember) == nil {
		t.Fatalf("with the import in use, the bare name must be rejected with %s, got: %v", CodeUnqualifiedMember, err)
	}

	// A package build, where the import is used through its qualifier.
	d := expectUnqualifiedMember(t, map[string]string{"main.oak": `package main
import("bytes")
main: (): i32 { range_fits(u32(4), u32(1), u32(2)) ? 42 | (bytes.range_fits(u32(4), u32(1), u32(2)) ? 1 | 2) }
`}, "typecheck", 3, 17, "range_fits is not in scope", "package bytes", "write bytes.range_fits")
	if advice := adviceText(d); !strings.Contains(advice, "section 3.4") || !strings.Contains(advice, `{ range_fits } := import("bytes")`) {
		t.Fatalf("advice does not explain the rule and the selective form: %q", advice)
	}

	// The alias the importer chose is the spelling that is in scope.
	expectUnqualifiedMember(t, map[string]string{"main.oak": `package main
b := import("bytes")
main: (): i32 { range_fits(u32(4), u32(1), u32(2)) ? 42 | (b.range_fits(u32(4), u32(1), u32(2)) ? 1 | 2) }
`}, "typecheck", 3, 17, "write b.range_fits")

	// A type position: the checker reads an unknown type name in a signature
	// as a nominal type declared elsewhere, so the loader's rule decides it.
	expectUnqualifiedMember(t, map[string]string{"main.oak": `package main
import("bytes")
describe: (e: RangeError): i32 { 1 }
main: (): i32 { bytes.range_fits(u32(4), u32(1), u32(2)) ? 42 | 1 }
`}, "modules", 3, 15, "RangeError is not in scope", "write bytes.RangeError")

	// A record field and a return type are type positions too.
	expectUnqualifiedMember(t, map[string]string{"main.oak": `package main
import("bytes")
Holder: type = struct { last: RangeError }
main: (): i32 { bytes.range_fits(u32(4), u32(1), u32(2)) ? 42 | 1 }
`}, "modules", 3, 31, "write bytes.RangeError")
	expectUnqualifiedMember(t, map[string]string{"main.oak": `package main
import("buffer")
fresh: (): Cursor { buffer.Cursor { head: u32(0), tail: u32(0) } }
main: (): i32 { fresh().head == u32(0) ? 42 | 1 }
`}, "modules", 3, 12, "write buffer.Cursor")

	// The flat compatibility spelling is the generated sugar's route, not a
	// name a program can write.
	rejected := packageDiagnostics(t, map[string]string{"main.oak": `package main
import("bytes")
main: (): i32 { bytes_range_fits(u32(4), u32(1), u32(2)) ? 42 | (bytes.range_fits(u32(4), u32(1), u32(2)) ? 1 | 2) }
`})
	if findDiagnostic(rejected, typechecker.CodeUndefinedName) == nil {
		t.Fatalf("a compatibility spelling resolved from source text: %v", rejected)
	}
}

// A package the importer did not import is not in scope either, even when
// the build loads it for another package. The name stays unbound and the
// diagnostic names the import to add.
func TestE2EModulesTransitiveExportsStayOutOfScope(t *testing.T) {
	rejected := packageDiagnostics(t, map[string]string{"main.oak": `package main
import("endian")
main: (): i32 {
  data: [2]u8
  ok: Bool = range_fits(u32(4), u32(1), u32(2))
  word: Result[u16, endian.Error] = endian.read_u16_le(view(&data), u32(0))
  ok ? 42 | 1
}
`})
	if findDiagnostic(rejected, CodeUnqualifiedMember) != nil {
		t.Fatalf("bytes is not imported by the root package, yet its member was offered as in scope: %v", rejected)
	}
	d := findDiagnostic(rejected, typechecker.CodeUndefinedName)
	if d == nil {
		t.Fatalf("expected an unbound name, got: %v", rejected)
	}
	if advice := adviceText(d); !strings.Contains(advice, `import("bytes")`) || !strings.Contains(advice, "bytes.range_fits") {
		t.Fatalf("advice does not name the import to add: %q", advice)
	}
}

// The rule is the module system's, not the standard library's: a member of
// any imported package is reported the same way.
func TestE2EModulesUnqualifiedUserPackageMember(t *testing.T) {
	expectUnqualifiedMember(t, map[string]string{
		"geometry/geometry.oak": `package geometry
pub area: (w: u32, h: u32): u32 = w * h
`,
		"main.oak": `package main
geo := import("example.com/hello/geometry")
main: (): i32 { area(u32(6), u32(7)) == geo.area(u32(6), u32(7)) ? 42 | 1 }
`}, "typecheck", 3, 17, "package example.com/hello/geometry", "write geo.area")
}

// withStdlibFixture registers a standard-library-shaped package for one test.
// The export table is begun again on entry and exit so no other test sees it.
func withStdlibFixture(t *testing.T, path, source string) {
	t.Helper()
	if _, exists := stdlib.Packages[path]; exists {
		t.Fatalf("standard library already has a package %q", path)
	}
	stdlib.Packages[path] = source
	stdlibExports = &stdlibExportTable{}
	t.Cleanup(func() {
		delete(stdlib.Packages, path)
		stdlibExports = &stdlibExportTable{}
	})
}

// A library package exporting min, max and abs: the names of float
// intrinsics. Each member returns a value no intrinsic could.
const captureFixture = `package capture

pub min: (a: f64, b: f64): f64 = 1000.0
pub max: (a: f64, b: f64): f64 = 2000.0
pub abs: (a: f64): f64 = 3000.0
pub len: (a: f64): u32 = u32(4000)
`

// Importing a package that exports min, max, abs and len leaves the bare
// names meaning the compiler's builtins, in the importer and in every other
// loaded package; the package's own members are reached by qualifier.
func TestE2EModulesBuiltinsAreNotCapturedByImportedExports(t *testing.T) {
	withStdlibFixture(t, "capture", captureFixture)
	expectBothBackends(t, map[string]string{"main.oak": `package main
import("capture")
import("bytes")

main: (): i32 {
  data: [3]u8
  score: i32 = 0
  score = min(1.5, 2.5) == 1.5 ? score + 1 | score
  score = max(1.5, 2.5) == 2.5 ? score + 1 | score
  score = abs(-1.5) == 1.5 ? score + 1 | score
  score = len(data) == u32(3) ? score + 1 | score
  score = capture.min(1.5, 2.5) == 1000.0 ? score + 10 | score
  score = capture.max(1.5, 2.5) == 2000.0 ? score + 10 | score
  score = capture.abs(-1.5) == 3000.0 ? score + 10 | score
  score = capture.len(1.5) == u32(4000) ? score + 4 | score
  score = bytes.range_fits(len(data), u32(1), u32(2)) ? score + 4 | score
  score
}
`}, 42)
}

// A package that exists but is not imported reserves nothing: the builtins
// keep working in a program that imports some other library package.
func TestE2EModulesUnimportedExportsReserveNothing(t *testing.T) {
	withStdlibFixture(t, "capture", captureFixture)
	expectBothBackends(t, map[string]string{"main.oak": `package main
import("bytes")

main: (): i32 {
  data: [3]u8
  score: i32 = 0
  score = min(1.5, 2.5) == 1.5 ? score + 10 | score
  score = max(1.5, 2.5) == 2.5 ? score + 10 | score
  score = abs(-1.5) == 1.5 ? score + 10 | score
  score = bytes.range_fits(len(data), u32(1), u32(2)) ? score + 12 | score
  score
}
`}, 42)
}

// A program's own declarations, locals and types coexist with the members
// of the packages it imports: the members are qualified, so nothing is
// ambiguous and nothing is reserved.
func TestE2EModulesDeclarationsCoexistWithImportedExports(t *testing.T) {
	expectBothBackends(t, map[string]string{"main.oak": `package main
import("bytes")

RangeError: type = | Local
range_fits: (length: u32): Bool = length == u32(7)
find: (): u32 = u32(5)

classify: (e: RangeError): u32 = e ? | .Local => u32(3)

main: (): i32 {
  data: [2]u8
  data[0] = u8(4)
  data[1] = u8(2)
  src: []u8 = view(&data)
  equal: Bool = bytes.equal(src, src)
  compare: u32 = find()
  index: Option[u32] = bytes.find(src, u8(2))
  at: u32 = index ? | .Some(i) => i | .None => u32(99)
  local: RangeError = .Local
  equal && range_fits(u32(7)) && !range_fits(u32(2)) && bytes.range_fits(u32(2), u32(1), u32(1)) && compare == u32(5) && at == u32(1) && classify(local) == u32(3) ? 42 | 1
}
`}, 42)
}

// Two imported packages may export the same short name; each is reached by
// its qualifier, and the bare name is reported with both spellings.
func TestE2EModulesTwoPackagesExportOneName(t *testing.T) {
	expectBothBackends(t, map[string]string{"main.oak": `package main
import("bitset")
import("buffer")

bit_code: (e: bitset.Error): u32 = e ? | .StorageTooSmall => u32(1) | .BitOutOfRange => u32(20)
queue_code: (e: buffer.Error): u32 = e ? | .Full => u32(2) | .InsufficientData => u32(22)

main: (): i32 {
  a: bitset.Error = .BitOutOfRange
  b: buffer.Error = .InsufficientData
  bit_code(a) + queue_code(b) == u32(42) ? 42 | 1
}
`}, 42)
	expectUnqualifiedMember(t, map[string]string{"main.oak": `package main
import("bitset")
import("buffer")

code: (e: Error): u32 = u32(1)

main: (): i32 {
  a: bitset.Error = .BitOutOfRange
  b: buffer.Error = .InsufficientData
  42
}
`}, "modules", 5, 11, "packages bitset and buffer export it", "write bitset.Error or buffer.Error")
}

// Compiler-generated sugar still reaches the library by its internal route:
// a derived codec, a text literal, the fluent builder and derived formatting
// compile in a program whose own names would have collided with a leak, and
// the sugar's flat names stay unwritable from source.
func TestE2EModulesLibrarySugarKeepsItsInternalRoute(t *testing.T) {
	expectBothBackends(t, map[string]string{"main.oak": `package main

import("json")
import("strings")
import("buffer")

Point: type = struct { x: u32, y: u32 }
show: (v: Point, dst: [*]u8): Result[u32, strings.TextError] = derive.format

range_fits: (): Bool = true
equal: (): u32 = u32(7)

main: (): i32 = {
  out: [64]u8
  dst: [*]u8 = span(&out)
  written: Result[u32, json.JsonError] = encode[Point, Json](Point { x: 4, y: 2 }, dst)
  b: strings.TextBuilder = strings.text_builder()
  b = b.append_text(dst, text_literal("ok"))
  shown: Result[u32, strings.TextError] = show(Point { x: 4, y: 2 }, dst)
  rendered: u32 = shown ? | .Ok(n) => n | .Err(e) => u32(0)
  raw: buffer.Builder = buffer.builder()
  raw = raw.append_byte(dst, u8(9))
  json.json_result_ok(written) && json.json_result_value(written) == u32(13) && b.length == u32(2) && rendered == u32(20) && raw.length == u32(1) && range_fits() && equal() == u32(7) ? 42 | 1
}
`}, 42)

	expectUnqualifiedMember(t, map[string]string{"main.oak": `package main

import("json")

Point: type = struct { x: u32 }

main: (): i32 = {
  out: [64]u8
  dst: [*]u8 = span(&out)
  written: Result[u32, json.JsonError] = encode[Point, Json](Point { x: 4 }, dst)
  json_result_ok(written) ? 42 | 1
}
`}, "typecheck", 11, 3, "write json.json_result_ok")
}

// The explicit legacy flat view is unchanged: import(std) keeps its
// unqualified names (docs/spec/83-modules.md section 9), alone and beside a
// qualified import of the same library.
func TestE2EModulesFlatPreludeUnchanged(t *testing.T) {
	expectBothBackends(t, map[string]string{"main.oak": `package main
import(std)

main: (): i32 { bytes_range_fits(u32(4), u32(1), u32(2)) ? 42 | 1 }
`}, 42)
	expectBothBackends(t, map[string]string{"main.oak": `package main
import(std)
import("bytes")

main: (): i32 { bytes_range_fits(u32(4), u32(1), u32(2)) == bytes.range_fits(u32(4), u32(1), u32(2)) ? 42 | 1 }
`}, 42)
}

// An import path that names no standard library package says so, and points
// at the port mechanism rather than at a two-package library.
func TestE2EModulesMissingStandardLibraryPackageNote(t *testing.T) {
	rejected := packageDiagnostics(t, map[string]string{"main.oak": `package main
import("io")
main: (): i32 { 42 }
`})
	d := findDiagnostic(rejected, CodeImportUnresolvable)
	if d == nil {
		t.Fatalf("expected %s, got: %v", CodeImportUnresolvable, rejected)
	}
	advice := adviceText(d)
	if strings.Contains(advice, "only the bootstrap standard library") {
		t.Fatalf("stale note: %q", advice)
	}
	if !strings.Contains(advice, `no package "io"`) || !strings.Contains(advice, "replace io => iosim") {
		t.Fatalf("note does not explain the missing package and the port mechanism: %q", advice)
	}
}

// No standard library package relies on another package's members being in
// scope unqualified: imported alone, each package checks without an unbound
// name. (A package that needs a target or a realization may fail for its own
// reasons; only unbound-name diagnostics are asserted here.) The program
// imports the package and uses nothing of it, which only a session may do
// (WithImportsBeforeUse): without the waiver each program would stop at its
// unused import, before the package is checked.
func TestE2EStdlibPackagesQualifyTheirReferences(t *testing.T) {
	paths := make([]string, 0, len(stdlib.Packages))
	for path := range stdlib.Packages {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	for _, path := range paths {
		source := "package main\nimport(\"" + path + "\")\nmain: (): i32 { 42 }\n"
		_, err := New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": source}).WithImportsBeforeUse().Check().Get()
		if err == nil {
			continue
		}
		t.Logf("import(%q) does not check alone: %.200s", path, err.Error())
		var rejected *DiagnosticError
		if !errors.As(err, &rejected) {
			if strings.Contains(err.Error(), "belongs to the standard library package") {
				t.Errorf("import(%q): %v", path, err)
			}
			continue
		}
		for _, code := range []string{CodeUnqualifiedMember, typechecker.CodeUndefinedName, typechecker.CodeUnknownType} {
			if d := findDiagnostic(rejected, code); d != nil {
				t.Errorf("import(%q): %s: %s", path, code, d.Title)
			}
		}
	}
}
