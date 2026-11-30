package compiler

import (
	"reflect"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/token"
)

// Diagnostics about syntax the compiler generated (compiler/generated.go,
// docs/spec/15-diagnostics.md section 10): each is at the clause of the
// program that asked for the code, and says what was generated.

// Programs that ask for generated code, one for each generator.
var generatedPrograms = map[string]string{
	"derive": "P: type = struct { x: u32, y: u32 }\n\n" +
		"p_equal: (a: P, b: P): Bool = derive.equal\n" +
		"p_hash: (v: P): u64 = derive.hash\n\n" +
		"main: (): i32 {\n  p: P = P { x: 1, y: 2 }\n  p_equal(p, p) && p_hash(p) == p_hash(p) ? 0 | 1\n}\n",
	"codec": "import(std)\n\n" +
		"Inner: type = struct { a: i32, b: Bool }\n\n" +
		"read: (src: []u8): Result[Inner, JsonDecodeError] = decode[Inner, Json](src)\n\n" +
		"write: (v: Inner, out: [*]u8): Result[u32, JsonError] = encode[Inner, Json](v, out)\n\n" +
		"main: (): i32 = 0\n",
	"protocol": "Door: protocol = {\n  initial Closed\n  open(key: u8): Closed -> Opened when key == u8(7)\n  shut(key: u8): Opened -> Closed\n}\n\n" +
		"main: (): i32 = 0\n",
	"literals": "Http: literals = {\n  \"GET \", \"POST \", \"PUT \", \"DELETE \"\n}\n\n" +
		"main: (): i32 = 0\n",
}

// eachToken calls visit on every token of a syntax tree.
func eachToken(value reflect.Value, visit func(*token.Token)) {
	switch value.Kind() {
	case reflect.Ptr, reflect.Interface:
		if !value.IsNil() {
			eachToken(value.Elem(), visit)
		}
	case reflect.Struct:
		if value.Type() == tokenStructType {
			if value.CanAddr() {
				visit(value.Addr().Interface().(*token.Token))
			}
			return
		}
		for _, i := range tokenFields(value.Type()) {
			eachToken(value.Field(i), visit)
		}
	case reflect.Slice:
		for i := 0; i < value.Len(); i++ {
			eachToken(value.Index(i), visit)
		}
	case reflect.Map:
		iter := value.MapRange()
		for iter.Next() {
			eachToken(iter.Value(), visit)
		}
	}
}

// A generator that makes syntax without saying what it is for goes around
// the helper: its tokens are the builder's, which have no line, and no
// record. Every such token of a checked program has one.
func TestGeneratedSyntaxSaysWhatItIsFor(t *testing.T) {
	for name, source := range generatedPrograms {
		t.Run(name, func(t *testing.T) {
			model, err := New().WithSource("main.oak", source).SemanticModel().Get()
			if err != nil {
				t.Fatalf("the program does not check: %v", err)
			}
			tree := model.Tree
			builders, unrecorded := 0, map[string]int{}
			for _, stmt := range tree.Root.Statements {
				eachToken(reflect.ValueOf(stmt), func(tok *token.Token) {
					// A builder's token has no line. A literal set's
					// tables and its kernel are parsed text, known by the
					// context the generator stamps them with.
					built := tok.Synthetic && tok.Line <= 0 && tok.SemanticContext != ""
					parsed := strings.HasSuffix(tok.SemanticContext, "Literals") || strings.HasSuffix(tok.SemanticContext, "LiteralsKernel")
					if !built && !parsed {
						return
					}
					builders++
					if tok.Generated == nil {
						unrecorded[tok.SemanticContext]++
					}
				})
			}
			if builders == 0 {
				t.Fatal("the program has no generated syntax")
			}
			for context, count := range unrecorded {
				t.Errorf("%d tokens of the generated %s say nothing of what they were generated for", count, context)
			}
		})
	}
}

// checkedDiagnosticsOf checks a program and returns its diagnostics.
func checkedDiagnosticsOf(t *testing.T, comp Compilation) []*diagnostic.Diagnostic {
	t.Helper()
	_, diagnostics, _ := checkedDiagnostics(t, comp)
	return diagnostics
}

func diagnosticThatSays(t *testing.T, diagnostics []*diagnostic.Diagnostic, code, text string) *diagnostic.Diagnostic {
	t.Helper()
	var rendered []string
	for _, d := range diagnostics {
		if d.Code == code && strings.Contains(d.Title, text) {
			return d
		}
		rendered = append(rendered, d.PlainText())
	}
	t.Fatalf("no %s that says %q in:\n%s", code, text, strings.Join(rendered, "\n"))
	return nil
}

func hasNote(d *diagnostic.Diagnostic, text string) bool {
	for _, advice := range d.Advice {
		if advice.Kind == diagnostic.AdviceNote && advice.Message == text {
			return true
		}
	}
	return false
}

// The body derived for `derive.hash` widens each field to u64, which the
// checker refuses for a signed field. The error was printed as
// `__derive_hash_S:1:1: cannot widen i32 to u64`, in a file named after a
// function nobody wrote. It is at the clause.
func TestAnErrorInADerivedBodyIsAtTheClause(t *testing.T) {
	const source = "S: type = struct { x: i32 }\n" +
		"s_hash: (v: S): u64 = derive.hash\n\n" +
		"main: (): i32 = s_hash(S { x: 1 }) == u64(0) ? 0 | 1\n"
	d := diagnosticThatSays(t, checkedDiagnosticsOf(t, New().WithSource("main.oak", source)), "OAK-T0000", "cannot widen i32 to u64")
	if d.File != "" || d.Range.Start.Line != 1 || d.Range.Start.Character != 22 || d.Range.End.Character != 33 {
		t.Errorf("the error is at %v in %q, want `derive.hash` on line 2: %s", d.Range, d.File, d.PlainText())
	}
	if !hasNote(d, "in the code the compiler generated for derive.hash of S") {
		t.Errorf("the error does not say what was generated: %s", d.PlainText())
	}
	if strings.Contains(d.PlainText(), "__derive") {
		t.Errorf("the error names the generated function: %s", d.PlainText())
	}
}

// The reader generated for `decode[Inner, Json]` has a loop without a
// static bound. The warning named `__oak_json_read_Inner` and no place.
func TestAWarningInAGeneratedReaderIsAtTheCall(t *testing.T) {
	d := diagnosticThatSays(t, checkedDiagnosticsOf(t, New().WithSource("main.oak", generatedPrograms["codec"])), "OAK-D0103", "the JSON reader of Inner")
	if d.Title != "loop in the JSON reader of Inner has no statically evident bound" {
		t.Errorf("the warning reads %q", d.Title)
	}
	line := strings.Split(generatedPrograms["codec"], "\n")[d.Range.Start.Line]
	if d.File != "" || !strings.HasPrefix(line[d.Range.Start.Character:], "decode[Inner, Json]") {
		t.Errorf("the warning is at %v in %q, want the call `decode[Inner, Json](src)`: %s", d.Range, d.File, d.PlainText())
	}
	if !hasNote(d, "in the code the compiler generated for the JSON reader of Inner") {
		t.Errorf("the warning does not say what was generated: %s", d.PlainText())
	}
}

// The kernel of a literal set is the text of stdlib/literals.oak. Its
// loops were reported in a file named `LiteralsKernel`.
func TestTheLiteralsKernelIsItsLibraryFile(t *testing.T) {
	kernel := 0
	for _, d := range checkedDiagnosticsOf(t, New().WithSource("main.oak", generatedPrograms["literals"])) {
		if !strings.Contains(d.Title, "literals_") {
			continue
		}
		kernel++
		if d.File != libraryFilePrefix+"literals.oak" || !d.HasPosition() {
			t.Errorf("a diagnostic of the kernel is not in %sliterals.oak: %s", libraryFilePrefix, d.PlainText())
		}
	}
	if kernel == 0 {
		t.Fatal("the kernel has no diagnostic")
	}
}
