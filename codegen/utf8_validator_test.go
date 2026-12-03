package codegen

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/lowering"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// The runtime helper behind is_valid_utf8 calls the standard library's
// utf8.valid when the build carries the library's package, and is the C
// transliteration otherwise (docs/spec/70-strings.md section 8). The
// emitter used to decide which by looking for a function spelled like the
// library function's internal name, `utf8__valid`, and a program that
// declared one, which a file given alone could, had its own function called
// in the validator's place: the built program said that one ASCII byte is
// not UTF-8 where the interpreter and the provers said that it is
// (docs/notes/library-language-requests-2026-11.md, D39). The build names
// the validator now (SetUtf8Validator), and the emitter finds nothing by a
// spelling.
func TestEmitterNeverTakesAProgramsFunctionForTheValidator(t *testing.T) {
	const source = "utf8__valid: (s: []u8): Bool = false\nmain: (): i32 {\n  a: [1]u8 = [65]\n  is_valid_utf8(view(&a)) ? 1 | 0\n}\n"
	const call = "static inline Bool oak_is_valid_utf8(oak_view_u8 v) { return oak_utf8__valid( v ); }"
	const transliteration = "if (b0 == 0xF4)"
	emit := func(t *testing.T, named string) string {
		t.Helper()
		program := parser.New(scanner.New(source)).ParseProgram()
		tc := typechecker.New(object.NewEnvironment())
		tc.CheckProgram(program)
		generator := New("main", tc)
		generator.SetUtf8Validator(named)
		output, err := generator.Generate(lowering.LowerProgram(program, tc), tc)
		if err != nil {
			t.Fatal(err)
		}
		return output
	}
	// No package of the library in the build: the program's function is
	// the program's, and the helper is the transliteration.
	if output := emit(t, ""); strings.Contains(output, call) || !strings.Contains(output, transliteration) {
		t.Errorf("without the library's package the helper calls a function of the program:\n%s", helperLines(output))
	}
	// The build says which function is the library's: the helper calls it.
	if output := emit(t, "utf8__valid"); !strings.Contains(output, call) || strings.Contains(output, transliteration) {
		t.Errorf("with the validator named by the build the helper does not call it:\n%s", helperLines(output))
	}
	// A name the program does not declare is no function to call.
	if output := emit(t, "utf8__other"); strings.Contains(output, "oak_utf8__other") || !strings.Contains(output, transliteration) {
		t.Errorf("a validator the program does not hold was called:\n%s", helperLines(output))
	}
}

// helperLines are the lines of the emitted C that define or call the helper.
func helperLines(output string) string {
	var lines []string
	for _, line := range strings.Split(output, "\n") {
		if strings.Contains(line, "oak_is_valid_utf8") || strings.Contains(line, "utf8__") {
			lines = append(lines, line)
		}
	}
	return strings.Join(lines, "\n")
}
