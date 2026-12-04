package codegen

import (
	"regexp"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/lowering"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// A call the checker bound to a builtin that the emitter has no case for
// is written as a name of the emitter's own, which no generated C
// declares (docs/spec/90-backend.md section 8). It is never written as
// the callee was spelled: C looks a name up in the scope the emitter has
// written, and under a local `uint` that holds a function the call the
// checker had typed as the conversion became a call of the local, in a
// program whose every other reading is the conversion.
//
// The checker refuses each of these calls for the compiled lanes
// (typechecker.BuiltinWithoutLowering), so the programs are checked here
// as a command that generates no code checks them, and handed to the
// emitter all the same.
func TestABuiltinCallWithoutACaseIsNoCallOfAName(t *testing.T) {
	for _, c := range []struct{ name, builtin, source string }{
		{"no declaration of the name", "uint", "main: (): i32 {\n  y := uint(5)\n  0\n}\n"},
		{"int", "int", "main: (): i32 {\n  y := int(5)\n  0\n}\n"},
		{"ptr", "ptr", "main: (): i32 {\n  y := ptr(5)\n  0\n}\n"},
		{"uptr", "uptr", "main: (): i32 {\n  y := uptr(5)\n  0\n}\n"},
		{"under a local that holds a function", "uint", "main: (): i32 {\n  uint := fn(x: u32): u32 = x + 37\n  y := uint(5)\n  0\n}\n"},
		{"under a parameter that holds a function", "int", "run: (int: (i32) -> i32): int = int(5)\nmain: (): i32 = 0\n"},
		{"under a parameter that holds a scalar", "uint", "run: (uint: u32): uint = uint(5)\nmain: (): i32 = 0\n"},
	} {
		t.Run(c.name, func(t *testing.T) {
			p := parser.New(scanner.New(c.source))
			program := p.ParseProgram()
			if len(p.Errors()) > 0 {
				t.Fatalf("parser errors: %v", p.Errors())
			}
			checker := typechecker.New(object.NewEnvironment())
			checker.SetCompiledLaneChecks(false)
			checker.CheckProgram(program)
			if errs := checker.Errors(); len(errs) != 0 {
				t.Fatalf("the checker rejects the program: %v", errs)
			}
			code, err := New("main", checker).Generate(lowering.LowerProgram(program, checker), checker)
			if err != nil {
				t.Fatalf("Generate = %v, want C that holds the emitter's name for the call", err)
			}
			if name := FailClosedName(code); name != "OAK_UNSUPPORTED_BUILTIN_CALL" {
				t.Fatalf("the emitted C holds %q, want the name the emitter writes for a builtin's call it has no case for", name)
			}
			// The name stands for the whole call: nothing of the call is
			// written beside it.
			at := strings.Index(code, "OAK_UNSUPPORTED_BUILTIN_CALL")
			line := code[strings.LastIndex(code[:at], "\n")+1:]
			line, _, _ = strings.Cut(line, "\n")
			if !regexp.MustCompile(`(=|return)\s+OAK_UNSUPPORTED_BUILTIN_CALL\s*;`).MatchString(line) {
				t.Fatalf("the name does not stand for the call: %s", line)
			}
			if call := regexp.MustCompile(`\b` + c.builtin + `\s*\(`).FindString(code[at-len(line):]); call != "" {
				t.Fatalf("the emitted C calls the name as it was spelled (%q): %s", call, line)
			}
		})
	}
}
