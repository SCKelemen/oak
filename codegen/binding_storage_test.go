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

// A compilation that lowers for the code generator refuses a binding of
// `()` and a binding of an anonymous record shape while it checks types
// (docs/spec/90-backend.md section 5b). The backend keeps its own guard for
// a tree that was checked without that restriction, as these are: it
// refuses the binding by name instead of declaring a `void`, or an `i32`,
// that the C compiler then refuses (section 6a).
func TestBindingWithoutStorageIsRefusedByTheBackend(t *testing.T) {
	const bump = `calls: i32 = 0

bump: (): () {
  calls = calls + 1
}

`
	for _, tc := range []struct{ name, source, want string }{
		{"unit result", bump + `main: (): i32 {
  x := bump()
  calls
}
`, "codegen: 8:3: x has type (), which has no storage for the C backend to declare"},
		{"unit annotated", bump + `main: (): i32 {
  x: () = bump()
  calls
}
`, "codegen: 8:3: x has type (), which has no storage for the C backend to declare"},
		{"array of unit", bump + `main: (): i32 {
  xs := [bump(), bump()]
  calls
}
`, "codegen: 8:3: xs has type []()"},
		{"unit global", `g: ()

main: (): i32 {
  0
}
`, "codegen: 1:1: g has type ()"},
		{"anonymous record", `main: (): i32 {
  p := { a: u8(40), b: u8(2) }
  i32(p.a) + i32(p.b)
}
`, "codegen: 2:3: p is bound to an anonymous record, which the C backend has no layout for"},
		{"anonymous record annotated", `main: (): i32 {
  p: { a: u8, b: u8 } = { a: u8(40), b: u8(2) }
  i32(p.a) + i32(p.b)
}
`, "codegen: 2:3: p is bound to an anonymous record"},
		{"anonymous record global", `g := { a: u8(40), b: u8(2) }

main: (): i32 {
  i32(g.a) + i32(g.b)
}
`, "codegen: 1:1: g is bound to an anonymous record"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p := parser.New(scanner.New(tc.source))
			program := p.ParseProgram()
			if len(p.Errors()) > 0 {
				t.Fatalf("parser errors: %v", p.Errors())
			}
			checker := typechecker.New(object.NewEnvironment())
			// As `oak prove` and the REPL check: both bindings are Oak.
			checker.SetCompiledLaneChecks(false)
			checker.CheckProgram(program)
			if errs := checker.Errors(); len(errs) != 0 {
				t.Fatalf("the checker rejects the program: %v", errs)
			}
			_, err := New("main", checker).Generate(lowering.LowerProgram(program, checker), checker)
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("Generate = %v, want %q", err, tc.want)
			}
		})
	}
}
