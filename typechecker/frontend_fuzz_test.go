package typechecker

import (
	"testing"

	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// Exercise both phases through the same boundary as a normal compilation.
// Syntax diagnostics stop type checking; type errors are ordinary results.
func FuzzParseAndTypeCheck(f *testing.F) {
	for _, source := range []string{
		"",
		"main: (): i32 = 42",
		"Point: type = struct { x: i32, y: i32 }\nget: (p: Point): i32 = p.x",
		"at: (): i32 { a: [2]i32 = [40, 2]\n a[0] + a[1] }",
		"sum: (a: [*]u32): u32 { i: u32 = 0\n n: u32 = 0\n while i < len(a) { n = n + a[i]\n i = i + u32(1) }\n n }",
		"flag: Bool = 42",
		"values: [0b2]u32",
		"f: (x: i32): i32 {",
	} {
		f.Add(source)
	}
	f.Fuzz(func(t *testing.T, source string) {
		if len(source) > 4096 {
			t.Skip()
		}
		p := parser.New(scanner.New(source))
		program := p.ParseProgram()
		if len(p.Errors()) == 0 {
			New(object.NewEnvironment()).CheckProgram(program)
		}
	})
}
