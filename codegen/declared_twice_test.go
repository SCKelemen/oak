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

// A package declares a type once, and the front end refuses a program that
// declares one twice (docs/spec/83-modules.md section 2, OAK-M0103;
// compiler/redeclaration.go). The emitter is the place where two
// declarations of one name were laid out as one: it wrote the first
// declaration's definition and skipped the second, while the checker had
// typed the program by the second, so `P` with `x: u8` and then with
// `x: u32` stored 300 in one byte. Handed such a tree, by a caller that did
// not ask the front end's rule, it refuses the program at the second
// declaration and emits nothing.
func TestEmitterRefusesATypeDeclaredTwice(t *testing.T) {
	for name, source := range map[string]string{
		"a record":     "P: type = struct { x: u8 }\nP: type = struct { x: u32 }\nmain: (): i32 {\n  p := P { x: 300 }\n  i32_bits_u32(p.x / u32(256))\n}\n",
		"a sum":        "P: type = Some: u8 | None\nP: type = Some: u32 | None\nmain: (): i32 = 0\n",
		"a refinement": "P: type = u8 where value < u8(10)\nP: type = u8 where value < u8(200)\nmain: (): i32 = 0\n",
	} {
		t.Run(name, func(t *testing.T) {
			program := parser.New(scanner.New(source)).ParseProgram()
			tc := typechecker.New(object.NewEnvironment())
			tc.CheckProgram(program)
			output, err := New("main", tc).Generate(lowering.LowerProgram(program, tc), tc)
			if err == nil {
				t.Fatalf("the emitter laid out a type declared twice:\n%s", output)
			}
			if want := "codegen: 2:1: the type P is declared twice (first at 1:1)"; !strings.HasPrefix(err.Error(), want) {
				t.Errorf("the refusal is %q, want it to begin %q", err, want)
			}
		})
	}
}
