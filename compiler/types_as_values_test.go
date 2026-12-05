package compiler

import (
	"errors"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/typechecker"
)

// Shapes that passed `oak vet` and stopped in the C compiler, or in the
// code generator (road map gate G12, library request D50): the name of a
// type where a value stands, the name of a value where a type is written,
// a type declared inside a body, a field accessor that no position types,
// and a method the C backend has no function for. Each is a restriction of the compiled lanes
// (docs/spec/90-backend.md section 5b): a build and the check `oak vet`
// makes refuse it where it is written, and a check that generates no code
// keeps the program a session and `oak prove` ran.

// refusedWhereCodeIsGenerated are programs of those shapes. interpreted is
// what the interpreter gives for main(), which is what a session says and
// what `oak prove` decides theorems by; it is -1 for the one program the
// interpreter stops in, an assignment to a name it has no binding for.
var refusedWhereCodeIsGenerated = []struct {
	name, code, says string
	interpreted      int64
	source           string
}{
	{"a record's name on a line of its own", typechecker.CodeUndefinedName, "P is a type, and its name stands where a value is evaluated", 42, `
P: type = { n: u32 }

main: (): i32 {
  x: u32 = 42
  P
  i32_bits_u32(x)
}
`},
	{"a record's name as an initializer", typechecker.CodeUndefinedName, "P is a type, and its name stands where a value is evaluated", 42, `
P: type = { n: u32 }

main: (): i32 {
  x := P
  42
}
`},
	{"a struct's name as an argument", typechecker.CodeUndefinedName, "Q is a type, and its name stands where a value is evaluated", 42, `
Q: type = struct { n: u32 }

take: (q: Q): u32 = u32(42)

main: (): i32 = i32_bits_u32(take(Q))
`},
	{"a refinement's name as an operand", typechecker.CodeUndefinedName, "Small is a type, and its name stands where a value is evaluated", 42, `
Small: type = u32 where value < u32(100)

main: (): i32 {
  same: Bool = Small == Small
  same ? 42 | 7
}
`},
	{"a record's name assigned to", typechecker.CodeUndefinedName, "Q is a type, and its name stands where a value is assigned", -1, `
Q: type = struct { n: u32 }

main: (): i32 {
  Q = Q { n: 1 }
  42
}
`},
	{"braces that hold one declaration without a value", typechecker.CodeUndefinedName, "u32 is a type, and its name stands where the value of a field is evaluated", 42, `
main: (): i32 {
  x: u32 = 42
  { q: u32 }
  i32_bits_u32(x)
}
`},
	{"a local's name as an annotation", typechecker.CodeUnknownType, "width is no type: it names a value of type u32, and stands where a type is written", 42, `
main: (): i32 {
  width: u32 = 40
  total: width = 2
  i32_bits_u32(width + total)
}
`},
	{"a package binding's name as a parameter's type", typechecker.CodeUnknownType, "G is no type: it names a value of type u32, and stands where a type is written", 42, `
G: u32 = 1

use: (v: G): u32 = v + u32(41)

main: (): i32 = i32_bits_u32(use(u32(1)))
`},
	{"a package binding's name as a payload", typechecker.CodeUnknownType, "G is no type: it names a value of type u32, and stands where a type is written", 42, `
G: u32 = 1

Hold: type = | Full: G | Empty

main: (): i32 = 42
`},
	{"a record declared in a body", CodeBodyTypeNotLowered, "the type P is declared inside a body and the program names it", 42, `
main: (): i32 {
  P: type = { n: u32 }
  p: P = { n: 42 }
  i32_bits_u32(p.n)
}
`},
	{"a sum type declared in a body", CodeBodyTypeNotLowered, "the type S is declared inside a body and the program names it", 42, `
main: (): i32 {
  S: type = | A | B: u32
  s: S = .B(42)
  i32_bits_u32(s ? | .A => u32(0) | .B(v) => v)
}
`},
	{"a sum type of a body made by its variant alone", CodeBodyTypeNotLowered, "the type S is declared inside a body and the program names it", 42, `
main: (): i32 {
  S: type = | A | B: u32
  s := .B(42)
  i32_bits_u32(s ? | .A => u32(0) | .B(v) => v)
}
`},
	{"a generic record declared in a body", CodeBodyTypeNotLowered, "the type Box is declared inside a body and the program names it", 42, `
main: (): i32 {
  Box[X]: type = struct { v: X }
  b: Box[u32] = Box { v: 42 }
  i32_bits_u32(b.v)
}
`},
	{"a refinement declared in a body", CodeBodyTypeNotLowered, "the type Small is declared inside a body and the program names it", 42, `
main: (): i32 {
  Small: type = u32 where value < u32(100)
  s: Small = Small(42)
  i32_bits_u32(s)
}
`},
	{"a type of a body under the name of a type of the package", CodeBodyTypeNotLowered, "the type T is declared inside a body and the program names it", 42, `
T: type = struct { a: u32 }

inner: (): u32 {
  T: type = struct { b: u32 }
  t: T = T { b: 2 }
  t.b
}

main: (): i32 {
  t: T = T { a: 40 }
  i32_bits_u32(t.a + inner())
}
`},
	{"an accessor on a line of its own", typechecker.CodeUndeterminedTypeParameter, "expression statement: the field accessor .n is given no function type", 42, `
R: type = struct { n: u32 }

main: (): i32 {
  .n
  42
}
`},
	{"an accessor a match inspects", typechecker.CodeUndeterminedTypeParameter, "match scrutinee: the field accessor .n is given no function type", 42, `
R: type = struct { n: u32 }

main: (): i32 = .n ? | _ => 42
`},
	{"an array of accessors bound without a type", typechecker.CodeUndeterminedTypeParameter, "variable fs: the field accessor .n is given no function type", 42, `
R: type = struct { n: u32 }

main: (): i32 {
  fs := [.n, .n]
  42
}
`},
	{"a method of a view", typechecker.CodeMethodNotLowered, "the method total is declared for the receiver type []u8, which is not the name of a declared type", 42, `
fn (v: []u8) total() -> u32 = len(v)

main: (): i32 = 42
`},
	{"a method of an instance of a generic record", typechecker.CodeMethodNotLowered, "the method get is declared for the receiver type Box[u8], which is not the name of a declared type", 42, `
Box[X]: type = struct { n: X }

fn (b: Box[u8]) get() -> u8 = b.n

main: (): i32 = 42
`},
	{"a generic method", typechecker.CodeMethodNotLowered, "the method keep declares a type parameter", 42, `
S: type = | A | B: u32

fn [K] (v: S) keep(k: K) -> K = k

main: (): i32 = 42
`},
	{"a method of a body that a call names", typechecker.CodeMethodNotLowered, "the method get of S is declared inside a body, and a call names it", 42, `
S: type = | A | B: u32

main: (): i32 {
  fn (v: S) get() -> u32 = u32(42)
  s: S = .A
  i32_bits_u32(s.get())
}
`},
	{"a method of a body beside the package's", typechecker.CodeMethodNotLowered, "the method get of S is declared inside a body, and a call names it", 42, `
S: type = | A | B: u32

fn (v: S) get() -> u32 = u32(80)

main: (): i32 {
  fn (v: S) get() -> u32 = u32(42)
  s: S = .A
  i32_bits_u32(s.get())
}
`},
}

// A build, a native build and the check `oak vet` makes refuse each of
// them with its code, where it is written.
func TestTypesAsValuesAreRefusedWhereCodeIsGenerated(t *testing.T) {
	for _, program := range refusedWhereCodeIsGenerated {
		t.Run(program.name, func(t *testing.T) {
			t.Parallel()
			functionValueRefusedWhereCodeIsGenerated(t, func() Compilation { return New().WithSource("d50.oak", program.source) }, program.code, program.says)
		})
	}
}

// The same programs are Oak for a command that generates no code: a
// session and `oak prove` ran each, and run it, with the value they gave.
// What each means is not decided.
func TestTypesAsValuesRunWhereNoCodeIsGenerated(t *testing.T) {
	for _, program := range refusedWhereCodeIsGenerated {
		t.Run(program.name, func(t *testing.T) {
			t.Parallel()
			if program.interpreted < 0 {
				// The checker takes the program for every command, and
				// the interpreter has no binding to assign.
				if _, err := New().WithSource("d50.oak", program.source).Check().Get(); err != nil {
					t.Errorf("a check that generates no code refuses the program: %v", err)
				}
				return
			}
			if got := interpretChecked(t, program.source); got != program.interpreted {
				t.Errorf("interpreted %d, want %d", got, program.interpreted)
			}
		})
	}
}

// The refusal of a type that a body declares is one diagnostic of the
// layout phase, at the declaration's name, and it is the only thing the
// compiled lanes say of the program.
func TestTypeOfABodyIsRefusedAtItsDeclaration(t *testing.T) {
	const source = "main: (): i32 {\n  flag: Bool = true\n  flag ? {\n    Pair: type = struct { a: u32, b: u32 }\n    p: Pair = Pair { a: 40, b: 2 }\n    i32_bits_u32(p.a + p.b)\n  } | { 7 }\n}\n"
	for lane, stage := range map[string]func(Compilation) error{
		"a check held to the code generator": func(comp Compilation) error { _, err := comp.WithCodegenChecks().Check().Get(); return err },
		"emitted C":                          func(comp Compilation) error { _, err := comp.EmitC().Get(); return err },
	} {
		err := stage(New().WithSource("body.oak", source))
		var rejected *DiagnosticError
		if !errors.As(err, &rejected) {
			t.Fatalf("%s: want a diagnostic rejection, got %v", lane, err)
		}
		if rejected.Phase != "layout" {
			t.Errorf("%s: the phase is %q, want layout: the checker keeps the program, and no compiled lane has a place for the type", lane, rejected.Phase)
		}
		if len(rejected.Diagnostics) != 1 {
			t.Fatalf("%s: want the one refusal, got:\n%v", lane, err)
		}
		d := rejected.Diagnostics[0]
		if string(d.Code) != CodeBodyTypeNotLowered || d.Range.Start.Line+1 != 4 || d.Range.Start.Character+1 != 5 {
			t.Errorf("%s: %s at %d:%d, want %s at 4:5, the declaration's name", lane, d.Code, d.Range.Start.Line+1, d.Range.Start.Character+1, CodeBodyTypeNotLowered)
		}
	}
}

// A type that a body declares and nothing names is not emitted, and the
// program builds as it did: the restriction is on what a compiled lane
// would have to place. A declaration that only another unnamed
// declaration of the body spells is not named either.
func TestE2ETypeOfABodyThatNothingNamesBuilds(t *testing.T) {
	skipInShort(t)
	runAcceptedShapes(t, []acceptedShape{
		{"a record", `
main: (): i32 {
  P: type = { n: u32 }
  42
}
`, 42},
		{"a sum type in an arm", `
main: (): i32 {
  flag: Bool = true
  flag ? {
    S: type = | A | B: u32
  }
  42
}
`, 42},
		{"a sum type whose variant another sum type of the package has", `
Light: type = | A | Off

main: (): i32 {
  S: type = | A | B: u32
  l: Light = .A
  l ? | .A => 42 | .Off => 7
}
`, 42},
		{"a composition of a record of the body", `
main: (): i32 {
  P: type = { n: u32 }
  PM: type = P & { m: u32 }
  42
}
`, 42},
		{"a generic record in a loop", `
main: (): i32 {
  i: u32 = 0
  while i < u32(42) {
    Box[X]: type = struct { v: X }
    i = i + u32(1)
  }
  i32_bits_u32(i)
}
`, 42},
	})
}

// A method declared inside a body under the name of a method the package
// declares for the same receiver was built as a call of the package's
// method, where the interpreter, and so a session and `oak prove`, call
// the body's: a theorem was decided that the built program contradicts.
// The compiled lanes refuse the body's method at its declaration, in the
// values phase, and the interpreter runs what it ran.
func TestMethodOfABodyIsNotBuiltAsThePackages(t *testing.T) {
	const source = "S: type = | A | B: u32\n" +
		"fn (v: S) get() -> u32 = u32(40)\n" +
		"f: (): u32 {\n" +
		"  fn (v: S) get() -> u32 = u32(2)\n" +
		"  s: S = .A\n" +
		"  s.get()\n" +
		"}\n" +
		"main: (): i32 = i32_bits_u32(f() + u32(40))\n"
	if got := interpretChecked(t, source); got != 42 {
		t.Errorf("the interpreter's main() = %d, want 42: the body's method", got)
	}
	for lane, stage := range map[string]func(Compilation) error{
		"a check held to the code generator": func(comp Compilation) error { _, err := comp.WithCodegenChecks().Check().Get(); return err },
		"emitted C":                          func(comp Compilation) error { _, err := comp.EmitC().Get(); return err },
		"a native build": func(comp Compilation) error {
			_, err := comp.WithNativeBodies().EmitNative(HostObjectFormat()).Get()
			return err
		},
	} {
		err := stage(New().WithSource("method.oak", source))
		var rejected *DiagnosticError
		if !errors.As(err, &rejected) {
			t.Fatalf("%s: want a diagnostic rejection, got %v", lane, err)
		}
		if rejected.Phase != "values" || len(rejected.Diagnostics) != 1 {
			t.Fatalf("%s: want the one refusal of the values phase, got phase %q:\n%v", lane, rejected.Phase, err)
		}
		d := rejected.Diagnostics[0]
		if string(d.Code) != typechecker.CodeMethodNotLowered || d.Range.Start.Line+1 != 4 || d.Range.Start.Character+1 != 13 {
			t.Errorf("%s: %s at %d:%d, want %s at 4:13, the name of the body's method", lane, d.Code, d.Range.Start.Line+1, d.Range.Start.Character+1, typechecker.CodeMethodNotLowered)
		}
	}
}

// Where the body's method is not in scope at the call, the package's is
// what every lane calls, and the program builds as it did: a call above
// the declaration, a call after the block that holds it, a call in
// another function, and a body's method that nothing calls. Each gives
// what the interpreter gives (runAcceptedShapes).
func TestE2EPackageMethodBesideAMethodOfABody(t *testing.T) {
	skipInShort(t)
	const head = "S: type = | A | B: u32\n\nfn (v: S) get() -> u32 = u32(42)\n\n"
	shapes := []acceptedShape{
		{"declared after its use", head + `
main: (): i32 {
  s: S = .A
  r: u32 = s.get()
  fn (v: S) get() -> u32 = u32(7)
  i32_bits_u32(r)
}
`, 42},
		{"called after its block", head + `
main: (): i32 {
  s: S = .A
  {
    fn (v: S) get() -> u32 = u32(7)
  }
  i32_bits_u32(s.get())
}
`, 42},
		// The helper is one the inliner splices into its caller, where
		// its method would be in scope for the call that follows: it
		// keeps its call (docs/spec/90-backend.md section 17).
		{"called from another function", head + `
declares: (): u32 {
  fn (v: S) get() -> u32 = u32(7)
  u32(0)
}

main: (): i32 {
  s: S = .A
  i32_bits_u32(declares() + s.get())
}
`, 42},
		{"a method of a view in a body, which nothing can call", `
main: (): i32 {
  fn (v: []u8) get() -> u32 = len(v)
  42
}
`, 42},
	}
	runAcceptedShapes(t, shapes)
}

// Behind the refusals the emitter still fails closed. A tree that was
// checked without the restrictions of the compiled lanes is what the
// emitter would be handed if a refusal missed a program: the C names a
// marker, or a name the program's C does not declare, and never a value
// the program did not write.
func TestTypesAsValuesFailClosedInTheEmitter(t *testing.T) {
	for _, program := range []struct{ name, source, names string }{
		{"a method of a view", "fn (v: []u8) total() -> u32 = len(v)\nmain: (): i32 = 42\n", "OAK_UNSUPPORTED_RECEIVER_TYPE"},
		{"an accessor on a line of its own", "R: type = struct { n: u32 }\nmain: (): i32 {\n  .n\n  42\n}\n", "OAK_CONTEXTUAL_FIELD_ACCESSOR"},
		{"an array of accessors", "R: type = struct { n: u32 }\nmain: (): i32 {\n  fs := [.n, .n]\n  42\n}\n", "OAK_CONTEXTUAL_FIELD_ACCESSOR"},
	} {
		t.Run(program.name, func(t *testing.T) {
			code := emitCWithoutCodegenChecks(t, "d50.oak", program.source)
			if !strings.Contains(code, program.names) {
				t.Fatalf("the emitted C does not name %s", program.names)
			}
		})
	}
}
