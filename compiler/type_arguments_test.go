package compiler

import (
	"errors"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/typechecker"
)

// typeArgumentDiagnostics requires a rejection by the type checker and
// returns its OAK-T1004 diagnostics.
func typeArgumentDiagnostics(t *testing.T, stage string, err error) []*diagnostic.Diagnostic {
	t.Helper()
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) {
		t.Fatalf("%s: want a diagnostic rejection, got %v", stage, err)
	}
	if rejected.Phase != "typecheck" {
		t.Fatalf("%s: rejected in phase %q, want the type checker: %v", stage, rejected.Phase, err)
	}
	var found []*diagnostic.Diagnostic
	for _, d := range rejected.Diagnostics {
		if d != nil && d.Code == typechecker.CodeTypeArguments {
			found = append(found, d)
		}
	}
	return found
}

// TestTypeApplicationsStopInTheChecker runs ill-formed type applications
// through the two pipelines the commands use: Check, which is `oak vet`,
// and EmitC, which is `oak build`. The review found the first two programs
// accepted by `oak vet` and refused by the C compiler ("use of undeclared
// identifier 'oak_Option'"); each is now OAK-T1004 where the type is
// written, once, on both pipelines (type-system F5,
// docs/spec/20-types.md section 11.0a).
func TestTypeApplicationsStopInTheChecker(t *testing.T) {
	const option = "Option[T]: type =\n  | Some: T\n  | None\n"
	cases := []struct {
		name, source string
		line, column int
		message      string
	}{
		{"too many, no initializer", option + "main: (): i32 = {\n  x: Option[u32, u32]\n  0\n}\n", 5, 6, "Option takes 1 type argument (Option[T]), got 2"},
		{"none, no initializer", option + "main: (): i32 = {\n  y: Option\n  0\n}\n", 5, 6, "Option takes 1 type argument (Option[T]), got none"},
		{"too many, with an initializer", option + "main: (): i32 = { x: Option[u32, u32] = .None; 0 }\n", 4, 22, "Option takes 1 type argument (Option[T]), got 2"},
		{"none, with an initializer", option + "main: (): i32 = { x: Option = .None; 0 }\n", 4, 22, "Option takes 1 type argument (Option[T]), got none"},
		{"the library's Result with one argument", "import(std)\nparse: (b: u8): Result[u8] = .Ok(b)\nmain: (): i32 = 0\n", 2, 17, "Result takes 2 type arguments (Result[T, E]), got 1"},
		{"the library's Option without arguments", "import(std)\nfirst: (v: []u8): Option = .None\nmain: (): i32 = 0\n", 2, 19, "Option takes 1 type argument (Option[T]), got none"},
		{"size_of a generic type without arguments", option + "main: (): i32 = {\n  n: u32 = size_of[Option]()\n  0\n}\n", 5, 20, "Option takes 1 type argument (Option[T]), got none"},
		{"a function specialized at a generic type without arguments", option + "identity[T]: (value: T): T = value\nmain: (): i32 = {\n  o: Option[u8] = .None\n  p := identity[Option](o)\n  0\n}\n", 7, 17, "Option takes 1 type argument (Option[T]), got none"},
		{"a type for a const parameter", "Ring[T, N: u32]: type = struct { slots: [N]T, head: u32 }\nmain: (): i32 = {\n  r: Ring[u8, u8]\n  0\n}\n", 3, 6, "Ring: const parameter N takes an integer constant of kind u32, got type u8"},
		{"arguments to a type that takes none", "Point: type = struct { x: u32, y: u32 }\nmain: (): i32 = {\n  p: Point[u32]\n  0\n}\n", 3, 6, "Point takes no type arguments, got 1"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			comp := New().WithSource("arity.oak", tc.source)
			_, checkErr := comp.Check().Get()
			_, emitErr := comp.EmitC().Get()
			for stage, err := range map[string]error{"Check": checkErr, "EmitC": emitErr} {
				found := typeArgumentDiagnostics(t, stage, err)
				if len(found) != 1 {
					t.Fatalf("%s: want one %s, got %d: %v", stage, typechecker.CodeTypeArguments, len(found), err)
				}
				d := found[0]
				if !strings.Contains(d.Message, tc.message) {
					t.Fatalf("%s: %q, want a message containing %q", stage, d.Message, tc.message)
				}
				if line, column := d.Range.Start.Line+1, d.Range.Start.Character+1; line != tc.line || column != tc.column {
					t.Fatalf("%s: reported at %d:%d, want %d:%d", stage, line, column, tc.line, tc.column)
				}
			}
		})
	}
}

// typeArgumentModule is a package with a generic record, a record with a
// const parameter, a generic sum type and a generic function.
var typeArgumentModule = map[string]string{
	"oak.mod": "module example.com/arity\noak 0.1.0\n",
	"shapes/shapes.oak": `package shapes

pub Box[T]: type = struct { value: T }
pub Slots[T, N: u32]: type = struct { items: [N]T, used: u32 }
pub Maybe[T]: type = Some: T | None
pub unbox[T]: (b: Box[T]): T = b.value
`,
}

// TestTypeApplicationsOfImportedTypes holds a qualified type to the
// declaration in its package: the name the checker sees is the package's
// internal one, and the message spells it as the source does.
func TestTypeApplicationsOfImportedTypes(t *testing.T) {
	const library, local = "stream", "example.com/arity/shapes"
	for _, tc := range []struct{ name, imported, declaration, message string }{
		{"a library record without its constant", library, "a: [1]stream.CopyBuffer", "stream.CopyBuffer takes 1 type argument (stream.CopyBuffer[N: u32]), got none"},
		{"a type for a library record's constant", library, "a: stream.CopyBuffer[u8]", "stream.CopyBuffer: const parameter N takes an integer constant of kind u32, got type u8"},
		{"a package's record without arguments", local, "a: shapes.Box", "example.com/arity/shapes.Box takes 1 type argument (example.com/arity/shapes.Box[T]), got none"},
		{"too few for a package's record", local, "a: shapes.Slots[u8]", "example.com/arity/shapes.Slots takes 2 type arguments (example.com/arity/shapes.Slots[T, N: u32]), got 1"},
		{"too many for a package's sum type", local, "a: shapes.Maybe[u8, u8]", "example.com/arity/shapes.Maybe takes 1 type argument (example.com/arity/shapes.Maybe[T]), got 2"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			// The declaration is on line 6.
			files := map[string]string{"main.oak": "package main\n\nimport(\"" + tc.imported + "\")\n\nmain: (): i32 {\n  " + tc.declaration + "\n  0\n}\n"}
			for name, text := range typeArgumentModule {
				files[name] = text
			}
			_, err := New().WithPackageDir(writeModule(t, files)).Check().Get()
			found := typeArgumentDiagnostics(t, "Check", err)
			// The checker's message holds the internal name; a command
			// prints it demangled, as DiagnosticError.Error does.
			if len(found) != 1 || !strings.Contains(modules.DemangleText(found[0].Message), tc.message) {
				t.Fatalf("want one %s containing %q, got %v", typechecker.CodeTypeArguments, tc.message, err)
			}
			if line := found[0].Range.Start.Line + 1; line != 6 {
				t.Fatalf("reported on line %d, want the declaration's line 6", line)
			}
		})
	}
}

// TestWellFormedTypeApplicationsBuildAndRun is the control for the check:
// a generic function's own type parameters, type arguments inferred and
// given explicitly, nested applications, const parameters, a generic
// refinement and a record that carries a region compile, run and agree
// with the interpreter, and so do the types of an imported package.
func TestWellFormedTypeApplicationsBuildAndRun(t *testing.T) {
	const program = `
Option[T]: type = Some: T | None
Pair[A, B]: type = struct { a: A, b: B }
Ring[T, N: u32]: type = struct { slots: [N]T, head: u32 }
IrqId[N: u32]: type = u16 where value < N
Cursor[R]: type = struct { data: View[u8, R], pos: u32 }

identity[T]: (value: T): T = value
wrap[T]: (value: T): Option[T] = .Some(value)
first[A, B]: (p: Pair[A, B]): A = p.a
or_else[T]: (o: Option[T], d: T): T = o ?
  | .Some(v) => v
  | .None => d
capacity[T, N: u32]: (r: Ring[T, N]): u32 = N
total[N: u32]: (v: [N]u32): u32 {
  sum: u32 = 0
  i: u32 = 0
  while i < N {
    sum = sum + v[i]
    i = i + 1
  }
  sum
}
route: (id: IrqId[4]): u16 = id
open[R]: (buf: View[u8, R]): Cursor[R] = Cursor { data: buf, pos: 0 }
advance[R]: (c: Cursor[R], n: u32): Cursor[R] = Cursor { data: c.data, pos: c.pos + n }
current[R]: (c: Cursor[R]): View[u8, R] = subslice(c.data, c.pos, 1)

main: (): i32 {
  a: u32 = identity(u32(7))
  b: u32 = identity[u32](7)
  o: Option[u32] = wrap(a)
  c: u32 = or_else(o, u32(0))
  d: u32 = or_else[u32](.None, b)
  p: Pair[u8, Option[u32]] = Pair { a: 2, b: o }
  e: u8 = first(p)
  nested: Option[Option[u8]] = .Some(.Some(e))
  empty: Option[u8] = .None
  f: u8 = or_else(or_else(nested, empty), u8(9))
  ring: Ring[u8, 8]
  rings: [2]Ring[u8, 8]
  values: [3]u32 = [1, 2, 3]
  irq: u16 = route(IrqId[4](u16(3)))
  bytes: [4]u8 = [4]u8{ 5, 6, 7, 8 }
  whole: []u8 = view(&bytes)
  start: Cursor = open(whole)
  cursor: Cursor = advance(start, 1)
  here: []u8 = current(cursor)
  generic: Bool = a == 7 && b == 7 && c == 7 && d == 7 && e == 2 && f == 2
  constant: Bool = capacity(ring) == 8 && capacity(rings[1]) == 8 && total(values) == 6 && total[3](values) == 6
  generic && constant && irq == 3 && here[0] == 6 ? i32(42) | i32(1)
}
`
	code, abnormal := buildAndRun(t, "applications", program)
	if abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
	if interpreted := interpretChecked(t, program); interpreted != 42 {
		t.Fatalf("the interpreter returned %d, want 42", interpreted)
	}

	files := map[string]string{"main.oak": `package main

import("stream")
import("example.com/arity/shapes")

main: (): i32 {
  scratch: [1]stream.CopyBuffer[16]
  box: shapes.Box[u8] = shapes.Box { value: 7 }
  slots: shapes.Slots[u8, 4]
  maybe: shapes.Maybe[u8] = .Some(3)
  n: u8 = shapes.unbox(box)
  m: u8 = shapes.unbox[u8](box)
  k: u8 = maybe ? | .Some(v) => v | .None => 0
  n == 7 && m == 7 && k == 3 && slots.used == 0 && len(scratch) == 1 ? i32(42) | i32(1)
}
`}
	for name, text := range typeArgumentModule {
		files[name] = text
	}
	dir := writeModule(t, files)
	if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(dir)); abnormal || code != 42 {
		t.Fatalf("the package exits (%d, abnormal=%v), want 42", code, abnormal)
	}
	if interpreted := interpretModule(t, dir); interpreted != 42 {
		t.Fatalf("the interpreter returned %d for the package, want 42", interpreted)
	}
}
