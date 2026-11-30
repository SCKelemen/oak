package typechecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// typeArgumentDeclarations are the seven lines every case below starts
// with: a generic sum type, a generic record, a record with a const
// parameter, a plain record, a plain sum type, a generic refinement and a
// record that carries a region. A case's own source starts on line 8.
const typeArgumentDeclarations = "Option[T]: type = Some: T | None\n" +
	"Pair[A, B]: type = struct { a: A, b: B }\n" +
	"Ring[T, N: u32]: type = struct { buffer: [N]T, head: u32 }\n" +
	"Point: type = struct { x: u32, y: u32 }\n" +
	"Color: type = | Red | Green\n" +
	"IrqId[N: u32]: type = u16 where value < N\n" +
	"Cursor[R]: type = struct { data: View[u8, R], pos: u32 }\n"

// typeArgumentCase is one ill-formed type: the source after the shared
// declarations, and the one diagnostic it must raise.
type typeArgumentCase struct {
	name, source string
	code         string
	line, column int // 1-based, of the name the arguments are held to
	message      string
}

// checkTypeArgumentSource checks a program the parser accepts whole, so a
// case cannot pass because its type was never parsed.
func checkTypeArgumentSource(t *testing.T, input string) *TypeChecker {
	t.Helper()
	p := parser.New(scanner.New(input))
	program := p.ParseProgram()
	if errors := p.Errors(); len(errors) != 0 {
		t.Fatalf("the case does not parse: %v", errors)
	}
	tc := New(object.NewEnvironment())
	tc.CheckProgram(program)
	return tc
}

// expectOneTypeArgumentDiagnostic checks the case and requires exactly one
// diagnostic of its code: the one named, where the type is written.
func expectOneTypeArgumentDiagnostic(t *testing.T, c typeArgumentCase) {
	t.Helper()
	tc := checkTypeArgumentSource(t, typeArgumentDeclarations+c.source)
	var found []*diagnostic.Diagnostic
	for _, d := range tc.Diagnostics() {
		if d.Code == c.code {
			found = append(found, d)
		}
	}
	if len(found) != 1 {
		t.Fatalf("want one %s, got %d among %v", c.code, len(found), tc.Errors())
	}
	d := found[0]
	if !strings.Contains(d.Message, c.message) {
		t.Fatalf("%s says %q, want a message containing %q", c.code, d.Message, c.message)
	}
	if line, column := d.Range.Start.Line+1, d.Range.Start.Character+1; line != c.line || column != c.column {
		t.Fatalf("%s at %d:%d, want %d:%d (%q)", c.code, line, column, c.line, c.column, d.Message)
	}
}

// TestTypeArgumentsAreCheckedInEveryPosition writes one application with
// too many arguments, `Option[u32, u32]`, in each position a type can be
// written in. The review found it accepted wherever no initializer
// disagreed with it, and a C compiler error after that (type-system F5).
// Each position is reported once, at the name, although the checker
// resolves a signature and a template's body more than once.
func TestTypeArgumentsAreCheckedInEveryPosition(t *testing.T) {
	const want = "Option takes 1 type argument (Option[T]), got 2"
	cases := []typeArgumentCase{
		{name: "local without an initializer", source: "main: (): i32 = {\n  x: Option[u32, u32]\n  0\n}\n", line: 9, column: 6},
		{name: "local with an initializer", source: "main: (): i32 = {\n  x: Option[u32, u32] = .None\n  0\n}\n", line: 9, column: 6},
		{name: "package-level binding", source: "g: Option[u32, u32]\nmain: (): i32 = 0\n", line: 8, column: 4},
		{name: "parameter", source: "f: (o: Option[u32, u32]): u32 = 5\nmain: (): i32 = 0\n", line: 8, column: 8},
		{name: "result", source: "f: (): Option[u32, u32] = .None\nmain: (): i32 = 0\n", line: 8, column: 8},
		{name: "method receiver", source: "fn (o: Option[u32, u32]) size(): u32 = 5\nmain: (): i32 = 0\n", line: 8, column: 8},
		{name: "field of a struct", source: "P: type = struct { o: Option[u32, u32] }\nmain: (): i32 = 0\n", line: 8, column: 23},
		{name: "field of a record shape", source: "S: type = { o: Option[u32, u32] }\nmain: (): i32 = 0\n", line: 8, column: 16},
		{name: "member of an intersection", source: "Q: type = Point & { o: Option[u32, u32] }\nmain: (): i32 = 0\n", line: 8, column: 24},
		{name: "element of an array", source: "main: (): i32 = {\n  a: [4]Option[u32, u32]\n  0\n}\n", line: 9, column: 9},
		{name: "element of a view", source: "f: (v: []Option[u32, u32]): u32 = 5\nmain: (): i32 = 0\n", line: 8, column: 10},
		{name: "payload", source: "W: type =\n  | A: Option[u32, u32]\n  | B\nmain: (): i32 = 0\n", line: 9, column: 8},
		{name: "argument of another application", source: "main: (): i32 = {\n  x: Pair[u8, Option[u32, u32]]\n  0\n}\n", line: 9, column: 15},
		{name: "parameter of a function type", source: "apply: (f: (Option[u32, u32]) -> u32): u32 = 5\nmain: (): i32 = 0\n", line: 8, column: 13},
		{name: "result of a function type", source: "apply: (f: (u32) -> Option[u32, u32]): u32 = 5\nmain: (): i32 = 0\n", line: 8, column: 21},
		{name: "target of an alias", source: "A: type = Option[u32, u32]\nmain: (): i32 = 0\n", line: 8, column: 11},
		{name: "size_of", source: "main: (): i32 = {\n  n: u32 = size_of[Option[u32, u32]]()\n  0\n}\n", line: 9, column: 20},
		{name: "explicit type argument of a call", source: "identity[T]: (value: T): T = value\nmain: (): i32 = {\n  o: Option[u32] = .None\n  p := identity[Option[u32, u32]](o)\n  0\n}\n", line: 11, column: 17},
		{name: "cast target", source: "main: (): i32 = {\n  points: [2]Point\n  w := view_as[Option[u32, u32]](points[:])\n  0\n}\n", line: 10, column: 16},
		{name: "parameter of a function literal", source: "main: (): i32 = {\n  f := fn(o: Option[u32, u32]): u32 = 5\n  0\n}\n", line: 9, column: 14},
		{name: "result of a function literal", source: "main: (): i32 = {\n  f := fn(x: u32): Option[u32, u32] = .None\n  0\n}\n", line: 9, column: 20},
		{name: "quantifier binder", source: "all: (): Bool = forall (o: Option[u32, u32]) { true }\nmain: (): i32 = 0\n", line: 8, column: 28},
		{name: "signature of a generic function nothing calls", source: "wrap[T]: (o: Option[T, T]): u32 = 5\nmain: (): i32 = 0\n", line: 8, column: 14},
		{name: "body of a generic function instantiated twice", source: "keep[T]: (v: T): u32 = {\n  o: Option[T, T]\n  5\n}\nmain: (): i32 = {\n  a: u32 = keep(u8(1))\n  b: u32 = keep(u16(1))\n  0\n}\n", line: 9, column: 6},
	}
	for _, c := range cases {
		c.code, c.message = CodeTypeArguments, want
		t.Run(c.name, func(t *testing.T) { expectOneTypeArgumentDiagnostic(t, c) })
	}
}

// TestTypeArgumentsMatchTheDeclaration covers each way an application can
// disagree with its declaration (docs/spec/20-types.md section 11.0a): too
// many arguments, too few, none for a generic type, arguments to a type
// that takes none, a type where a const parameter is declared and a
// constant where a type parameter is. Every case passed the checker before.
func TestTypeArgumentsMatchTheDeclaration(t *testing.T) {
	parameter := func(name, typ string, column int, message string) typeArgumentCase {
		return typeArgumentCase{name: name, source: "f: (x: " + typ + "): u32 = 5\nmain: (): i32 = 0\n", code: CodeTypeArguments, line: 8, column: column, message: message}
	}
	cases := []typeArgumentCase{
		parameter("generic sum type without arguments", "Option", 8, "Option takes 1 type argument (Option[T]), got none"),
		parameter("generic record without arguments", "Ring", 8, "Ring takes 2 type arguments (Ring[T, N: u32]), got none"),
		parameter("array of a generic type without arguments", "[4]Option", 11, "Option takes 1 type argument (Option[T]), got none"),
		parameter("generic type without arguments as an argument", "Pair[u8, Option]", 17, "Option takes 1 type argument (Option[T]), got none"),
		// The element type of a typed array literal is a name: the one
		// application a literal can write is the generic type alone.
		{name: "generic type without arguments in a typed array literal", source: "main: (): i32 = {\n  a := [2]Option{ .None, .None }\n  0\n}\n", code: CodeTypeArguments, line: 9, column: 11, message: "Option takes 1 type argument (Option[T]), got none"},
		parameter("too few for a generic record", "Pair[u8]", 8, "Pair takes 2 type arguments (Pair[A, B]), got 1"),
		// Read across the brackets, `[4]Pair[u8]` has as many arguments as
		// Pair has parameters; it is still an array of `Pair[u8]`.
		parameter("array of too few", "[4]Pair[u8]", 11, "Pair takes 2 type arguments (Pair[A, B]), got 1"),
		parameter("too few for a record with a const parameter", "Ring[u8]", 8, "Ring takes 2 type arguments (Ring[T, N: u32]), got 1"),
		// A third argument is not an array length: `Ring[u8, 8, 8]` was
		// read as `[8]Ring[u8, 8]`.
		parameter("too many for a record with a const parameter", "Ring[u8, 8, 8]", 8, "Ring takes 2 type arguments (Ring[T, N: u32]), got 3"),
		parameter("arguments to a record that takes none", "Point[u32]", 8, "Point takes no type arguments, got 1"),
		parameter("arguments to a sum type that takes none", "Color[u8, u8]", 8, "Color takes no type arguments, got 2"),
		parameter("arguments to an integer type", "u32[u8]", 8, "u32 takes no type arguments, got 1"),
		parameter("arguments to Bool", "Bool[u8]", 8, "Bool takes no type arguments, got 1"),
		// A length after the element, as C writes an array, was read as the
		// array it resembles: `u8[4]` as `[4]u8`.
		parameter("a length after the element type", "u8[4]", 8, "u8 takes no type arguments, got 1; an array of 4 is written [4]u8"),
		parameter("a length after a record", "Point[2]", 8, "Point takes no type arguments, got 1; an array of 2 is written [2]Point"),
		parameter("arguments to string", "string[u8]", 8, "string takes no type arguments, got 1"),
		parameter("a constant for a type parameter", "Ring[8, 8]", 8, "Ring: type parameter T takes a type, got constant 8"),
		parameter("a constant for the type parameter of a sum type", "Option[4]", 8, "Option: type parameter T takes a type, got constant 4"),
		parameter("a type for a const parameter", "Ring[u8, u8]", 8, "Ring: const parameter N takes an integer constant of kind u32, got type u8"),
		parameter("a declared type for a const parameter", "Ring[u8, Point]", 8, "Ring: const parameter N takes an integer constant of kind u32, got type Point"),
		parameter("an application for a const parameter", "Ring[u8, Option[u8]]", 8, "Ring: const parameter N takes an integer constant of kind u32, got type Option[u8]"),
		parameter("a region-carrying record applied where no region is declared", "Cursor[u8]", 8, "Cursor takes no type arguments, got 1; its region parameter R is given only where the enclosing function declares that region"),
		parameter("View without a region", "View[u8]", 8, "View takes 2 type arguments, an element type and a region (View[T, R]), got 1"),
		parameter("Span with three arguments", "Span[u8, u8, u8]", 8, "Span takes 2 type arguments, an element type and a region (Span[T, R]), got 3"),
		parameter("Str with two arguments", "Str[Utf8, Utf8]", 8, "Str takes 1 type argument, an encoding tag (Str[Utf8]), got 2"),
		{name: "arguments to a function's type parameter", source: "f[T]: (x: T[u8]): u32 = 5\nmain: (): i32 = 0\n", code: CodeTypeArguments, line: 8, column: 11, message: "type parameter T takes no type arguments, got 1"},
		{name: "arguments to a sum type's type parameter", source: "W[T]: type = | A: T[u8] | B\nmain: (): i32 = 0\n", code: CodeTypeArguments, line: 8, column: 19, message: "type parameter T takes no type arguments, got 1"},
		// A parameter is a const parameter only when its declaration gives
		// it an integer kind, as for a function's (section 11.0).
		{name: "a constant for a parameter declared without a kind", source: "Table[T, N]: type = struct { head: u32, slots: [N]T }\nf: (t: Table[u16, 4]): u32 = 5\nmain: (): i32 = 0\n", code: CodeTypeArguments, line: 9, column: 8, message: "Table: type parameter N takes a type, got constant 4"},
		// A generic refinement refuses the same mistakes as OAK-T0602
		// (docs/spec/20-types.md section 12.1).
		{name: "generic refinement without arguments", source: "f: (id: IrqId): u16 = 1\nmain: (): i32 = 0\n", code: CodeRefinementShape, line: 8, column: 9, message: "refinement IrqId takes 1 constant argument(s), got 0"},
		{name: "too many for a generic refinement", source: "f: (id: IrqId[4, 4]): u16 = 1\nmain: (): i32 = 0\n", code: CodeRefinementShape, line: 8, column: 9, message: "refinement IrqId takes 1 constant argument(s), got 2"},
		{name: "too few for a generic refinement", source: "Between[Lo: u32, Hi: u32]: type = u16 where value >= Lo && value < Hi\nf: (x: Between[1]): u16 = 1\nmain: (): i32 = 0\n", code: CodeRefinementShape, line: 9, column: 8, message: "refinement Between takes 2 constant argument(s), got 1"},
		{name: "a type for a generic refinement's constant", source: "f: (id: IrqId[u8]): u16 = 1\nmain: (): i32 = 0\n", code: CodeRefinementShape, line: 8, column: 9, message: "refinement IrqId: argument u8 for N must be an integer literal"},
		// A construction applies the refinement like a type does; the
		// specialization pass reports it through the same reporter.
		{name: "too many for a generic refinement's constructor", source: "main: (): i32 = {\n  id: IrqId[4] = IrqId[4, 4](u16(1))\n  0\n}\n", code: CodeRefinementShape, line: 9, column: 18, message: "refinement IrqId takes 1 constant argument(s), got 2"},
		// The head of an application is a type position like any other: a
		// name nothing declares is OAK-T1002 there too.
		{name: "arguments to a name nothing declares", source: "f: (x: Strng[u8]): u32 = 5\nmain: (): i32 = 0\n", code: CodeUnknownType, line: 8, column: 8, message: "unknown type Strng"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) { expectOneTypeArgumentDiagnostic(t, c) })
	}
}

// TestWellFormedTypeApplicationsAreAccepted is the control: a generic
// function's own type parameters, type arguments that are inferred and
// given explicitly, nested applications, const parameters, generic
// refinements, regions, phantom parameters and declarations used before
// they are declared all check without a diagnostic.
func TestWellFormedTypeApplicationsAreAccepted(t *testing.T) {
	cases := map[string]string{
		"generic functions, inferred and explicit": `
Option[T]: type = Some: T | None
Pair[A, B]: type = struct { a: A, b: B }
identity[T]: (value: T): T = value
wrap[T]: (value: T): Option[T] = .Some(value)
first[A, B]: (p: Pair[A, B]): A = p.a
or_else[T]: (o: Option[T], d: T): T = o ?
  | .Some(v) => v
  | .None => d
main: (): i32 = {
  a: u32 = identity(u32(7))
  b: u32 = identity[u32](7)
  o: Option[u32] = wrap(a)
  c: u32 = or_else(o, b)
  d: u32 = or_else[u32](.None, b)
  p: Pair[u8, u32] = Pair { a: 1, b: 2 }
  e: u8 = first(p)
  f: u8 = first[u8, u32](p)
  n: Option[Option[u8]] = .Some(.Some(e))
  q: Pair[Option[u8], Pair[u8, u8]]
  r: [2]Pair[u8, Option[u8]]
  a == c && d == b && e == f ? 0 | 1
}
`,
		"const parameters": `
Ring[T, N: u32]: type = struct { buffer: [N]T, head: u32 }
Block[N: u32]: type = struct { bytes: [N]u8 }
size[T, N: u32]: (r: Ring[T, N]): u32 = N
sum[N: u32]: (v: [N]u32): u32 = v[0]
main: (): i32 = {
  events: Ring[u8, 8]
  rings: [2]Ring[u8, 8]
  block: Block[16]
  blocks: [4]Block[16]
  a: [3]u32 = [1, 2, 3]
  n: u32 = size_of[Block[16]]() + size_of[Ring[u8, 8]]()
  size(events) == 8 && sum(a) == 1 && sum[3](a) == 1 && n > 0 ? 0 | 1
}
`,
		"generic refinements": `
IrqId[N: u32]: type = u16 where value < N
Table[N: u32]: type = struct { slot: IrqId[N], rows: [8]u8 }
make[N: u32]: (v: u16): IrqId[N] = IrqId[N](v)
route: (id: IrqId[4]): u16 = 1
main: (): i32 = {
  ids: [4]IrqId[4]
  t: Table[8]
  t.slot = make[8](u16(6))
  0
}
`,
		"regions": `
Cursor[R]: type = struct { data: View[u8, R], pos: u32 }
Tagged[T, R]: type = struct { data: View[u8, R], tag: T }
open[R]: (buf: View[u8, R]): Cursor[R] = Cursor { data: buf, pos: 0 }
advance[R]: (c: Cursor[R], n: u32): Cursor[R] = Cursor { data: c.data, pos: c.pos + n }
head[R]: (buf: View[u8, R]): View[u8, R] = buf
label[T, R]: (buf: View[u8, R], t: T): Tagged[T, R] = Tagged { data: buf, tag: t }
main: (): i32 = {
  bytes: [4]u8 = [1, 2, 3, 4]
  c: Cursor = open(bytes[:])
  t: Tagged[u32] = label(bytes[:], u32(3))
  c.pos == 0 && t.tag == 3 ? 0 | 1
}
`,
		// The region eraser used to rebuild `[K]f32` in a region function's
		// signature as the application `f32[K]` (regions.go); the element
		// type takes no arguments, so the array form has to survive it.
		"array lengths beside a region": `
Mat[R, N: u32, K: u32]: type = struct { data: View[f32, R] }
mat_of[R, N: u32, K: u32]: (data: View[f32, R]): Mat[R, N, K] = Mat { data: data }
dot_row[R, N: u32, K: u32]: (m: Mat[R, N, K], x: [K]f32): f32 = m.data[0] * x[0]
dot_all[R, N: u32, K: u32]: (m: Mat[R, N, K], x: [N*K]f32): f32 = m.data[0] * x[0]
main: (): i32 = {
  w: [6]f32
  x: [3]f32
  all: [6]f32
  m: Mat[2, 3] = mat_of[2, 3](w[:])
  a: f32 = dot_row(m, x)
  b: f32 = dot_all(m, all)
  a == b ? 0 | 1
}
`,
		"declarations in any order": `
use_later: (b: Box[Leaf]): u32 = 0
Holder: type = struct { later: Box[u8] }
Tree[T]: type = | Node: []Tree[T] | Tip: T
Even[T]: type = | More: []Odd[T] | Done
Odd[T]: type = | Next: []Even[T] | Stop: T
Box[T]: type = struct { value: T }
Leaf: type = struct { n: u8 }
main: (): i32 = 0
`,
		"phantom parameters, indexed sums and built-in applications": `
Option[T]: type = Some: T | None
Id[T]: type = u64
Idx[P]: type = struct { raw: u32 }
Thread: type = struct { id: u8 }
Expr[T]: type =
  | Int: i64 => Expr[i64]
  | Flag: Bool => Expr[Bool]
Counter: type = struct { hits: Atomic[u32] }
main: (): i32 = {
  a: Id[Thread]
  t: Idx[Thread]
  e: Expr[i64] = .Int(3)
  s: Str[Utf8] = "hi"
  n: u32 = size_of[Idx[Thread]]()
  t.raw == 0 && n == 4 ? 0 | 1
}
`,
	}
	for name, input := range cases {
		t.Run(name, func(t *testing.T) {
			tc := checkTypeArgumentSource(t, input)
			if errors := tc.Errors(); len(errors) != 0 {
				t.Fatalf("a well-formed program was rejected: %v", errors)
			}
		})
	}
}

// TestConstantArgumentOfASumTypeIsNotMisreported holds the check to its own
// answer. `Slot[8]` matches `Slot[N: u32]`, so it passes. The resolver does
// not implement const parameters on sum types: it reads an application that
// ends in a constant as an array of what stands before it, and resolves
// that prefix alone. The prefix is part of an application the check
// accepted, not `Slot` written without arguments.
func TestConstantArgumentOfASumTypeIsNotMisreported(t *testing.T) {
	tc := checkTypeArgumentSource(t, "Slot[N: u32]: type = | Full: [N]u8 | Empty\n"+
		"Tagged[T, N: u32]: type = | Full: [N]T | Empty\n"+
		"f: (s: Slot[8], t: Tagged[u8, 8]): u32 = 5\n"+
		"main: (): i32 = 0\n")
	if d := findDiagnosticByCode(tc, CodeTypeArguments); d != nil {
		t.Fatalf("an application that matches its declaration was reported: %s", d.Message)
	}
}

// TestConstraintsAreNotTypeApplications records what the one position
// outside the type resolver does: a constraint names a record shape or an
// interface (docs/spec/10-syntax.md section 9), so a generic type's name
// there is an unknown requirement and an application is no constraint at
// all. Both were rejected before the check of type applications existed.
func TestConstraintsAreNotTypeApplications(t *testing.T) {
	generic := checkTypeArgumentSource(t, typeArgumentDeclarations+"f[T: Option]: (x: T): u32 = 5\nmain: (): i32 = 0\n")
	if findDiagnosticByCode(generic, CodeConstraintRequirementMissing) == nil {
		t.Fatalf("a generic type's name as a constraint: want %s, got %v", CodeConstraintRequirementMissing, generic.Errors())
	}
	applied := checkTypeArgumentSource(t, typeArgumentDeclarations+"f[T: Pair[u8]]: (x: T): u32 = 5\nmain: (): i32 = 0\n")
	rejected := false
	for _, message := range applied.Errors() {
		rejected = rejected || strings.Contains(message, "invalid constraint expression")
	}
	if !rejected {
		t.Fatalf("an application as a constraint: want it refused as a constraint, got %v", applied.Errors())
	}
}

// TestBuiltinTypeNamesAreTheResolversOwn guards the list of types that
// take no arguments against the resolver: each name resolves without a
// declaration, and none falls through to the undeclared-name fallback.
func TestBuiltinTypeNamesAreTheResolversOwn(t *testing.T) {
	for name := range builtinTypeNames {
		tc := New(object.NewEnvironment())
		resolved := tc.parseTypeExpression(&ast.Identifier{Value: name})
		if resolved == nil {
			t.Errorf("%s: the resolver does not know the name", name)
			continue
		}
		if _, undeclared := resolved.(*ADTType); undeclared {
			t.Errorf("%s: the resolver reads the name as an undeclared sum type", name)
		}
	}
}
