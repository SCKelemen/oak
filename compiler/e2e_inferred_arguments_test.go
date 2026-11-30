package compiler

import (
	"errors"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/modules"
)

// Type arguments that nothing gives: the three points the fix of
// type-system F5 (#1062) left open. Each program passed `oak vet` and
// stopped in the C compiler.
//
//   - A constructor of a generic sum type that no position types,
//     `x := Option.None`, is a value of the declaration with no argument.
//     The interpreter builds it; a compiled lane has no instantiation to
//     lay out and refuses it (OAK-T1005, docs/spec/90-backend.md section
//     5b).
//   - A sum type declared with a const parameter has no instance on any
//     lane. Its application is refused for every command and its
//     declaration for the compiled lanes (OAK-T1006,
//     docs/spec/20-types.md section 11.0).
//   - A view or a span whose second argument is no region is not a type
//     (OAK-T1004, docs/spec/50-borrowing.md section 8c).

// codeGeneratorStages are the compilations held to what the code generator
// lowers: `oak vet`, lowering, and C emission.
var codeGeneratorStages = []struct {
	name string
	run  func(Compilation) error
}{
	{"WithCodegenChecks", func(comp Compilation) error { _, err := comp.WithCodegenChecks().Check().Get(); return err }},
	{"Lower", func(comp Compilation) error { _, err := comp.Lower().Get(); return err }},
	{"EmitC", func(comp Compilation) error { _, err := comp.EmitC().Get(); return err }},
}

const optionDeclaration = "Option[T]: type =\n  | Some: T\n  | None\n"

// A value of a generic sum type that no position gives its arguments is
// refused by each compilation held to the code generator, in the values
// phase, with one diagnostic at the position that accepted the inferred
// type. A compilation that only checks admits the program and the
// interpreter runs it, which is what `oak prove` and the REPL do.
func TestUndeterminedSumArgumentsFollowTheCompilation(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		line, column int    // 1-based position of the primary range
		message      string // a fragment of the current wording
		want         int64  // what main returns in the interpreter
	}{
		{"binding", optionDeclaration + "main: (): i32 {\n  x := Option.None\n  0\n}\n",
			5, 3, "variable x: type parameter T of Option is not determined", 0},
		{"binding that is matched", optionDeclaration + "main: (): i32 {\n  x := Option.None\n  x ?\n    | .Some(v) => 1\n    | .None => 7\n}\n",
			5, 3, "variable x: type parameter T of Option is not determined", 7},
		{"array literal", optionDeclaration + "main: (): i32 {\n  a := [Option.None, Option.None]\n  a[1] ?\n    | .Some(v) => 1\n    | .None => 7\n}\n",
			5, 3, "variable a: type parameter T of Option is not determined (the inferred type is []Option)", 7},
		{"shorthand", optionDeclaration + "main: (): i32 {\n  x := .None\n  0\n}\n",
			5, 3, "variable x: type parameter T of Option is not determined", 0},
		{"value a match inspects", optionDeclaration + "main: (): i32 =\n  Option.None ?\n    | .Some(v) => 1\n    | .None => 7\n",
			5, 9, "match scrutinee: type parameter T of Option is not determined", 7},
		{"expression statement", optionDeclaration + "main: (): i32 {\n  Option.None\n  7\n}\n",
			5, 9, "expression statement: type parameter T of Option is not determined", 7},
		{"phantom parameter", "Tagged[P]: type =\n  | V: u8\nmain: (): i32 {\n  t := Tagged.V(7)\n  t ?\n    | .V(n) => i32(n)\n}\n",
			4, 3, "variable t: type parameter P of Tagged is not determined", 7},
		{"body of a generic function", optionDeclaration + "mk[T]: (d: T): i32 {\n  x := Option.None\n  7\n}\nmain: (): i32 {\n  a: i32 = mk(u8(1))\n  b: i32 = mk(u16(1))\n  a + b - 7\n}\n",
			5, 3, "variable x: type parameter T of Option is not determined", 7},
	} {
		t.Run(tc.name, func(t *testing.T) {
			comp := New().WithSource("inferred_arguments.oak", tc.source)
			for _, stage := range codeGeneratorStages {
				var rejected *DiagnosticError
				if err := stage.run(comp); !errors.As(err, &rejected) || rejected.Phase != "values" {
					t.Fatalf("%s: want a rejection by the values phase, got %v", stage.name, err)
				}
				if len(rejected.Diagnostics) != 1 {
					t.Fatalf("%s: %d diagnostics, want 1:\n%v", stage.name, len(rejected.Diagnostics), rejected)
				}
				d := rejected.Diagnostics[0]
				if string(d.Code) != "OAK-T1005" || !strings.Contains(d.Message, tc.message) {
					t.Fatalf("%s: want OAK-T1005 saying %q, got %s", stage.name, tc.message, d.PlainText())
				}
				if d.Range.Start.Line+1 != tc.line || d.Range.Start.Character+1 != tc.column {
					t.Fatalf("%s: OAK-T1005 at %d:%d, want %d:%d", stage.name, d.Range.Start.Line+1, d.Range.Start.Character+1, tc.line, tc.column)
				}
			}
			if _, err := comp.Check().Get(); err != nil {
				t.Fatalf("a compilation that only checks refuses the program: %v", err)
			}
			if got := interpretChecked(t, tc.source); got != tc.want {
				t.Fatalf("the interpreter gives %d, want %d", got, tc.want)
			}
		})
	}
}

// The sum type of an imported package is held like a local one. The name
// the checker sees is the package's internal one, and a command prints it
// demangled, as DiagnosticError.Error does.
func TestUndeterminedArgumentsOfAnImportedSumType(t *testing.T) {
	files := map[string]string{"main.oak": "package main\n\nimport(\"example.com/arity/shapes\")\n\nmain: (): i32 {\n  m := shapes.Maybe.None\n  0\n}\n"}
	for name, text := range typeArgumentModule {
		files[name] = text
	}
	dir := writeModule(t, files)
	_, err := New().WithPackageDir(dir).WithCodegenChecks().Check().Get()
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) || rejected.Phase != "values" || len(rejected.Diagnostics) != 1 {
		t.Fatalf("held to the code generator: want one diagnostic of the values phase, got %v", err)
	}
	d := rejected.Diagnostics[0]
	if string(d.Code) != "OAK-T1005" || !strings.Contains(modules.DemangleText(d.Message), "variable m: type parameter T of example.com/arity/shapes.Maybe is not determined") {
		t.Fatalf("want OAK-T1005 naming the package's sum type, got %s", modules.DemangleText(d.PlainText()))
	}
	if line := d.Range.Start.Line + 1; line != 6 {
		t.Fatalf("reported on line %d, want the binding's line 6", line)
	}
	if _, err := New().WithPackageDir(dir).Check().Get(); err != nil {
		t.Fatalf("a compilation that only checks refuses the program: %v", err)
	}
}

// A constructor whose position has a type takes its instantiation from it:
// an annotated binding, a parameter, a receiver, a result, an element, a
// field, an assignment, the payload of another constructor, and a generic
// call that another argument binds. Each program compiles, runs and agrees
// with the interpreter.
func TestSumArgumentsFromThePositionBuildAndRun(t *testing.T) {
	cases := []struct {
		name, source string
		want         int
	}{
		{"bindings_parameters_results", optionDeclaration + `
take: (o: Option[u8]): i32 =
  o ?
    | .Some(v) => i32(v)
    | .None => 1
none: (): Option[u8] = Option.None
later: (): Option[u8] {
  return Option.None
}
tail: (): Option[u8] {
  Option.None
}
main: (): i32 {
  a: Option[u8] = .None
  b: Option[u8] = Option.None
  c: Option[u8] = .Some(3)
  c = Option.None
  take(a) + take(b) + take(c) + take(.None) + take(Option.None) + Option.None.take() + take(none()) - take(later()) + take(tail())
}
`, 7},
		{"elements_fields_payloads", optionDeclaration + `
Holder: type = struct {
  o: Option[u8]
  n: u8
}
take: (o: Option[u8]): i32 =
  o ?
    | .Some(v) => i32(v)
    | .None => 1
main: (): i32 {
  xs: [2]Option[u8] = [Option.None, Option.None]
  ys: [2]Option[u8]
  ys[0] = Option.None
  h := Holder { o: Option.None, n: 2 }
  k: Holder
  k.o = Option.None
  nested: Option[Option[u8]] = .Some(Option.None)
  inner: i32 = nested ?
    | .Some(v) => take(v)
    | .None => 40
  take(xs[1]) + take(ys[0]) + take(h.o) + take(k.o) + inner + i32(h.n)
}
`, 7},
		{"generic_calls_and_arms", optionDeclaration + `
or_else[T]: (o: Option[T], d: T): T =
  o ?
    | .Some(v) => v
    | .None => d
make[T]: (d: T): Option[T] = Option.None
main: (): i32 {
  pick := true
  chosen: Option[u8] = pick ?
    | true => Option.None
    | false => .Some(9)
  made: i32 = make(u8(1)) ?
    | .Some(v) => 30
    | .None => 2
  i32(or_else(Option.None, u8(4))) + i32(or_else(chosen, u8(1))) + made
}
`, 7},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if code, abnormal := buildAndRun(t, tc.name, tc.source); abnormal || code != tc.want {
				t.Fatalf("exit=(%d, abnormal=%v), want %d", code, abnormal, tc.want)
			}
			if result := interpretChecked(t, tc.source); result != int64(tc.want) {
				t.Fatalf("interpreter: got %d, want %d", result, tc.want)
			}
		})
	}
}

const slotDeclaration = "Slot[N: u32]: type =\n  | Full: [N]u8\n  | Empty\n"

// The declaration of a sum type with a const parameter follows the
// compilation, like the value above: a compilation held to the code
// generator refuses it at the parameter, in the values phase and with
// nothing else, and a compilation that only checks keeps it, because the
// interpreter builds `Slot.Empty` as a value of the declaration.
func TestConstParameterOnASumTypeFollowsTheCompilation(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		want         int64 // what main returns in the interpreter
	}{
		{"declaration alone", slotDeclaration + "main: (): i32 = 7\n", 7},
		{"constructor that no position types", slotDeclaration + "main: (): i32 {\n  s := Slot.Empty\n  s ?\n    | .Full(b) => 1\n    | .Empty => 7\n}\n", 7},
	} {
		t.Run(tc.name, func(t *testing.T) {
			comp := New().WithSource("const_parameter.oak", tc.source)
			for _, stage := range codeGeneratorStages {
				var rejected *DiagnosticError
				if err := stage.run(comp); !errors.As(err, &rejected) || rejected.Phase != "values" {
					t.Fatalf("%s: want a rejection by the values phase, got %v", stage.name, err)
				}
				if len(rejected.Diagnostics) != 1 {
					t.Fatalf("%s: %d diagnostics, want 1:\n%v", stage.name, len(rejected.Diagnostics), rejected)
				}
				d := rejected.Diagnostics[0]
				if string(d.Code) != "OAK-T1006" || !strings.Contains(d.Message, "sum type Slot: const parameter N") || !strings.Contains(d.Message, "not settled") {
					t.Fatalf("%s: want OAK-T1006 for the declaration, got %s", stage.name, d.PlainText())
				}
				if d.Range.Start.Line+1 != 1 || d.Range.Start.Character+1 != 6 {
					t.Fatalf("%s: OAK-T1006 at %d:%d, want 1:6", stage.name, d.Range.Start.Line+1, d.Range.Start.Character+1)
				}
			}
			if _, err := comp.Check().Get(); err != nil {
				t.Fatalf("a compilation that only checks refuses the program: %v", err)
			}
			if got := interpretChecked(t, tc.source); got != tc.want {
				t.Fatalf("the interpreter gives %d, want %d", got, tc.want)
			}
		})
	}
}

// everyStage is every compilation: the one that only checks, and the ones
// held to the code generator.
var everyStage = append([]struct {
	name string
	run  func(Compilation) error
}{
	{"Check", func(comp Compilation) error { _, err := comp.Check().Get(); return err }},
}, codeGeneratorStages...)

// An application that gives a sum type's const parameter an argument is
// not a type for any compilation: no lane makes the instance. It was read
// as an array of the sum type, `[8]Slot`, and the build stopped in the C
// compiler on `oak_Slot`.
func TestConstArgumentOfASumTypeIsRefusedByEveryCompilation(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		line, column int
	}{
		{"binding", slotDeclaration + "main: (): i32 {\n  s: Slot[8]\n  0\n}\n", 5, 6},
		{"binding with an initializer", slotDeclaration + "main: (): i32 {\n  s: Slot[8] = .Empty\n  0\n}\n", 5, 6},
		{"parameter", slotDeclaration + "count: (s: Slot[8]): i32 = 7\nmain: (): i32 = 0\n", 4, 12},
	} {
		t.Run(tc.name, func(t *testing.T) {
			for _, stage := range everyStage {
				var rejected *DiagnosticError
				if err := stage.run(New().WithSource("const_argument.oak", tc.source)); !errors.As(err, &rejected) || rejected.Phase != "typecheck" {
					t.Fatalf("%s: want a rejection by the typecheck phase, got %v", stage.name, err)
				}
				found := false
				for _, d := range rejected.Diagnostics {
					if strings.Contains(d.Message, "]Slot") {
						t.Fatalf("%s: the application was read as an array: %s", stage.name, d.Message)
					}
					if string(d.Code) != "OAK-T1006" || !strings.Contains(d.Message, "Slot[8]: const parameter N of the sum type Slot takes no argument") {
						continue
					}
					if d.Range.Start.Line+1 != tc.line || d.Range.Start.Character+1 != tc.column {
						t.Fatalf("%s: OAK-T1006 at %d:%d, want %d:%d", stage.name, d.Range.Start.Line+1, d.Range.Start.Character+1, tc.line, tc.column)
					}
					found = true
				}
				if !found {
					t.Fatalf("%s: no OAK-T1006 for the application among:\n%v", stage.name, rejected)
				}
			}
		})
	}
}

// A view or a span whose second argument is not a region of the enclosing
// declaration is refused by every compilation, where it is written.
// `View[u8, u32]` resolved to a generic type called View and reached the C
// compiler as `oak_View_u8_u32`.
func TestRegionArgumentIsRefusedByEveryCompilation(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		line, column int
		message      string
	}{
		{"view parameter", "f: (v: View[u8, u32]): i32 = 0\nmain: (): i32 = 0\n", 1, 8, "View[u8, u32]: u32 is a type"},
		{"span parameter", "f: (v: Span[u8, u32]): i32 = 0\nmain: (): i32 = 0\n", 1, 8, "Span[u8, u32]: u32 is a type"},
		{"local", "main: (): i32 {\n  x: View[u8, u32]\n  0\n}\n", 2, 6, "View[u8, u32]: u32 is a type"},
		{"alias", "Bytes: type = View[u8, u32]\nmain: (): i32 = 0\n", 1, 15, "View[u8, u32]: u32 is a type"},
		{"constant", "f: (v: View[u8, 8]): i32 = 0\nmain: (): i32 = 0\n", 1, 8, "View[u8, 8]: 8 is a constant"},
		{"parameter of another declaration", "id[Q]: (v: Q): Q = v\nf: (v: View[u8, Q]): i32 = 0\nmain: (): i32 = i32(id(u8(0)))\n", 2, 8, "View[u8, Q]: Q is a type parameter of another declaration and no region where this type is written"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			for _, stage := range everyStage {
				var rejected *DiagnosticError
				if err := stage.run(New().WithSource("region_argument.oak", tc.source)); !errors.As(err, &rejected) || rejected.Phase != "typecheck" {
					t.Fatalf("%s: want a rejection by the typecheck phase, got %v", stage.name, err)
				}
				found := false
				for _, d := range rejected.Diagnostics {
					if string(d.Code) != "OAK-T1004" || !strings.Contains(d.Message, tc.message) {
						continue
					}
					if d.Range.Start.Line+1 != tc.line || d.Range.Start.Character+1 != tc.column {
						t.Fatalf("%s: OAK-T1004 at %d:%d, want %d:%d", stage.name, d.Range.Start.Line+1, d.Range.Start.Character+1, tc.line, tc.column)
					}
					found = true
				}
				if !found {
					t.Fatalf("%s: no OAK-T1004 saying %q among:\n%v", stage.name, tc.message, rejected)
				}
			}
		})
	}
}

// A generic declaration that applies View or Span to its own parameter is a
// template, which no lane emits. Its instance has a type in the region's
// place and reached the C compiler as `oak_View_u8_u8`: a compilation held
// to the code generator refuses it where the template writes it. The
// interpreter never builds that payload and runs the other variant, so a
// compilation that only checks keeps the program.
func TestRegionTemplateInstanceFollowsTheCompilation(t *testing.T) {
	const source = "Msg[R]: type =\n  | Data: View[u8, R]\n  | End\nmain: (): i32 {\n  m: Msg[u8] = .End\n  m ?\n    | .Data(v) => 1\n    | .End => 7\n}\n"
	comp := New().WithSource("region_template.oak", source)
	for _, stage := range codeGeneratorStages {
		var rejected *DiagnosticError
		if err := stage.run(comp); !errors.As(err, &rejected) || rejected.Phase != "values" {
			t.Fatalf("%s: want a rejection by the values phase, got %v", stage.name, err)
		}
		if len(rejected.Diagnostics) != 1 {
			t.Fatalf("%s: %d diagnostics, want 1:\n%v", stage.name, len(rejected.Diagnostics), rejected)
		}
		d := rejected.Diagnostics[0]
		if string(d.Code) != "OAK-T1004" || !strings.Contains(d.Message, "View[u8, u8]: u8 is a type") {
			t.Fatalf("%s: want OAK-T1004 for the instance, got %s", stage.name, d.PlainText())
		}
		if d.Range.Start.Line+1 != 2 || d.Range.Start.Character+1 != 11 {
			t.Fatalf("%s: OAK-T1004 at %d:%d, want 2:11", stage.name, d.Range.Start.Line+1, d.Range.Start.Character+1)
		}
	}
	if _, err := comp.Check().Get(); err != nil {
		t.Fatalf("a compilation that only checks refuses the program: %v", err)
	}
	if got := interpretChecked(t, source); got != 7 {
		t.Fatalf("the interpreter gives %d, want 7", got)
	}
	// The template alone, and its other variant taken by inference, are
	// what they were: the first builds, the second is the undetermined
	// parameter of TestUndeterminedSumArgumentsFollowTheCompilation.
	const template = "Msg[R]: type =\n  | Data: View[u8, R]\n  | End\nmain: (): i32 = 7\n"
	if code, abnormal := buildAndRun(t, "region_template_alone", template); abnormal || code != 7 {
		t.Fatalf("the template alone: exit=(%d, abnormal=%v), want 7", code, abnormal)
	}
}

// A region that the enclosing function or record declares is erased with
// its application: views and spans with a region, beside a type parameter
// and inside a record, compile, run and agree with the interpreter.
func TestRegionsOfTheEnclosingDeclarationBuildAndRun(t *testing.T) {
	const program = `
Cursor[R]: type = struct { data: View[u8, R], pos: u32 }

first[R]: (v: View[u8, R]): u8 = v[0]
rest[R]: (v: View[u8, R]): View[u8, R] = v[1:len(v)]
head[T, R]: (v: View[T, R]): T = v[0]
fill[R]: (s: Span[u8, R], b: u8): Span[u8, R] {
  s[0] = b
  s
}
open[R]: (buf: View[u8, R]): Cursor[R] = Cursor { data: buf, pos: 2 }
peek[R]: (c: Cursor[R]): u8 = c.data[c.pos]

main: (): i32 {
  a: [4]u8 = [1, 2, 3, 4]
  b: [4]u8
  s := fill(span(&b), 5)
  c := open(a[0:4])
  i32(first(rest(a[0:4]))) + i32(head(a[0:4])) + i32(s[0]) + i32(peek(c)) - 4
}
`
	if code, abnormal := buildAndRun(t, "regions_of_the_declaration", program); abnormal || code != 7 {
		t.Fatalf("exit=(%d, abnormal=%v), want 7", code, abnormal)
	}
	if result := interpretChecked(t, program); result != 7 {
		t.Fatalf("interpreter: got %d, want 7", result)
	}
}
