package typechecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// inferredArgumentDeclarations are the seven lines every case below starts
// with: a generic sum type, one with two parameters and a variant without
// a payload, one whose parameter is a phantom, a sum type without
// parameters, a record with a field of an instance, a function that takes
// an instance and a generic function. A case's own source starts on line 8.
const inferredArgumentDeclarations = "Option[T]: type = Some: T | None\n" +
	"Either[A, B]: type = | Left: A | Right: B | Neither\n" +
	"Tagged[P]: type = | V: u8\n" +
	"Color: type = | Red | Green\n" +
	"Holder: type = struct { o: Option[u8], n: u8 }\n" +
	"take: (o: Option[u8]): i32 = o ? | .Some(v) => 1 | .None => 7\n" +
	"or_else[T]: (o: Option[T], d: T): T = o ? | .Some(v) => v | .None => d\n"

// checkInferredArgumentSource checks a program the parser accepts whole.
// held says whether the checker is held to what the code generator lowers
// (SetCompiledLaneChecks): `oak vet` and a build are, `oak prove` and the
// REPL are not.
func checkInferredArgumentSource(t *testing.T, input string, held bool) *TypeChecker {
	t.Helper()
	p := parser.New(scanner.New(input))
	program := p.ParseProgram()
	if errors := p.Errors(); len(errors) != 0 {
		t.Fatalf("the case does not parse: %v", errors)
	}
	tc := New(object.NewEnvironment())
	tc.SetCompiledLaneChecks(held)
	tc.CheckProgram(program)
	return tc
}

// diagnosticsWithCode returns the checker's diagnostics of one code.
func diagnosticsWithCode(tc *TypeChecker, code string) []*diagnostic.Diagnostic {
	var found []*diagnostic.Diagnostic
	for _, d := range tc.Diagnostics() {
		if d.Code == code {
			found = append(found, d)
		}
	}
	return found
}

// undeterminedCases are the positions that accept a type the checker
// inferred, each with a constructor of a generic sum type that no position
// gives an instantiation. The fix of type-system F5 (#1062) left them
// open: `oak vet` accepted each one and the build stopped in the C
// compiler on `oak_Option`, a tagged union that is emitted for
// instantiations only.
var undeterminedCases = []struct {
	name, source string
	line, column int // 1-based, of the binding's name or of the value
	message      string
	help         string // a fragment of the help, "" when the case does not pin it
}{
	{"local binding", "main: (): i32 {\n  x := Option.None\n  0\n}\n", 9, 3,
		"variable x: type parameter T of Option is not determined:", "`x: Option[u8] = .None`"},
	{"global binding", "g := Option.None\nmain: (): i32 = 0\n", 8, 1,
		"variable g: type parameter T of Option is not determined:", "`g: Option[u8] = .None`"},
	{"shorthand", "main: (): i32 {\n  x := .None\n  0\n}\n", 9, 3,
		"variable x: type parameter T of Option is not determined:", "`x: Option[u8] = .None`"},
	{"array literal", "main: (): i32 {\n  a := [Option.None, Option.None]\n  0\n}\n", 9, 3,
		"variable a: type parameter T of Option is not determined (the inferred type is []Option):", "`a: [2]Option[u8] = [...]`"},
	{"result of a function literal", "main: (): i32 {\n  mk := fn() { Option.None }\n  0\n}\n", 9, 3,
		"variable mk: type parameter T of Option is not determined (the inferred type is ", "`Option[u8]` in place of `Option`"},
	{"arms of a conditional", "main: (): i32 {\n  c := true\n  x := c ? | true => Option.None | false => Option.None\n  0\n}\n", 10, 3,
		"variable x: type parameter T of Option is not determined:", ""},
	{"two parameters", "main: (): i32 {\n  e := Either.Neither\n  0\n}\n", 9, 3,
		"variable e: type parameters A and B of Either are not determined:", "`e: Either[u8, u8] = .Neither`"},
	{"phantom parameter", "main: (): i32 {\n  t := .V(7)\n  0\n}\n", 9, 3,
		"variable t: type parameter P of Tagged is not determined:", "`t: Tagged[u8] = .V(...)`"},
	{"loop body", "main: (): i32 {\n  i: u8 = 0\n  while i < 3 {\n    x := Option.None\n    i = i + 1\n  }\n  0\n}\n", 11, 5,
		"variable x: type parameter T of Option is not determined:", ""},
	{"arm of a match", "main: (): i32 {\n  c := true\n  c ? | true => {\n    x := Option.None\n    7\n  } | false => 1\n}\n", 11, 5,
		"variable x: type parameter T of Option is not determined:", ""},
	{"value a match inspects", "main: (): i32 = Option.None ? | .Some(v) => 1 | .None => 7\n", 8, 23,
		"match scrutinee: type parameter T of Option is not determined:", "bind it with an annotation, `x: Option[u8] = ...`"},
	{"element of a literal a match inspects", "main: (): i32 = [Option.None, Option.None][0] ? | .Some(v) => 1 | .None => 7\n", 8, 43,
		"match scrutinee: type parameter T of Option is not determined:", ""},
	{"expression statement", "main: (): i32 {\n  Option.None\n  0\n}\n", 9, 9,
		"expression statement: type parameter T of Option is not determined:", ""},
	{"discard", "main: (): i32 {\n  _ = Option.None\n  0\n}\n", 9, 13,
		"expression statement: type parameter T of Option is not determined:", ""},
	// The body of a generic function is checked where the function is
	// instantiated, and the binding in it is one binding.
	{"body of a generic function", "mk[T]: (d: T): i32 {\n  x := Option.None\n  7\n}\nmain: (): i32 = mk(u8(1)) + mk(u8(2))\n", 9, 3,
		"variable x: type parameter T of Option is not determined:", ""},
	// The value is reported where it is first accepted. A copy, an
	// element and the match that inspects the binding carry the same
	// value.
	{"copy and match of the binding", "main: (): i32 {\n  x := Option.None\n  y := x\n  x ? | .Some(v) => 1 | .None => 7\n}\n", 9, 3,
		"variable x: type parameter T of Option is not determined:", ""},
	{"element of the binding", "main: (): i32 {\n  a := [Option.None, Option.None]\n  a[0] ? | .Some(v) => 1 | .None => 7\n}\n", 9, 3,
		"variable a: type parameter T of Option is not determined (the inferred type is []Option):", ""},
}

// TestUndeterminedTypeParameterIsRefusedWhereItIsAccepted holds the
// compiled lanes' restriction (docs/spec/90-backend.md section 5b): each
// case raises one diagnostic, at the position that accepted the inferred
// type, which names the parameter and how to give it, and which the
// checker marks as the lanes' and not the language's.
func TestUndeterminedTypeParameterIsRefusedWhereItIsAccepted(t *testing.T) {
	for _, c := range undeterminedCases {
		t.Run(c.name, func(t *testing.T) {
			tc := checkInferredArgumentSource(t, inferredArgumentDeclarations+c.source, true)
			found := diagnosticsWithCode(tc, CodeUndeterminedTypeParameter)
			if len(found) != 1 {
				t.Fatalf("want one %s, got %d among %v", CodeUndeterminedTypeParameter, len(found), tc.Errors())
			}
			d := found[0]
			if !strings.Contains(d.Message, c.message) {
				t.Fatalf("the diagnostic says %q, want a message containing %q", d.Message, c.message)
			}
			if line, column := d.Range.Start.Line+1, d.Range.Start.Character+1; line != c.line || column != c.column {
				t.Fatalf("reported at %d:%d, want %d:%d (%q)", line, column, c.line, c.column, d.Message)
			}
			if !strings.Contains(d.PlainText(), c.help) {
				t.Fatalf("the help is not the annotation that gives the argument: want %q in\n%s", c.help, d.PlainText())
			}
			if !tc.CompiledLaneRefusal(d) {
				t.Fatalf("the diagnostic is not marked as a restriction of the compiled lanes: %s", d.Message)
			}
			// The value keeps its type, so the restriction is the only
			// error it causes. A binding of the package is refused for
			// one thing more, which is not about its type: a variant is
			// no constant initializer, and the compiled lanes run none
			// (docs/spec/60-effects-allocation.md section 10a).
			for _, other := range tc.Diagnostics() {
				if other.Code == CodeGlobalInitializerNotConstant && c.name == "global binding" && tc.CompiledLaneRefusal(other) {
					continue
				}
				if other != d && other.Severity == diagnostic.SeverityError {
					t.Fatalf("a second error beside the restriction: %s %s", other.Code, other.Message)
				}
			}
		})
	}
}

// TestUndeterminedTypeParameterIsKeptWhereNothingIsGenerated checks the
// same programs as `oak prove` and the REPL check them: the interpreter
// holds declarations and builds the value, so the checker admits it
// (docs/spec/30-adts-patterns.md sections 1a and 2).
func TestUndeterminedTypeParameterIsKeptWhereNothingIsGenerated(t *testing.T) {
	for _, c := range undeterminedCases {
		t.Run(c.name, func(t *testing.T) {
			tc := checkInferredArgumentSource(t, inferredArgumentDeclarations+c.source, false)
			if errors := tc.Errors(); len(errors) != 0 {
				t.Fatalf("a check that generates nothing refused the program: %v", errors)
			}
			if found := diagnosticsWithCode(tc, CodeUndeterminedTypeParameter); len(found) != 0 {
				t.Fatalf("the restriction was reported with the compiled lanes' checks off: %s", found[0].Message)
			}
		})
	}
}

// TestTypeArgumentsFromThePositionAreAccepted is the control: a constructor
// whose position has a type takes its instantiation from it, on every
// lane, and a sum type without parameters needs none. The constructors are
// written in the shorthand: a compilation rewrites the qualified form to
// the same node before it checks (compiler/variants.go), and the tests of
// the compiler package build and run that form in each of these positions.
func TestTypeArgumentsFromThePositionAreAccepted(t *testing.T) {
	for _, c := range []struct{ name, source string }{
		{"annotated binding", "main: (): i32 {\n  x: Option[u8] = .None\n  take(x)\n}\n"},
		{"annotated global", "g: Option[u8] = .None\nmain: (): i32 = take(g)\n"},
		{"parameter", "main: (): i32 = take(.None)\n"},
		{"result of an expression body", "g: (): Option[u8] = .None\nmain: (): i32 = take(g())\n"},
		{"result of a return", "g: (): Option[u8] {\n  return .None\n}\nmain: (): i32 = take(g())\n"},
		{"result of a block", "g: (): Option[u8] {\n  .None\n}\nmain: (): i32 = take(g())\n"},
		{"result of a typed function literal", "main: (): i32 {\n  mk := fn(): Option[u8] = .None\n  take(mk())\n}\n"},
		{"result of a generic function", "mk[T]: (d: T): Option[T] = .None\nmain: (): i32 = mk(u8(1)) ? | .Some(v) => 1 | .None => 7\n"},
		{"binding inferred from a call", "g: (): Option[u8] = .None\nmain: (): i32 {\n  x := g()\n  take(x)\n}\n"},
		{"array with a type", "main: (): i32 {\n  a: [2]Option[u8] = [.None, .None]\n  take(a[0])\n}\n"},
		{"field of a record literal", "main: (): i32 {\n  h := Holder { o: .None, n: 1 }\n  take(h.o)\n}\n"},
		{"assignment", "main: (): i32 {\n  x: Option[u8] = .Some(3)\n  x = .None\n  take(x)\n}\n"},
		{"element store", "main: (): i32 {\n  a: [2]Option[u8]\n  a[0] = .None\n  take(a[0])\n}\n"},
		{"field store", "main: (): i32 {\n  h: Holder\n  h.o = .None\n  take(h.o)\n}\n"},
		{"argument of a generic call bound by another", "main: (): i32 = i32(or_else(.None, u8(7)))\n"},
		{"payload", "main: (): i32 {\n  x: Option[Option[u8]] = .Some(.None)\n  x ? | .Some(v) => take(v) | .None => 1\n}\n"},
		{"arms with a type", "main: (): i32 {\n  c := true\n  x: Option[u8] = c ? | true => .None | false => .Some(1)\n  take(x)\n}\n"},
		{"sum type without parameters", "main: (): i32 {\n  c := Color.Red\n  cs := [Color.Red, Color.Green]\n  c ? | .Red => 7 | .Green => 1\n}\n"},
	} {
		for _, held := range []bool{true, false} {
			name := c.name + ", checked alone"
			if held {
				name = c.name + ", held to the code generator"
			}
			t.Run(name, func(t *testing.T) {
				tc := checkInferredArgumentSource(t, inferredArgumentDeclarations+c.source, held)
				errors := tc.Errors()
				if held && c.name == "annotated global" {
					// The binding has its type from its annotation, and
					// the compiled lanes refuse it for its initializer
					// alone: a variant is no constant initializer
					// (docs/spec/60-effects-allocation.md section 10a).
					refused := diagnosticsWithCode(tc, CodeGlobalInitializerNotConstant)
					if len(errors) != 1 || len(refused) != 1 || !tc.CompiledLaneRefusal(refused[0]) {
						t.Fatalf("want the one refusal of the initializer, %s, for the compiled lanes, got %v", CodeGlobalInitializerNotConstant, errors)
					}
					return
				}
				if len(errors) != 0 {
					t.Fatalf("a well-formed program was rejected: %v", errors)
				}
			})
		}
	}
}

// TestUndeterminedRecordFieldIsTheShapesToReport records what the one
// remaining position of an inferred type does. A record literal that names
// no type makes a shape, and a shape that no declaration names is refused
// by the compiled lanes as a value of its own (OAK-T0901): declared, the
// record gives its field a type, and the constructor takes it.
func TestUndeterminedRecordFieldIsTheShapesToReport(t *testing.T) {
	tc := checkInferredArgumentSource(t, inferredArgumentDeclarations+"main: (): i32 {\n  r := { o: Option.None }\n  0\n}\n", true)
	if found := diagnosticsWithCode(tc, CodeNotValueType); len(found) != 1 {
		t.Fatalf("want one %s for the shape, got %v", CodeNotValueType, tc.Errors())
	}
	if found := diagnosticsWithCode(tc, CodeUndeterminedTypeParameter); len(found) != 0 {
		t.Fatalf("the field of a refused shape was reported as well: %s", found[0].Message)
	}
}
