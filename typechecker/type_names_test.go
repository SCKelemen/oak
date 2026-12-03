package typechecker

import (
	"strings"
	"testing"
)

// typeNameDeclarations are the lines every case below starts with: a
// record, a struct, a refinement, a composition, an interface, a sum type
// and a generic record, and two functions that take a value. A case's own
// source starts on line 10.
const typeNameDeclarations = "P: type = { n: u32 }\n" +
	"Q: type = struct { n: u32 }\n" +
	"Small: type = u32 where value < u32(100)\n" +
	"PM: type = P & { m: u32 }\n" +
	"Sized: interface = fn (self) size() -> u32\n" +
	"S: type = | A | B: u32\n" +
	"Box[X]: type = struct { v: X }\n" +
	"take: (v: Q): u32 = u32(42)\n" +
	"keep[K]: (v: K): u32 = u32(42)\n"

// typeNameCases are the positions a value stands in, each with the name of
// a type there. `oak vet` accepted every one, and a build wrote the name
// into the C, where the C compiler stopped on an identifier the program
// never declared (road map gate G12, library request D50).
var typeNameCases = []struct {
	name, source string
	line, column int // 1-based, of the name
	typeName     string
	use          string
}{
	{"statement", "main: (): i32 {\n  P\n  0\n}\n", 11, 3, "P", "a value is evaluated"},
	{"discard", "main: (): i32 {\n  _ = Q\n  0\n}\n", 11, 7, "Q", "a value is evaluated"},
	{"inferred binding", "main: (): i32 {\n  x := P\n  0\n}\n", 11, 8, "P", "a value is evaluated"},
	{"annotated binding", "main: (): i32 {\n  x: Q = Q\n  0\n}\n", 11, 10, "Q", "a value is evaluated"},
	{"global binding", "G := Q\nmain: (): i32 = 0\n", 10, 6, "Q", "a value is evaluated"},
	{"argument", "main: (): i32 {\n  n: u32 = take(Q)\n  0\n}\n", 11, 17, "Q", "a value is evaluated"},
	{"argument of a generic function", "main: (): i32 {\n  n: u32 = keep(Q)\n  0\n}\n", 11, 17, "Q", "a value is evaluated"},
	{"result", "make: (): Q = Q\nmain: (): i32 = 0\n", 10, 15, "Q", "a value is evaluated"},
	{"field of a typed literal", "W: type = struct { f: Q }\nmain: (): i32 {\n  w: W = W { f: Q }\n  0\n}\n", 12, 17, "Q", "a value is evaluated"},
	{"field of a statement", "main: (): i32 {\n  { q: P }\n  0\n}\n", 11, 8, "P", "a value is evaluated"},
	{"element", "main: (): i32 {\n  a: [2]Q = [Q, Q]\n  0\n}\n", 11, 14, "Q", "a value is evaluated"},
	{"operand", "main: (): i32 {\n  same: Bool = Q == Q\n  0\n}\n", 11, 16, "Q", "a value is evaluated"},
	{"arm", "main: (): i32 {\n  c := true\n  x := c ? Q | Q\n  0\n}\n", 12, 12, "Q", "a value is evaluated"},
	{"value a match inspects", "main: (): i32 = P ? | _ => 0\n", 10, 17, "P", "a value is evaluated"},
	{"receiver of a field", "main: (): i32 {\n  n := P.n\n  0\n}\n", 11, 8, "P", "a value is evaluated"},
	{"assigned to", "main: (): i32 {\n  Q = Q { n: 1 }\n  0\n}\n", 11, 3, "Q", "a value is assigned"},
	{"refinement", "main: (): i32 {\n  x := Small\n  0\n}\n", 11, 8, "Small", "a value is evaluated"},
	{"composition", "main: (): i32 {\n  PM\n  0\n}\n", 11, 3, "PM", "a value is evaluated"},
	{"interface", "main: (): i32 {\n  Sized\n  0\n}\n", 11, 3, "Sized", "a value is evaluated"},
	{"the alias byte", "main: (): i32 {\n  x := byte\n  0\n}\n", 11, 8, "byte", "a value is evaluated"},
	{"type parameter of a constrained function", "pick[K: P]: (k: K): u32 {\n  K\n  k.n\n}\nmain: (): i32 = 0\n", 11, 3, "K", "a value is evaluated"},
	{"primitive type as the value of a field", "main: (): i32 {\n  { q: u32 }\n  0\n}\n", 11, 8, "u32", "the value of a field is evaluated"},
	{"primitive type as the value of a typed field", "W: type = struct { f: u32 }\nmain: (): i32 {\n  w: W = W { f: u32 }\n  0\n}\n", 12, 17, "u32", "the value of a field is evaluated"},
}

// TestTypeNameAsValueIsRefusedForTheCompiledLanes holds each position to
// one diagnostic at the name, with the code of a name that has no binding,
// marked as a restriction of the compiled lanes.
func TestTypeNameAsValueIsRefusedForTheCompiledLanes(t *testing.T) {
	for _, tt := range typeNameCases {
		t.Run(tt.name, func(t *testing.T) {
			tc := checkInferredArgumentSource(t, typeNameDeclarations+tt.source, true)
			var found int
			for _, d := range diagnosticsWithCode(tc, CodeUndefinedName) {
				if !strings.HasPrefix(d.Title, tt.typeName+" is a type, and its name stands where "+tt.use+":") {
					continue
				}
				found++
				if !tc.CompiledLaneRefusal(d) {
					t.Errorf("%q is not marked as a restriction of the compiled lanes", d.Title)
				}
				if found == 1 {
					if line, column := int(d.Range.Start.Line)+1, int(d.Range.Start.Character)+1; line != tt.line || column != tt.column {
						t.Errorf("reported at %d:%d, want %d:%d", line, column, tt.line, tt.column)
					}
					if len(d.Advice) == 0 || !strings.Contains(d.Advice[0].Message, "is not settled") {
						t.Errorf("the diagnostic does not say that the point is not settled: %v", d.Advice)
					}
				}
			}
			if found == 0 {
				t.Fatalf("the name %s is accepted where %s: %v", tt.typeName, tt.use, tc.Errors())
			}
		})
	}
}

// TestTypeNameAsValueRunsWhereNoCodeIsGenerated holds the same positions
// to what a check that generates no code said before the restriction: a
// session and `oak prove` take the name, and no diagnostic names it.
func TestTypeNameAsValueRunsWhereNoCodeIsGenerated(t *testing.T) {
	for _, tt := range typeNameCases {
		t.Run(tt.name, func(t *testing.T) {
			tc := checkInferredArgumentSource(t, typeNameDeclarations+tt.source, false)
			for _, d := range tc.Diagnostics() {
				if strings.Contains(d.Title, "is a type, and its name stands") {
					t.Errorf("a check that generates no code reports %q", d.Title)
				}
			}
		})
	}
}

// TestNamesThatAreNoTypeKeepTheirMeaning holds the judgment to the names a
// declaration of a type bound: a name with no binding is the error it was
// for every command, and a binding that holds a value is a value.
func TestNamesThatAreNoTypeKeepTheirMeaning(t *testing.T) {
	undefined := []struct{ name, source, message string }{
		{"sum type", "main: (): i32 {\n  S\n  0\n}\n", "undefined variable: S"},
		{"generic record", "main: (): i32 {\n  Box\n  0\n}\n", "undefined variable: Box"},
		{"primitive type", "main: (): i32 {\n  u32\n  0\n}\n", "undefined variable: u32"},
	}
	for _, tt := range undefined {
		for _, held := range []bool{true, false} {
			tc := checkInferredArgumentSource(t, typeNameDeclarations+tt.source, held)
			found := diagnosticsWithCode(tc, CodeUndefinedName)
			if len(found) != 1 || !strings.Contains(found[0].Title, tt.message) || tc.CompiledLaneRefusal(found[0]) {
				t.Errorf("%s, held %v: want the one error %q of every command, got %v", tt.name, held, tt.message, tc.Errors())
			}
		}
	}
	values := []struct{ name, source string }{
		{"const parameter", "sized[N: u32]: (k: [N]u8): u32 {\n  N\n  u32(0)\n}\nmain: (): i32 {\n  a: [2]u8 = [1, 2]\n  i32_bits_u32(sized(a))\n}\n"},
		{"binding of a declared record", "main: (): i32 {\n  q: Q = Q { n: 1 }\n  r := q\n  i32_bits_u32(take(r))\n}\n"},
		{"construction of a refinement", "main: (): i32 {\n  s: Small = Small(7)\n  i32_bits_u32(s)\n}\n"},
		{"binding spelled like a primitive type as the value of a field", "W: type = struct { f: u32 }\nmain: (): i32 {\n  u32: u32 = 7\n  w: W = W { f: u32 }\n  i32_bits_u32(w.f)\n}\n"},
		{"variant named by its type", "main: (): i32 {\n  s: S = S.A\n  s ? | .A => 0 | .B(v) => 1\n}\n"},
	}
	for _, tt := range values {
		tc := checkInferredArgumentSource(t, typeNameDeclarations+tt.source, true)
		if errors := tc.Errors(); len(errors) != 0 {
			t.Errorf("%s: a value is refused: %v", tt.name, errors)
		}
	}
}

// valueNameDeclarations are the lines every case of the other way starts
// with. A case's own source starts on line 6.
const valueNameDeclarations = "Q: type = struct { n: u32 }\n" +
	"Box[X]: type = struct { v: X }\n" +
	"G: u32 = 1\n" +
	"H: Q = Q { n: 1 }\n" +
	"inc: (v: u32): u32 = v + u32(1)\n"

// valueNameCases are the positions a type is written in, each with the
// name of a value there. The checker read the type of the value, `oak vet`
// accepted every one, and a build spelled the annotation as it was
// written, a type the program's C does not declare.
var valueNameCases = []struct {
	name, source string
	line, column int // 1-based, of the name
	valueName    string
	valueType    string
}{
	{"annotation of a local", "main: (): i32 {\n  x: u32 = 1\n  y: x = 1\n  0\n}\n", 8, 6, "x", "u32"},
	{"annotation without a value", "main: (): i32 {\n  x: u32 = 1\n  y: x\n  0\n}\n", 8, 6, "x", "u32"},
	{"annotation by a binding of the package", "main: (): i32 {\n  y: G = 1\n  0\n}\n", 7, 6, "G", "u32"},
	{"annotation by a parameter", "f: (c: Bool): u32 {\n  y: c\n  u32(0)\n}\nmain: (): i32 = 0\n", 7, 6, "c", "Bool"},
	{"element of an array", "main: (): i32 {\n  x: u32 = 1\n  y: [2]x\n  0\n}\n", 8, 9, "x", "u32"},
	{"element of a view", "main: (): i32 {\n  x: u32 = 1\n  a: [2]u32 = [1, 2]\n  y: []x = view(&a)\n  0\n}\n", 9, 8, "x", "u32"},
	{"type argument", "main: (): i32 {\n  x: u32 = 1\n  y: Box[x]\n  0\n}\n", 8, 10, "x", "u32"},
	{"parameter of a function type", "main: (): i32 {\n  x: u32 = 1\n  y: (x) -> u32 = inc\n  0\n}\n", 8, 7, "x", "u32"},
	{"parameter of a literal", "main: (): i32 {\n  x: u32 = 1\n  y := fn(v: x): u32 = u32(1)\n  0\n}\n", 8, 14, "x", "u32"},
	{"parameter of a function of the package", "use: (v: G): u32 = u32(1)\nmain: (): i32 = 0\n", 6, 10, "G", "u32"},
	{"result of a function of the package", "use: (v: u32): G = v\nmain: (): i32 = 0\n", 6, 16, "G", "u32"},
	{"parameter by the name of a function", "use: (v: inc): u32 = u32(1)\nmain: (): i32 = 0\n", 6, 10, "inc", "fn(u32) -> u32"},
	{"payload of a variant", "Hold: type = | Full: G | Empty\nmain: (): i32 = 0\n", 6, 22, "G", "u32"},
	{"binding of the package", "K: G = 1\nmain: (): i32 = 0\n", 6, 4, "G", "u32"},
	{"literal named by a binding of a record", "main: (): i32 {\n  y := H { n: 1 }\n  0\n}\n", 7, 8, "H", "Q"},
}

// TestValueNameAsTypeIsRefusedForTheCompiledLanes holds each position to
// one diagnostic at the name, with the code of a type position that names
// no type, marked as a restriction of the compiled lanes, and to nothing
// on a check that generates no code.
func TestValueNameAsTypeIsRefusedForTheCompiledLanes(t *testing.T) {
	for _, tt := range valueNameCases {
		t.Run(tt.name, func(t *testing.T) {
			tc := checkInferredArgumentSource(t, valueNameDeclarations+tt.source, true)
			want := tt.valueName + " is no type: it names a value of type " + tt.valueType + ", and stands where a type is written"
			var found int
			for _, d := range diagnosticsWithCode(tc, CodeUnknownType) {
				if !strings.HasPrefix(d.Title, want) {
					continue
				}
				found++
				if !tc.CompiledLaneRefusal(d) {
					t.Errorf("%q is not marked as a restriction of the compiled lanes", d.Title)
				}
				if line, column := int(d.Range.Start.Line)+1, int(d.Range.Start.Character)+1; line != tt.line || column != tt.column {
					t.Errorf("reported at %d:%d, want %d:%d", line, column, tt.line, tt.column)
				}
			}
			if found != 1 {
				t.Fatalf("want one refusal that begins %q, got %d: %v", want, found, tc.Errors())
			}
			free := checkInferredArgumentSource(t, valueNameDeclarations+tt.source, false)
			for _, d := range free.Diagnostics() {
				if strings.Contains(d.Title, "is no type: it names a value") {
					t.Errorf("a check that generates no code reports %q", d.Title)
				}
			}
		})
	}
}

// TestTypePositionsKeepTheirTypes holds the judgment to the names of
// values: a type's own name, a type parameter and a layout query, which
// asks the checker and is answered alike on every lane, are not refused.
func TestTypePositionsKeepTheirTypes(t *testing.T) {
	cases := []struct{ name, source string }{
		{"declared record", "main: (): i32 {\n  y: Q = Q { n: 1 }\n  i32_bits_u32(y.n)\n}\n"},
		{"instance of a generic record", "main: (): i32 {\n  y: Box[u32] = Box { v: 1 }\n  i32_bits_u32(y.v)\n}\n"},
		{"the alias byte", "main: (): i32 {\n  y: byte = 1\n  i32(y)\n}\n"},
		{"type parameter of a constrained function", "Shape: type = { n: u32 }\nget[K: Shape]: (v: K): u32 {\n  w: K = v\n  w.n\n}\nmain: (): i32 = i32_bits_u32(get(Q { n: 1 }))\n"},
		{"type parameter of a function", "same[K]: (v: K): K {\n  w: K = v\n  w\n}\nmain: (): i32 = i32_bits_u32(same(u32(1)))\n"},
		{"layout query of a value", "main: (): i32 {\n  x: u32 = 1\n  i32_bits_u32(size_of[x]())\n}\n"},
		{"refinement", "Small: type = u32 where value < u32(100)\nmain: (): i32 {\n  s: Small = Small(7)\n  i32_bits_u32(s)\n}\n"},
	}
	for _, tt := range cases {
		tc := checkInferredArgumentSource(t, valueNameDeclarations+tt.source, true)
		if errors := tc.Errors(); len(errors) != 0 {
			t.Errorf("%s: a type is refused: %v", tt.name, errors)
		}
	}
}
