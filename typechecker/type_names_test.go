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
