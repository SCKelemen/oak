package typechecker

import (
	"strings"
	"testing"
)

func checkUnknownTypeSource(t *testing.T, input string) []string {
	t.Helper()
	tc := setupTypeChecker(input)
	program := parseProgram(input)
	tc.CheckProgram(program)
	return tc.Errors()
}

// TestUnknownTypeNameIsReportedWhereWritten checks OAK-T1002 for a type
// position that names no type: a misspelling used to become a sum type of
// that name, and the program failed later, far from the typo, when a
// field access said the made-up type has no field.
func TestUnknownTypeNameIsReportedWhereWritten(t *testing.T) {
	input := "Point: type = struct { x: i32, y: i32 }\n" +
		"origin: (p: Pointt): i32 = 0\n" +
		"main: (): i32 = 0\n"
	tc := setupTypeChecker(input)
	tc.CheckProgram(parseProgram(input))
	found := false
	for _, d := range tc.Diagnostics() {
		if d.Code == CodeUnknownType && strings.Contains(d.Message, "unknown type Pointt") && d.Range.Start.Line == 1 {
			found = true // zero-based: source line 2, the parameter's annotation
		}
	}
	if !found {
		t.Fatalf("want %s unknown type Pointt on line 2, got %v", CodeUnknownType, tc.Errors())
	}
}

// TestDeclaredTypesAndParametersAreNotUnknown checks the names the report
// must leave alone: declared records and sum types, a generic's type
// parameters, and a type declared after its first use.
func TestDeclaredTypesAndParametersAreNotUnknown(t *testing.T) {
	input := "first[T]: (a: T, b: T): T = a\n" +
		"use_later: (c: Color): i32 = 0\n" +
		"Color: type = | Red | Green\n" +
		"Point: type = struct { x: i32 }\n" +
		"getx: (p: Point): i32 = p.x\n" +
		"main: (): i32 = first[i32](getx(Point { x: 1 }), 2)\n"
	for _, e := range checkUnknownTypeSource(t, input) {
		if strings.Contains(e, "unknown type") {
			t.Fatalf("a declared type or a type parameter was reported: %v", e)
		}
	}
}
