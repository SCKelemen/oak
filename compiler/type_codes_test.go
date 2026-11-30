package compiler

import (
	"errors"
	"strings"
	"testing"
)

// TestCoreTypeCodes is the structural test (docs/spec/15-diagnostics.md
// section 12) of the core type codes (section 2): each program raises its
// condition's stable code at the expected position, whatever the wording.
// The diagnostics corpus (testdata/diagnostics) holds one public-pipeline
// case per code; this test adds the positions.
func TestCoreTypeCodes(t *testing.T) {
	cases := []struct {
		code, source string
		line, column int    // 1-based position of the primary range
		message      string // a fragment of the current wording
	}{
		{"OAK-T1001", "main: (): i32 = missing\n", 1, 17, "undefined variable: missing"},
		{"OAK-T1002", "main: (): i32 {\n  s: Nope = .A\n  0\n}\n", 2, 13, "ADT type Nope not found"},
		{"OAK-T1003", "main: (): i32 {\n  x: i32 = 1\n  x: i32 = 2\n  x\n}\n", 3, 3, "variable x already declared"},
		{"OAK-T1004", "Opt[T]: type = Some: T | None\nmain: (): i32 {\n  o: Opt[u32, u32]\n  0\n}\n", 3, 6, "Opt takes 1 type argument (Opt[T]), got 2"},
		{"OAK-T1004", "Opt[T]: type = Some: T | None\nf: (o: Opt): i32 = 0\nmain: (): i32 = 0\n", 2, 8, "Opt takes 1 type argument (Opt[T]), got none"},
		{"OAK-T1004", "f: (v: View[u8, u32]): i32 = 0\nmain: (): i32 = 0\n", 1, 8, "View[u8, u32]: u32 is a type; the second argument of View[T, R] is a region"},
		{"OAK-T1101", "main: (): i32 {\n  x: i32 = \"s\"\n  0\n}\n", 2, 3, "variable x: expected type i32, got string"},
		{"OAK-T1101", "f: (a: i32): i32 = a\nmain: (): i32 = f(true)\n", 2, 19, "argument 1: expected i32, got Bool"},
		{"OAK-T1102", "main: (): i32 {\n  n: i32 = 1\n  while n {\n  }\n  0\n}\n", 3, 9, "while condition must be bool"},
		{"OAK-T1103", "main: (): i32 {\n  b: Bool = true && 1\n  0\n}\n", 2, 18, "operator && requires Bool operands"},
		{"OAK-T1103", "main: (): i32 {\n  x: u32 = u32(1) & u8(1)\n  0\n}\n", 2, 19, "requires same-width operands"},
		{"OAK-T1201", "f: (a: i32): i32 = a\nmain: (): i32 = f(1, 2)\n", 2, 18, "expects 1 arguments, got 2"},
		{"OAK-T1202", "main: (): i32 {\n  x: i32 = 1\n  x(2)\n}\n", 3, 4, "call non-function type: i32"},
		{"OAK-T1301", "P: type = { x: i32 }\nmain: (): i32 {\n  p: P = P{ x: 1 }\n  p.y\n}\n", 4, 4, "field y not found"},
		{"OAK-T1302", "P: type = { x: i32, y: i32 }\nmain: (): i32 {\n  p: P = P{ x: 1 }\n  0\n}\n", 3, 11, "missing field y of P"},
		{"OAK-T1401", "Shape: type = | Circle | Square\nmain: (): i32 {\n  s: Shape = .Triangle\n  0\n}\n", 3, 14, "variant Triangle not found in ADT Shape"},
		{"OAK-T1402", "Shape: type = | Circle | Square\nmain: (): i32 {\n  s: Shape = .Circle(1)\n  0\n}\n", 3, 14, "does not accept a payload"},
		{"OAK-T1501", "main: (): i32 {\n  x: u8 = 300\n  0\n}\n", 2, 11, "literal 300 does not fit in type u8"},
		{"OAK-T1502", "main: (): i32 {\n  a: [2]i32 = [1, 2, 3]\n  0\n}\n", 2, 15, "array literal has 3 elements, expected 2"},
		{"OAK-T1503", "main: (): i32 {\n  x: u32 = u32(1) << 40\n  0\n}\n", 2, 19, "shift count 40 out of range for u32"},
	}
	for _, tc := range cases {
		t.Run(tc.code+"/"+tc.message, func(t *testing.T) {
			_, err := New().WithSource("codes.oak", tc.source).Check().Get()
			var rejected *DiagnosticError
			if !errors.As(err, &rejected) {
				t.Fatalf("want a diagnostic rejection, got %v", err)
			}
			for _, d := range rejected.Diagnostics {
				if string(d.Code) != tc.code {
					continue
				}
				if !strings.Contains(d.Message, tc.message) {
					t.Fatalf("%s carries %q, want a message containing %q", tc.code, d.Message, tc.message)
				}
				if d.Range.Start.Line+1 != tc.line || d.Range.Start.Character+1 != tc.column {
					t.Fatalf("%s at %d:%d, want %d:%d", tc.code, d.Range.Start.Line+1, d.Range.Start.Character+1, tc.line, tc.column)
				}
				return
			}
			t.Fatalf("no %s among:\n%v", tc.code, err)
		})
	}
}
