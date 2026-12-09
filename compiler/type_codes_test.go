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
		{"OAK-T0902", "Node: type = struct { value: i32, next: Node }\nmain: (): i32 = 0\n", 1, 1, "recursive value type Node has infinite size (Node -> Node)"},
		{"OAK-T1001", "main: (): i32 = missing\n", 1, 17, "undefined variable: missing"},
		{"OAK-T1002", "main: (): i32 {\n  s: Nope = .A\n  0\n}\n", 2, 13, "ADT type Nope not found"},
		{"OAK-T1003", "main: (): i32 {\n  x: i32 = 1\n  x: i32 = 2\n  x\n}\n", 3, 3, "variable x already declared"},
		{"OAK-T1004", "Opt[T]: type = Some: T | None\nmain: (): i32 {\n  o: Opt[u32, u32]\n  0\n}\n", 3, 6, "Opt takes 1 type argument (Opt[T]), got 2"},
		{"OAK-T1004", "Opt[T]: type = Some: T | None\nf: (o: Opt): i32 = 0\nmain: (): i32 = 0\n", 2, 8, "Opt takes 1 type argument (Opt[T]), got none"},
		{"OAK-T1004", "f: (v: View[u8, u32]): i32 = 0\nmain: (): i32 = 0\n", 1, 8, "View[u8, u32]: u32 is a type; the second argument of View[T, R] is a region"},
		{"OAK-T1008", "scale[T]: (gid: u32, out: [*]T): () (kernel) = {\n  gid < len(out) ? { out[gid] = out[gid] }\n}\nmain: (): i32 = 0\n", 1, 1, "kernel scale cannot declare type or const parameters"},
		{"OAK-T1008", "add[T]: (a: T, b: T): T laws { commutative } = a + b\nmain: (): i32 = add[i32](1, 2) - 3\n", 1, 1, "add: laws clauses are not supported on generic functions"},
		{"OAK-T1008", "fast: (x: u32): u32 = x\nwork[T]: (x: T): T dispatch { sve: fast } = x\nmain: (): i32 = i32_bits_u32(work[u32](u32(0)))\n", 2, 1, "dispatch: work cannot be generic"},
		{"OAK-T1008", "fast[T]: (x: T): T = x\nwork: (x: u32): u32 dispatch { sve: fast } = x\nmain: (): i32 = i32_bits_u32(work(u32(0)))\n", 2, 1, "dispatch: realization fast cannot be generic"},
		{"OAK-T1009", "plus: (a: u32, b: u32): u32 = a + b\nminus: (a: u32, b: u32): u32 = a - b\nmain: (): i32 {\n  plus = minus\n  0\n}\n", 4, 3, "function plus is not assignable"},
		{"OAK-T1101", "main: (): i32 {\n  x: i32 = \"s\"\n  0\n}\n", 2, 3, "variable x: expected type i32, got string"},
		{"OAK-T1101", "f: (a: i32): i32 = a\nmain: (): i32 = f(true)\n", 2, 19, "argument 1: expected i32, got Bool"},
		{"OAK-T1101", "main: (): i32 {\n  wide: u32 = 300\n  small: u8 = 0\n  small = wide\n  0\n}\n", 4, 3, "assignment: variable small has type u8, cannot assign u32"},
		{"OAK-T1101", "Shape: type = Circle: i32 | Empty\narea: (s: Shape): i32 = s ?\n  | .Circle(r) => true\n  | .Empty => 0\nmain: (): i32 = area(.Empty)\n", 3, 19, "match arm: expected type i32, got Bool"},
		{"OAK-T1101", "main: (): i32 {\n  n: i32 = 3\n  n ?\n    | true => 1\n    | _ => 0\n}\n", 4, 7, "pattern literal type Bool does not match expected type i32"},
		{"OAK-T1101", "main: (): i32 {\n  a: i32 = 3\n  b: u32 = 4\n  xs := [a, b]\n  0\n}\n", 4, 13, "cannot mix signed and unsigned types: i32 and u32"},
		{"OAK-T1102", "main: (): i32 {\n  n: i32 = 1\n  while n {\n  }\n  0\n}\n", 3, 9, "while condition must be bool"},
		{"OAK-T1102", "main: (): i32 {\n  n: i32 = 3\n  n ? 1 | 0\n}\n", 3, 5, "condition of `?` must be Bool, got i32"},
		{"OAK-T1103", "main: (): i32 {\n  b: Bool = true && 1\n  0\n}\n", 2, 18, "operator && requires Bool operands"},
		{"OAK-T1103", "main: (): i32 {\n  x: u32 = u32(1) & u8(1)\n  0\n}\n", 2, 19, "requires same-width operands"},
		{"OAK-T1103", "main: (): i32 {\n  a: i32 = 3\n  b: u32 = 4\n  c: i32 = a + b\n  c\n}\n", 4, 14, "cannot mix signed and unsigned types: i32 and u32"},
		{"OAK-T1103", "main: (): i32 {\n  n: i32 = 3\n  !n ? 0 | 1\n}\n", 3, 3, "operator ! requires bool, got i32"},
		{"OAK-T1104", "main: (): i32 {\n  n: i32 = 3\n  n.width\n}\n", 3, 4, "index expression not supported for type: i32"},
		{"OAK-T1104", "main: (): i32 {\n  n: i32 = 3\n  n[0]\n}\n", 3, 4, "index expression not supported for type: i32"},
		{"OAK-T1104", "main: (): i32 {\n  n: i32 = 3\n  n.width = 4\n  n\n}\n", 3, 3, "cannot assign a field of i32"},
		{"OAK-T1105", "main: (): i32 {\n  big: i64 = 70000\n  small: u32 = u32(big)\n  0\n}\n", 3, 20, "cannot widen i64 to u32"},
		{"OAK-T1105", "main: (): i32 {\n  small: u8 = u8_trunc_u8(u8(1))\n  0\n}\n", 2, 29, "invalid narrowing: cannot narrow u8 to u8"},
		{"OAK-T1106", "main: (): i32 {\n  flag: Bool = true\n  a: [2]u8 = [1, 2]\n  b: [2]u8 = [3, 4]\n  (flag ? a | b)[0] = u8(9)\n  i32(a[0])\n}\n", 5, 21, "this store reaches no binding"},
		{"OAK-T1107", "Overflow: type = | Overflow\nResult[T, E]: type = Bad: E | Good: T\nmain: (): i32 = u8_checked_u32(u32(5)) ? .Good(v) => i32(v) | .Bad(e) => 1\n", 3, 31, "has no variant Ok: it declares Bad and Good"},
		{"OAK-T1201", "f: (a: i32): i32 = a\nmain: (): i32 = f(1, 2)\n", 2, 18, "expects 1 arguments, got 2"},
		{"OAK-T1202", "main: (): i32 {\n  x: i32 = 1\n  x(2)\n}\n", 3, 4, "call non-function type: i32"},
		{"OAK-T1301", "P: type = { x: i32 }\nmain: (): i32 {\n  p: P = P{ x: 1 }\n  p.y\n}\n", 4, 4, "field y not found"},
		{"OAK-T1301", "P: type = struct { x: i32 }\nmain: (): i32 {\n  p: P = P { x: 1, y: 2 }\n  p.x\n}\n", 3, 12, "record literal: P has no field y"},
		{"OAK-T1302", "P: type = { x: i32, y: i32 }\nmain: (): i32 {\n  p: P = P{ x: 1 }\n  0\n}\n", 3, 11, "missing field y of P"},
		{"OAK-T1401", "Shape: type = | Circle | Square\nmain: (): i32 {\n  s: Shape = .Triangle\n  0\n}\n", 3, 14, "variant Triangle not found in ADT Shape"},
		{"OAK-T1402", "Shape: type = | Circle | Square\nmain: (): i32 {\n  s: Shape = .Circle(1)\n  0\n}\n", 3, 14, "does not accept a payload"},
		{"OAK-T1501", "main: (): i32 {\n  x: u8 = 300\n  0\n}\n", 2, 11, "literal 300 does not fit in type u8"},
		{"OAK-T1502", "main: (): i32 {\n  a: [2]i32 = [1, 2, 3]\n  0\n}\n", 2, 15, "array literal has 3 elements, expected 2"},
		{"OAK-T1503", "main: (): i32 {\n  x: u32 = u32(1) << 40\n  0\n}\n", 2, 19, "shift count 40 out of range for u32"},
		{"OAK-T1601", "main: (): i32 {\n  break\n  0\n}\n", 2, 3, "break outside a while loop"},
	}
	for _, tc := range cases {
		t.Run(tc.code+"/"+tc.message, func(t *testing.T) {
			comp := New().WithSource("codes.oak", tc.source)
			// A restriction of the compiled lanes (docs/spec/90-backend.md
			// section 5b) is raised by a check that is held to what the
			// code generator lowers, as `oak vet` holds it.
			if tc.code == "OAK-T1106" || tc.code == "OAK-T1009" {
				comp = comp.WithCodegenChecks()
			}
			_, err := comp.Check().Get()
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
