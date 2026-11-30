package typechecker

import (
	"strings"
	"testing"
)

// `==` and `!=` are defined on the types docs/spec/30-adts-patterns.md
// section 14.1 lists and refused (OAK-T0601) where the C compiler refused
// them or the specification does. The review found the refusal missing
// where the operands were not a declared sum type or record
// (adt-patterns-records F9): a generic sum instance, an owned array, a view
// and an anonymous record shape reached the C compiler, which refused them,
// and a storage float inside a record was compared by its bits. Function
// values and register handles built and ran before the operands were
// checked, and the specification has not decided them: they are admitted
// as they were.
func TestEqualityIsDefinedOnTheSpecifiedTypes(t *testing.T) {
	const prelude = `
Opt[T]: type =
  | Some: T
  | None
Box[A]: type = struct { a: A, n: u32 }
Point: type = struct { a: u8, b: u32 }
Buffer: type = struct { bytes: [4]u8, flags: [2]Bool, n: u32 }
Shape: type =
  | Circle: i32
  | Bytes: [3]u8
  | Empty
Slot: type = u16 where value < u16(8)
Half: type = struct { h: f16, n: u8 }
Halves: type = struct { hs: [2]f16, n: u8 }
Viewed: type = struct { v: []u8, n: u32 }
Spanned: type = | Window: [*]u8 | Closed
Floats: type = struct { fs: [2]f32, n: u32 }
Points: type = struct { ps: [2]Point, n: u32 }
Grid: type = struct { m: [2][2]u8, n: u32 }
Hook: type = struct { f: (i32) -> i32, n: u8 }
Maybe: type = | Held: Opt[i32] | Gone
Foreign: type = struct { code: c.Int, n: u8 }
inc: (n: i32): i32 = n + 1
nothing: (): () { }
halt: (): never {
  assert(false)
  halt()
}
`
	tests := []struct {
		name   string
		body   string
		reason string // "" when the comparison is admitted
	}{
		// What the specification gives an equality.
		{"declared record", "x: Point\n  y: Point\n  ok: Bool = x == y && !(x != y)", ""},
		{"record with owned array fields", "x: Buffer\n  y: Buffer\n  ok: Bool = x == y", ""},
		{"concrete sum type with an array payload", "x: Shape = .Empty\n  y: Shape = .Bytes([u8(1), u8(2), u8(3)])\n  ok: Bool = x != y", ""},
		{"owned array of integers", "x: [4]u8\n  y: [4]u8\n  ok: Bool = x == y", ""},
		{"owned array of Bool", "x: [3]Bool\n  y: [3]Bool\n  ok: Bool = x != y", ""},
		{"owned array of refined integers", "x: [2]Slot = [Slot(u16(1)), Slot(u16(2))]\n  y: [2]Slot = [Slot(u16(1)), Slot(u16(2))]\n  ok: Bool = x == y", ""},
		{"owned array field read out of its record", "x: Buffer\n  y: Buffer\n  ok: Bool = x.bytes == y.bytes", ""},
		{"refined integers", "x: Slot = Slot(u16(3))\n  y: u16 = 3\n  ok: Bool = x == y", ""},
		{"strings", "ok: Bool = \"a\" != \"b\"", ""},
		{"Bool", "ok: Bool = (1 < 2) == true", ""},
		{"foreign scalars", "x: c.Int = c.Int(i32(3))\n  ok: Bool = x == c.Int(i32(3))", ""},
		{"foreign pointers", "ok: Bool = c.null() == c.null()", ""},
		{"operands that never return", "ok: Bool = true || halt() == halt()", ""},

		// What is accepted without a rule behind it, as it was before the
		// operands were checked at all (section 14.1, "not settled").
		{"function values", "f: (i32) -> i32 = inc\n  g: (i32) -> i32 = inc\n  ok: Bool = f == g && !(f != g)", ""},
		{"register handles", "ok: Bool = false\n  unsafe { ok = arm64.mmio_unsafe_rw_u32(u64(4096)) == arm64.mmio_unsafe_rw_u32(u64(4096)) }", ""},

		// What it refuses, each with the reason the diagnostic gives.
		{"generic sum instance", "x: Opt[i32] = .Some(1)\n  y: Opt[i32] = .Some(1)\n  ok: Bool = x == y", "Opt[i32] is a generic instantiation"},
		{"generic sum instance, !=", "x: Opt[i32] = .Some(1)\n  y: Opt[i32] = .None\n  ok: Bool = x != y", "Opt[i32] is a generic instantiation"},
		{"generic sum instance inside a sum type", "x: Maybe = .Gone\n  ok: Bool = x == x", "variant Held: Opt[i32] is a generic instantiation"},
		{"generic record instance", "x: Box[u8]\n  y: Box[u8]\n  ok: Bool = x == y", "Box[u8] is a generic instantiation"},
		// An instance is spelled as the source applies its template, at any
		// nesting and under an array (docs/spec/15-diagnostics.md §4): the
		// type itself prints the symbol of its specialization, and the
		// refusal read "[2]Box_u8" and "Opt[Box_u8]".
		{"generic record instance of a generic sum instance", "x: Box[Opt[u8]]\n  y: Box[Opt[u8]]\n  ok: Bool = x == y", "operator == is not defined on Box[Opt[u8]]: Box[Opt[u8]] is a generic instantiation"},
		{"generic sum instance of a generic record instance", "x: Opt[Box[u8]] = .None\n  ok: Bool = x == x", "operator == is not defined on Opt[Box[u8]]: Opt[Box[u8]] is a generic instantiation"},
		{"owned array of generic record instances", "x: [2]Box[u8]\n  y: [2]Box[u8]\n  ok: Bool = x == y", "operator == is not defined on [2]Box[u8]: arrays compare element by element only over integers and Bool"},
		{"owned array of nested instances", "x: [2]Opt[Box[u8]]\n  y: [2]Opt[Box[u8]]\n  ok: Bool = x != y", "operator != is not defined on [2]Opt[Box[u8]]: arrays compare element by element only over integers and Bool"},
		{"view", "a: [4]u8\n  v: []u8 = view(&a)\n  ok: Bool = v == v", "a view or span is a borrow"},
		{"span", "a: [4]u8\n  s: [*]u8 = span(&a)\n  ok: Bool = s != s", "a view or span is a borrow"},
		{"view field", "a: [4]u8\n  x: Viewed = Viewed { v: view(&a), n: 4 }\n  ok: Bool = x == x", "field v: a view or span is a borrow"},
		{"span payload", "x: Spanned = .Closed\n  ok: Bool = x == x", "variant Window: a view or span is a borrow"},
		{"owned array of floats", "x: [2]f64\n  y: [2]f64\n  ok: Bool = x == y", "arrays of floats have no equality"},
		{"owned array of floats in a record", "x: Floats\n  ok: Bool = x == x", "field fs: arrays of floats have no equality"},
		{"owned array of records", "x: [2]Point\n  y: [2]Point\n  ok: Bool = x == y", "arrays compare element by element only over integers and Bool"},
		{"owned array of records in a record", "x: Points\n  ok: Bool = x == x", "field ps: arrays compare element by element only over integers and Bool"},
		{"owned array of arrays", "x: [2][2]u8\n  y: [2][2]u8\n  ok: Bool = x == y", "arrays compare element by element only over integers and Bool"},
		{"owned array of arrays in a record", "x: Grid\n  ok: Bool = x == x", "field m: arrays compare element by element only over integers and Bool"},
		{"storage float in a record", "x: Half\n  ok: Bool = x == x", "field h: f16 is a storage format"},
		{"owned array of storage floats in a record", "x: Halves\n  ok: Bool = x == x", "field hs: f16 is a storage format"},
		{"owned array of storage floats", "x: [2]f16\n  y: [2]f16\n  ok: Bool = x == y", "f16 is a storage format"},
		{"anonymous record shape", "x: { a: u8, b: u32 } = { a: 1, b: 2 }\n  y: { a: u8, b: u32 } = { a: 1, b: 2 }\n  ok: Bool = x == y", "an anonymous record shape has no equality"},
		{"unit", "ok: Bool = nothing() == nothing()", "() has one value"},
		{"function value in a record", "x: Hook = Hook { f: inc, n: 1 }\n  ok: Bool = x == x", "field f: a function value has no equality as a field or a payload"},
		{"field accessors", "ok: Bool = .a == .a", "a field accessor is a value only where a function type selects its record"},
		{"foreign scalar in a record", "x: Foreign = Foreign { code: c.Int(i32(1)), n: 1 }\n  ok: Bool = x == x", "field code: c.Int has no equality"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			source := prelude + "main: (): i32 {\n  " + tt.body + "\n  ok ? 0 | 1\n}\n"
			tc := setupTypeChecker(source)
			tc.CheckProgram(parseProgram(source))
			refusal := findDiagnosticByCode(tc, CodeEqualityUndefined)
			if tt.reason == "" {
				if len(tc.Errors()) != 0 {
					t.Fatalf("the comparison is specified and was refused: %v", tc.Errors())
				}
				return
			}
			if refusal == nil {
				t.Fatalf("expected %s (%s), got %v", CodeEqualityUndefined, tt.reason, tc.Errors())
			}
			if !strings.Contains(refusal.Message, "is not defined on") || !strings.Contains(refusal.Message, tt.reason) {
				t.Fatalf("the refusal does not give the reason %q: %s", tt.reason, refusal.Message)
			}
		})
	}
}

// The checker tells the backend which equality function an operator calls:
// the named aggregate's, or the owned array's, and the array types the
// program compares directly, once each.
func TestEqualityRecordsWhatTheBackendCalls(t *testing.T) {
	source := `
Point: type = struct { a: u8, b: u32 }
Buffer: type = struct { bytes: [4]u8, n: u32 }
main: (): i32 {
  p: Point
  q: Point
  x: [4]u8
  y: [4]u8
  s: [2]u64
  u: [2]u64
  b: Buffer
  d: Buffer
  records: Bool = p == q
  arrays: Bool = x == y
  again: Bool = x != y
  wide: Bool = s == u
  held: Bool = b == d
  (records && arrays && !again && wide && held) ? 0 | 1
}
`
	tc := setupTypeChecker(source)
	tc.CheckProgram(parseProgram(source))
	if len(tc.Errors()) != 0 {
		t.Fatalf("check: %v", tc.Errors())
	}
	var spellings []string
	for _, array := range tc.EqualityArrays() {
		spellings = append(spellings, array.String())
	}
	if got := strings.Join(spellings, " "); got != "[2]u64 [4]u8" {
		t.Fatalf("directly compared array types = %q, want each once, ordered by spelling: [2]u64 [4]u8", got)
	}
	needed := tc.EqualityTypes()
	if !needed["Point"] || !needed["Buffer"] || len(needed) != 2 {
		t.Fatalf("aggregates with an equality function = %v, want Point and Buffer", needed)
	}
}
