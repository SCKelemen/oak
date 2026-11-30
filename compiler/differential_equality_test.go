package compiler

// Differential test for built-in equality (docs/spec/30-adts-patterns.md
// section 14, docs/spec/40-records.md section 16). `==` and `!=` are
// defined on machine integers, Bool, f32 and f64, strings, concrete sum
// types, declared records and owned arrays of integers or Bool, and on
// nothing else but the C scalars of the `c` library, which the interpreter
// cannot build and this test leaves out. Function values and register
// handles are accepted without a rule (section 14.1); they are not here
// either, because the lanes do not agree on every function value.
//
// Every case is one Bool expression that must hold: a comparison of two
// values, or its negation, whichever a reference written in Go says, with
// IEEE comparison at a float and structural comparison everywhere else.
// The cases are packed into programs whose main returns zero, or the number
// of the first case that does not hold, and each program runs through the
// interpreter, the C backend and the native backend. A lane that disagrees
// with the reference, or with another lane, names the comparison. The
// native backend lowers the scalar bodies itself and leaves a body that
// compares an aggregate, a string or an array to the C backend; the native
// lane logs which.
//
// The review found two shapes the checker accepted and the C compiler
// refused (adt-patterns-records F9): a record with an owned array field,
// whose array equality function was emitted inside the record's, and a
// generic sum instance, which was compared with the C operator. The first
// is here; the second is refused by the checker and is in
// TestEqualityRefusals.

import (
	"fmt"
	"math"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// equalityValue is one value of a unit's type: the Oak expression that
// builds it and the reference it stands for, a tree of []any over int,
// bool, string and float64 leaves.
type equalityValue struct {
	oak string
	ref any
}

// equalityUnit is one type under test. Every ordered pair of values is
// compared with == and with !=; checks are further Bool expressions that
// must hold, over the unit's declarations, setup and values (v0, v1, ...).
type equalityUnit struct {
	name   string
	decls  string
	typ    string
	setup  string
	values []equalityValue
	checks []string
}

// referenceEqual is the specified equality over reference values: element
// by element through a tree, IEEE at a float (a NaN differs from itself and
// the two zeros are equal), identity at every other leaf. An integer leaf
// is an int or an int64, whichever its literal needs.
func referenceEqual(a, b any) bool {
	if n, isInt := a.(int); isInt {
		a = int64(n)
	}
	if n, isInt := b.(int); isInt {
		b = int64(n)
	}
	switch left := a.(type) {
	case []any:
		right, isTree := b.([]any)
		if !isTree || len(left) != len(right) {
			return false
		}
		for i := range left {
			if !referenceEqual(left[i], right[i]) {
				return false
			}
		}
		return true
	case float64:
		right, isFloat := b.(float64)
		return isFloat && left == right
	}
	return a == b
}

var (
	equalityNaN      = math.NaN()
	equalityNegative = math.Copysign(0, -1)
	equalityInfinity = math.Inf(1)
)

// equalityUnits are the types the specification gives an equality, with
// values chosen so that every part of each takes its turn as the only
// difference.
var equalityUnits = []equalityUnit{
	{
		name:  "record of scalars",
		decls: `EqScalars: type = struct { a: u8, b: i8, c: u16, d: i16, e: u32, f: i32, g: u64, h: i64, k: Bool }`,
		typ:   "EqScalars",
		values: []equalityValue{
			{`EqScalars { a: 1, b: -1, c: 3, d: -4, e: 5, f: -6, g: 7, h: -8, k: true }`, []any{1, -1, 3, -4, 5, -6, 7, -8, true}},
			{`EqScalars { a: 1, b: -1, c: 3, d: -4, e: 5, f: -6, g: 7, h: -8, k: true }`, []any{1, -1, 3, -4, 5, -6, 7, -8, true}},
			{`EqScalars { a: 2, b: -1, c: 3, d: -4, e: 5, f: -6, g: 7, h: -8, k: true }`, []any{2, -1, 3, -4, 5, -6, 7, -8, true}},
			{`EqScalars { a: 1, b: -1, c: 3, d: -4, e: 5, f: 6, g: 7, h: -8, k: true }`, []any{1, -1, 3, -4, 5, 6, 7, -8, true}},
			// The high half of a 64-bit field is the only difference.
			{`EqScalars { a: 1, b: -1, c: 3, d: -4, e: 5, f: -6, g: 4294967303, h: -8, k: true }`, []any{1, -1, 3, -4, 5, -6, int64(4294967303), -8, true}},
			{`EqScalars { a: 1, b: -1, c: 3, d: -4, e: 5, f: -6, g: 7, h: -4294967304, k: true }`, []any{1, -1, 3, -4, 5, -6, 7, int64(-4294967304), true}},
			{`EqScalars { a: 1, b: -1, c: 3, d: -4, e: 5, f: -6, g: 7, h: -8, k: false }`, []any{1, -1, 3, -4, 5, -6, 7, -8, false}},
		},
	},
	{
		// Bytes between the fields are not part of the value. One value is
		// built in place, one copied out of storage that held another value
		// and was then written field by field.
		name:  "record with padding",
		decls: `EqPadded: type = struct { a: u8, b: u32, c: u8 }`,
		typ:   "EqPadded",
		setup: `  storage: [2]EqPadded
  storage[1] = EqPadded { a: 9, b: 9, c: 9 }
  storage[1].a = u8(1)
  storage[1].b = u32(2)
  storage[1].c = u8(3)
`,
		values: []equalityValue{
			{`EqPadded { a: 1, b: 2, c: 3 }`, []any{1, 2, 3}},
			{`storage[1]`, []any{1, 2, 3}},
			{`storage[0]`, []any{0, 0, 0}},
			{`EqPadded { a: 1, b: 2, c: 4 }`, []any{1, 2, 4}},
			{`EqPadded { a: 0, b: 0, c: 0 }`, []any{0, 0, 0}},
		},
	},
	{
		// The review's shape: an owned array in a record.
		name:  "record with array fields",
		decls: `EqBuffer: type = struct { buf: [4]u8, flags: [3]Bool, wide: [2]u64, n: u32 }`,
		typ:   "EqBuffer",
		values: []equalityValue{
			{`EqBuffer { buf: [u8(1), u8(2), u8(3), u8(4)], flags: [true, false, true], wide: [u64(1), u64(2)], n: 7 }`, []any{[]any{1, 2, 3, 4}, []any{true, false, true}, []any{1, 2}, 7}},
			{`EqBuffer { buf: [u8(1), u8(2), u8(3), u8(4)], flags: [true, false, true], wide: [u64(1), u64(2)], n: 7 }`, []any{[]any{1, 2, 3, 4}, []any{true, false, true}, []any{1, 2}, 7}},
			{`EqBuffer { buf: [u8(1), u8(2), u8(3), u8(5)], flags: [true, false, true], wide: [u64(1), u64(2)], n: 7 }`, []any{[]any{1, 2, 3, 5}, []any{true, false, true}, []any{1, 2}, 7}},
			{`EqBuffer { buf: [u8(1), u8(2), u8(3), u8(4)], flags: [true, true, true], wide: [u64(1), u64(2)], n: 7 }`, []any{[]any{1, 2, 3, 4}, []any{true, true, true}, []any{1, 2}, 7}},
			{`EqBuffer { buf: [u8(1), u8(2), u8(3), u8(4)], flags: [true, false, true], wide: [u64(4294967297), u64(2)], n: 7 }`, []any{[]any{1, 2, 3, 4}, []any{true, false, true}, []any{int64(4294967297), 2}, 7}},
			{`EqBuffer { buf: [u8(1), u8(2), u8(3), u8(4)], flags: [true, false, true], wide: [u64(1), u64(2)], n: 8 }`, []any{[]any{1, 2, 3, 4}, []any{true, false, true}, []any{1, 2}, 8}},
		},
	},
	{
		name: "nested records",
		decls: `EqInner: type = struct { p: u8, q: u64 }
EqOuter: type = struct { a: EqInner, mid: [2]i16, b: EqInner, n: u16 }`,
		typ: "EqOuter",
		values: []equalityValue{
			{`EqOuter { a: EqInner { p: 1, q: 2 }, mid: [i16(-1), i16(2)], b: EqInner { p: 3, q: 4 }, n: 5 }`, []any{[]any{1, 2}, []any{-1, 2}, []any{3, 4}, 5}},
			{`EqOuter { a: EqInner { p: 1, q: 2 }, mid: [i16(-1), i16(2)], b: EqInner { p: 3, q: 4 }, n: 5 }`, []any{[]any{1, 2}, []any{-1, 2}, []any{3, 4}, 5}},
			{`EqOuter { a: EqInner { p: 1, q: 9 }, mid: [i16(-1), i16(2)], b: EqInner { p: 3, q: 4 }, n: 5 }`, []any{[]any{1, 9}, []any{-1, 2}, []any{3, 4}, 5}},
			{`EqOuter { a: EqInner { p: 1, q: 2 }, mid: [i16(1), i16(2)], b: EqInner { p: 3, q: 4 }, n: 5 }`, []any{[]any{1, 2}, []any{1, 2}, []any{3, 4}, 5}},
			{`EqOuter { a: EqInner { p: 1, q: 2 }, mid: [i16(-1), i16(2)], b: EqInner { p: 4, q: 4 }, n: 5 }`, []any{[]any{1, 2}, []any{-1, 2}, []any{4, 4}, 5}},
		},
		checks: []string{
			`v0.a == v1.a`,
			`v0.a != v2.a`,
			`v0.b == v2.b`,
			`!(v0.b == v4.b)`,
		},
	},
	{
		// A refined field or element compares at its base
		// (docs/spec/20-types.md section 12).
		name: "record with refined fields",
		decls: `EqSlot: type = u16 where value < u16(8)
EqRefined: type = struct { s: EqSlot, row: [2]EqSlot, n: u8 }`,
		typ: "EqRefined",
		values: []equalityValue{
			{`EqRefined { s: EqSlot(u16(3)), row: [EqSlot(u16(1)), EqSlot(u16(2))], n: 1 }`, []any{3, []any{1, 2}, 1}},
			{`EqRefined { s: EqSlot(u16(3)), row: [EqSlot(u16(1)), EqSlot(u16(2))], n: 1 }`, []any{3, []any{1, 2}, 1}},
			{`EqRefined { s: EqSlot(u16(4)), row: [EqSlot(u16(1)), EqSlot(u16(2))], n: 1 }`, []any{4, []any{1, 2}, 1}},
			{`EqRefined { s: EqSlot(u16(3)), row: [EqSlot(u16(1)), EqSlot(u16(7))], n: 1 }`, []any{3, []any{1, 7}, 1}},
		},
		checks: []string{
			`v0.s == v1.s`,
			`v0.s != v2.s`,
			`v0.s == u16(3)`,
			`v0.row == v1.row`,
			`v0.row != v3.row`,
		},
	},
	{
		// A float inside an aggregate compares as a float does alone: a
		// NaN differs from every value, itself included, so a record that
		// holds one differs from its own copy; the two zeros are equal.
		name:  "record with floats",
		decls: `EqFloats: type = struct { x: f64, y: f32, n: i32 }`,
		typ:   "EqFloats",
		setup: `  zero: f64 = 0.0
  quiet: f64 = zero / zero
  huge: f64 = 1.0 / zero
  zero32: f32 = 0.0
  quiet32: f32 = zero32 / zero32
`,
		values: []equalityValue{
			{`EqFloats { x: 1.5, y: 2.5, n: 1 }`, []any{1.5, 2.5, 1}},
			{`EqFloats { x: 1.5, y: 2.5, n: 1 }`, []any{1.5, 2.5, 1}},
			{`EqFloats { x: quiet, y: 2.5, n: 1 }`, []any{equalityNaN, 2.5, 1}},
			{`EqFloats { x: 1.5, y: quiet32, n: 1 }`, []any{1.5, equalityNaN, 1}},
			{`EqFloats { x: 0.0, y: 0.0, n: 1 }`, []any{0.0, 0.0, 1}},
			{`EqFloats { x: -0.0, y: -0.0, n: 1 }`, []any{equalityNegative, equalityNegative, 1}},
			{`EqFloats { x: huge, y: 2.5, n: 1 }`, []any{equalityInfinity, 2.5, 1}},
			{`EqFloats { x: -huge, y: 2.5, n: 1 }`, []any{-equalityInfinity, 2.5, 1}},
		},
		checks: []string{
			`quiet != quiet`,
			`!(quiet == quiet)`,
			`quiet32 != quiet32`,
			`zero == -zero`,
			`huge == huge`,
			`huge != -huge`,
		},
	},
	{
		name: "records with declared layouts",
		decls: `EqPacked: type = struct(packed) { a: u8, b: u32, c: u16 }
EqAligned: type = struct(align: 16) { a: u8, b: u64 }`,
		typ: "EqPacked",
		setup: `  wide0: EqAligned = EqAligned { a: 1, b: 2 }
  wide1: EqAligned = EqAligned { a: 1, b: 2 }
  wide2: EqAligned = EqAligned { a: 1, b: 3 }
`,
		values: []equalityValue{
			{`EqPacked { a: 1, b: 2, c: 3 }`, []any{1, 2, 3}},
			{`EqPacked { a: 1, b: 2, c: 3 }`, []any{1, 2, 3}},
			{`EqPacked { a: 1, b: 16777218, c: 3 }`, []any{1, 16777218, 3}},
			{`EqPacked { a: 1, b: 2, c: 259 }`, []any{1, 2, 259}},
		},
		checks: []string{
			`wide0 == wide1`,
			`wide0 != wide2`,
			`!(wide0 != wide1)`,
		},
	},
	{
		name:  "sum type without payloads",
		decls: `EqColor: type = Red | Green | Blue`,
		typ:   "EqColor",
		values: []equalityValue{
			{`.Red`, []any{"Red"}},
			{`.Green`, []any{"Green"}},
			{`.Blue`, []any{"Blue"}},
			{`EqColor.Red`, []any{"Red"}},
		},
		checks: []string{
			`v0 == .Red`,
			`v1 != .Red`,
			`EqColor.Blue == v2`,
		},
	},
	{
		// The tags decide before any payload is read: a payload of one
		// variant never compares with a payload of another.
		name: "sum type with payloads",
		decls: `EqPoint: type = struct { a: u8, b: u32 }
EqMessage: type =
  | Count: i32
  | Other: i32
  | Place: EqPoint
  | Bytes: [3]u8
  | Idle`,
		typ: "EqMessage",
		setup: `  reused: EqMessage = .Place(EqPoint { a: 9, b: 99 })
  reused = .Count(1)
`,
		values: []equalityValue{
			{`.Count(1)`, []any{"Count", 1}},
			{`reused`, []any{"Count", 1}},
			{`.Count(2)`, []any{"Count", 2}},
			{`.Other(1)`, []any{"Other", 1}},
			{`.Place(EqPoint { a: 1, b: 2 })`, []any{"Place", []any{1, 2}}},
			{`.Place(EqPoint { a: 1, b: 3 })`, []any{"Place", []any{1, 3}}},
			{`.Bytes([u8(1), u8(2), u8(3)])`, []any{"Bytes", []any{1, 2, 3}}},
			{`.Bytes([u8(1), u8(2), u8(4)])`, []any{"Bytes", []any{1, 2, 4}}},
			{`.Idle`, []any{"Idle"}},
		},
	},
	{
		name: "sum type with float, Bool and unit payloads",
		decls: `eq_nothing: (): () { }
EqReading: type =
  | Level: f64
  | Ratio: f32
  | Flag: Bool
  | Marker: ()
  | Absent`,
		typ: "EqReading",
		setup: `  zero: f64 = 0.0
  quiet: f64 = zero / zero
`,
		values: []equalityValue{
			{`.Level(1.5)`, []any{"Level", 1.5}},
			{`.Level(quiet)`, []any{"Level", equalityNaN}},
			{`.Level(0.0)`, []any{"Level", 0.0}},
			{`.Level(-0.0)`, []any{"Level", equalityNegative}},
			{`.Ratio(1.5)`, []any{"Ratio", 1.5}},
			{`.Flag(true)`, []any{"Flag", true}},
			{`.Flag(false)`, []any{"Flag", false}},
			{`EqReading.Marker(eq_nothing())`, []any{"Marker"}},
			{`EqReading.Marker(eq_nothing())`, []any{"Marker"}},
			{`.Absent`, []any{"Absent"}},
		},
	},
	{
		name: "sum types inside sum types and records",
		decls: `EqShape: type =
  | Circle: i32
  | Square: i32
  | Empty
EqHit: type =
  | At: EqShape
  | Miss
EqHolder: type = struct { shape: EqShape, hit: EqHit, n: u8 }`,
		typ: "EqHolder",
		setup: `  at0: EqHit = .At(.Circle(1))
  at1: EqHit = .At(.Circle(1))
  at2: EqHit = .At(.Square(1))
  miss: EqHit = .Miss
`,
		values: []equalityValue{
			{`EqHolder { shape: .Circle(1), hit: .At(.Circle(1)), n: 1 }`, []any{[]any{"Circle", 1}, []any{"At", []any{"Circle", 1}}, 1}},
			{`EqHolder { shape: .Circle(1), hit: at1, n: 1 }`, []any{[]any{"Circle", 1}, []any{"At", []any{"Circle", 1}}, 1}},
			{`EqHolder { shape: .Square(1), hit: .At(.Circle(1)), n: 1 }`, []any{[]any{"Square", 1}, []any{"At", []any{"Circle", 1}}, 1}},
			{`EqHolder { shape: .Circle(1), hit: .At(.Square(1)), n: 1 }`, []any{[]any{"Circle", 1}, []any{"At", []any{"Square", 1}}, 1}},
			{`EqHolder { shape: .Circle(1), hit: .At(.Empty), n: 1 }`, []any{[]any{"Circle", 1}, []any{"At", []any{"Empty"}}, 1}},
			{`EqHolder { shape: .Empty, hit: .Miss, n: 1 }`, []any{[]any{"Empty"}, []any{"Miss"}, 1}},
		},
		checks: []string{
			`at0 == at1`,
			`at0 != at2`,
			`at0 != miss`,
			`miss == EqHit.Miss`,
			`v0.shape == v1.shape`,
			`v0.hit != v3.hit`,
		},
	},
	{
		name: "owned arrays of bytes",
		decls: `EqBytesHolder: type = struct { bytes: [4]u8, n: u8 }
eq_bytes: (last: u8): [4]u8 = [u8(1), u8(2), u8(3), last]`,
		typ: "[4]u8",
		setup: `  holder: EqBytesHolder = EqBytesHolder { bytes: [u8(1), u8(2), u8(3), u8(4)], n: 1 }
`,
		values: []equalityValue{
			{`[u8(1), u8(2), u8(3), u8(4)]`, []any{1, 2, 3, 4}},
			{`holder.bytes`, []any{1, 2, 3, 4}},
			{`eq_bytes(u8(4))`, []any{1, 2, 3, 4}},
			{`[u8(9), u8(2), u8(3), u8(4)]`, []any{9, 2, 3, 4}},
			{`eq_bytes(u8(5))`, []any{1, 2, 3, 5}},
			{`[u8(0), u8(0), u8(0), u8(0)]`, []any{0, 0, 0, 0}},
		},
		checks: []string{
			`eq_bytes(u8(4)) == eq_bytes(u8(4))`,
			`eq_bytes(u8(4)) != eq_bytes(u8(5))`,
			`holder.bytes == eq_bytes(u8(4))`,
		},
	},
	{
		name: "owned arrays of Bool",
		typ:  "[3]Bool",
		values: []equalityValue{
			{`[true, false, true]`, []any{true, false, true}},
			{`[true, false, true]`, []any{true, false, true}},
			{`[false, false, true]`, []any{false, false, true}},
			{`[true, false, false]`, []any{true, false, false}},
		},
	},
	{
		name: "owned arrays of wide and signed integers",
		typ:  "[2]u64",
		setup: `  low0: [3]i8 = [i8(-1), i8(0), i8(1)]
  low1: [3]i8 = [i8(-1), i8(0), i8(1)]
  low2: [3]i8 = [i8(-1), i8(0), i8(-1)]
`,
		values: []equalityValue{
			{`[u64(1), u64(2)]`, []any{1, 2}},
			{`[u64(1), u64(2)]`, []any{1, 2}},
			{`[u64(4294967297), u64(2)]`, []any{int64(4294967297), 2}},
			{`[u64(1), u64(8589934594)]`, []any{1, int64(8589934594)}},
		},
		checks: []string{
			`low0 == low1`,
			`low0 != low2`,
			`!(low0 == low2)`,
		},
	},
	{
		// Strings compare by their bytes, wherever the bytes are.
		name: "strings",
		typ:  "string",
		setup: `  raw: [2]u8 = [u8(97), u8(98)]
  bytes: []u8 = view(&raw)
  built: string = str_from_utf8(bytes)
`,
		values: []equalityValue{
			{`"ab"`, "ab"},
			{`built`, "ab"},
			{`""`, ""},
			{`"a"`, "a"},
			{`"abc"`, "abc"},
			{`"ba"`, "ba"},
		},
	},
	{
		name: "scalars",
		typ:  "Bool",
		setup: `  small: i8 = -128
  large: u64 = 4294967296
  wide: u128 = u128(1) << u128(100)
`,
		values: []equalityValue{
			{`true`, true},
			{`false`, false},
			{`1 < 2`, true},
		},
		checks: []string{
			`small == i8(-128)`,
			`small != i8(127)`,
			`large != u64(0)`,
			`large == u64(4294967296)`,
			`wide == u128(1) << u128(100)`,
			`wide != u128(1) << u128(36)`,
			`wide + u128(1) != wide`,
		},
	},
	{
		// One generic function instantiates per type, and a function over an
		// extensible record per struct: each instance compares at its own
		// type.
		name: "instances of generic functions",
		decls: `EqLeft: type = struct { x: u8, y: u32 }
EqRight: type = struct { y: u32, x: u8, z: u64 }
EqSide: type = Port | Starboard: u8
eq_same[T]: (a: T, b: T): Bool = a == b
eq_differ[T]: (a: T, b: T): Bool = a != b
eq_row: (a: { r | x: u8 }, b: { r | x: u8 }): Bool = a == b`,
		typ: "EqLeft",
		setup: `  right0: EqRight = EqRight { y: 2, x: 1, z: 9 }
  right1: EqRight = EqRight { y: 2, x: 1, z: 9 }
  right2: EqRight = EqRight { y: 2, x: 1, z: 8 }
  port: EqSide = .Port
  near: EqSide = .Starboard(1)
  far: EqSide = .Starboard(2)
`,
		values: []equalityValue{
			{`EqLeft { x: 1, y: 2 }`, []any{1, 2}},
			{`EqLeft { x: 1, y: 2 }`, []any{1, 2}},
			{`EqLeft { x: 1, y: 3 }`, []any{1, 3}},
		},
		checks: []string{
			`eq_same(v0, v1)`,
			`!eq_same(v0, v2)`,
			`eq_differ(v0, v2)`,
			`!eq_differ(v0, v1)`,
			`eq_same(right0, right1)`,
			`eq_differ(right0, right2)`,
			`eq_same(port, port)`,
			`eq_differ(port, near)`,
			`eq_differ(near, far)`,
			`eq_same(near, near)`,
			`eq_same(u8(3), u8(3))`,
			`eq_differ(u8(3), u8(4))`,
			`eq_same("a", "a")`,
			`eq_differ("a", "b")`,
			`eq_same(f64(1.5), f64(1.5))`,
			`eq_differ(f64(1.5), f64(2.5))`,
			`eq_row(v0, v1)`,
			`!eq_row(v0, v2)`,
			`eq_row(right0, right1)`,
			`!eq_row(right0, right2)`,
		},
	},
	{
		// The operands evaluate left to right, once each, and the left
		// operand is the value it had before the right operand ran.
		name: "operand evaluation",
		decls: `EqCell: type = struct { a: u8, b: u32 }
eq_cell: EqCell = EqCell { a: 1, b: 1 }
eq_calls: u32 = 0
eq_make: (n: u8): EqCell {
  eq_calls = eq_calls + u32(1)
  EqCell { a: n, b: eq_calls }
}
eq_bump: (): EqCell {
  eq_cell = EqCell { a: 2, b: 2 }
  eq_cell
}
eq_restore: (): Bool {
  eq_cell = EqCell { a: 1, b: 1 }
  true
}`,
		typ: "EqCell",
		setup: `  made: Bool = eq_make(u8(1)) == eq_make(u8(1))
  calls: u32 = eq_calls
  before: Bool = eq_cell == eq_bump()
  restored: Bool = eq_restore()
  after: Bool = eq_bump() == eq_cell
`,
		values: []equalityValue{
			{`EqCell { a: 2, b: 2 }`, []any{2, 2}},
			{`eq_cell`, []any{2, 2}},
			{`EqCell { a: 1, b: 1 }`, []any{1, 1}},
		},
		checks: []string{
			`!made`,
			`calls == u32(2)`,
			`!before`,
			`restored`,
			`after`,
		},
	},
	{
		// The places a comparison is written: a condition, a loop test, a
		// function's result, an operand of a connective or of another
		// comparison, a value narrowed by a match arm, a global.
		name: "positions",
		decls: `EqPair: type = struct { a: u8, b: u32 }
EqState: type =
  | Running: i32
  | Paused: i32
  | Stopped
EQ_ORIGIN: EqPair = EqPair { a: 0, b: 0 }
eq_table: [2]EqPair
eq_result: (x: EqPair, y: EqPair): Bool = x == y
eq_condition: (x: EqPair, y: EqPair): i32 = x == y ? 1 | 2
eq_block: (x: EqPair, y: EqPair): i32 {
  r: i32 = 0
  x != y ? { r = r + 1 }
  x == y ? { r = r + 2 }
  r
}
eq_loop: (x: EqPair, y: EqPair): i32 {
  cursor: EqPair = x
  steps: i32 = 0
  while cursor != y && steps < 10 {
    cursor.b = cursor.b + u32(1)
    steps = steps + 1
  }
  steps
}
eq_narrowed: (s: EqState, t: EqState): i32 = s ?
  | .Running(n) -> (s == t ? 1 | 2)
  | .Paused(n) -> (s != t ? 3 | 4)
  | .Stopped -> (s == EqState.Stopped ? 5 | 6)`,
		typ: "EqPair",
		setup: `  eq_table[1] = EqPair { a: 7, b: 8 }
  running: EqState = .Running(1)
  paused: EqState = .Paused(1)
  stopped: EqState = .Stopped
`,
		values: []equalityValue{
			{`EqPair { a: 1, b: 2 }`, []any{1, 2}},
			{`EqPair { a: 1, b: 2 }`, []any{1, 2}},
			{`EqPair { a: 1, b: 5 }`, []any{1, 5}},
			{`EQ_ORIGIN`, []any{0, 0}},
			{`eq_table[0]`, []any{0, 0}},
			{`eq_table[1]`, []any{7, 8}},
		},
		checks: []string{
			`eq_result(v0, v1)`,
			`!eq_result(v0, v2)`,
			`eq_condition(v0, v1) == 1`,
			`eq_condition(v0, v2) == 2`,
			`eq_block(v0, v1) == 2`,
			`eq_block(v0, v2) == 1`,
			`eq_loop(v0, v2) == 3`,
			`eq_loop(v0, v1) == 0`,
			`eq_loop(v2, v0) == 10`,
			`(v0 == v1) == (v3 == v4)`,
			`(v0 == v1) != (v0 == v2)`,
			`v0 == v1 && v0 != v2 && !(v3 != v4)`,
			`v0 != v1 || v3 == v4`,
			`eq_table[1] == EqPair { a: 7, b: 8 }`,
			`eq_narrowed(running, running) == 1`,
			`eq_narrowed(running, paused) == 2`,
			`eq_narrowed(paused, paused) == 4`,
			`eq_narrowed(paused, running) == 3`,
			`eq_narrowed(stopped, stopped) == 5`,
		},
	},
	{
		// A match on a literal pattern compares the scrutinee with the
		// literal by the same equality: an integer by its value, a string
		// by its bytes.
		name: "literal patterns",
		decls: `EqLimit: type = u16 where value < u16(8)
EqOption: type =
  | Chosen: u32
  | Skipped
eq_classify: (n: u32): i32 = n ?
  | 0 -> 10
  | 1 -> 20
  | _ -> 30
eq_word: (s: string): i32 = s ?
  | "one" -> 1
  | "two" -> 2
  | "" -> 3
  | _ -> 0
eq_flag: (b: Bool): i32 = b ?
  | true -> 5
  | false -> 6
eq_limit: (s: EqLimit): i32 = s ?
  | 3 -> 1
  | _ -> 2
eq_chosen: (o: EqOption): i32 = o ?
  | .Chosen(0) -> 1
  | .Chosen(7) -> 2
  | .Chosen(n) -> 3
  | .Skipped -> 4
eq_statement: (n: u32): i32 {
  r: i32 = 0
  n ?
    | 0 => { r = 1 }
    | 4294967295 => { r = 2 }
    | _ => { r = 3 }
  r
}`,
		typ: "u32",
		setup: `  raw: [3]u8 = [u8(116), u8(119), u8(111)]
  bytes: []u8 = view(&raw)
  two: string = str_from_utf8(bytes)
  chosen: EqOption = .Chosen(7)
  other: EqOption = .Chosen(8)
  none: EqOption = .Chosen(0)
  skipped: EqOption = .Skipped
`,
		values: []equalityValue{
			{`0`, 0},
			{`1`, 1},
			{`4294967295`, int64(4294967295)},
		},
		checks: []string{
			`eq_classify(v0) == 10`,
			`eq_classify(v1) == 20`,
			`eq_classify(v2) == 30`,
			`eq_word("one") == 1`,
			`eq_word(two) == 2`,
			`eq_word("") == 3`,
			`eq_word("on") == 0`,
			`eq_word("ones") == 0`,
			`eq_flag(v0 == v0) == 5`,
			`eq_flag(v0 == v1) == 6`,
			`eq_limit(EqLimit(u16(3))) == 1`,
			`eq_limit(EqLimit(u16(4))) == 2`,
			`eq_chosen(none) == 1`,
			`eq_chosen(chosen) == 2`,
			`eq_chosen(other) == 3`,
			`eq_chosen(skipped) == 4`,
			`eq_statement(v0) == 1`,
			`eq_statement(v2) == 2`,
			`eq_statement(v1) == 3`,
		},
	},
}

// equalityCase is one generated case: the Bool expression that must hold
// and the unit it belongs to.
type equalityCase struct {
	unit string
	oak  string
}

// equalityProgramLimit bounds the cases of one program, so the number of
// the first failing case fits a process exit status.
const equalityProgramLimit = 250

// equalityProgram assembles one program from units: a function per unit
// that returns the number of its first failing case, and a main that
// returns the first of those.
func equalityProgram(units []equalityUnit) (string, []equalityCase) {
	var src strings.Builder
	var cases []equalityCase
	src.WriteString("eq_note: (bad: i32, number: i32, holds: Bool): i32 = (bad == 0 && !holds) ? number | bad\n")
	src.WriteString("eq_first: (bad: i32, next: i32): i32 = bad == 0 ? next | bad\n\n")
	for i, unit := range units {
		if unit.decls != "" {
			src.WriteString(unit.decls + "\n")
		}
		fmt.Fprintf(&src, "eq_unit_%d: (): i32 {\n%s", i, unit.setup)
		for k, value := range unit.values {
			fmt.Fprintf(&src, "  v%d: %s = %s\n", k, unit.typ, value.oak)
		}
		src.WriteString("  bad: i32 = 0\n")
		add := func(expression string) {
			cases = append(cases, equalityCase{unit: unit.name, oak: expression})
			fmt.Fprintf(&src, "  bad = eq_note(bad, %d, %s)\n", len(cases), expression)
		}
		for a := range unit.values {
			for b := range unit.values {
				equal := fmt.Sprintf("v%d == v%d", a, b)
				differ := fmt.Sprintf("v%d != v%d", a, b)
				if referenceEqual(unit.values[a].ref, unit.values[b].ref) {
					add(equal)
					add("!(" + differ + ")")
				} else {
					add("!(" + equal + ")")
					add(differ)
				}
			}
		}
		for _, check := range unit.checks {
			add(check)
		}
		src.WriteString("  bad\n}\n\n")
	}
	src.WriteString("main: (): i32 {\n  bad: i32 = 0\n")
	for i := range units {
		fmt.Fprintf(&src, "  bad = eq_first(bad, eq_unit_%d())\n", i)
	}
	src.WriteString("  bad\n}\n")
	return src.String(), cases
}

// equalityCaseCount is the number of cases a unit contributes.
func equalityCaseCount(unit equalityUnit) int {
	return 2*len(unit.values)*len(unit.values) + len(unit.checks)
}

func TestDifferentialEquality(t *testing.T) {
	// Pack the units, first fit, into as few programs as the exit status
	// allows.
	var programs [][]equalityUnit
	var room []int
	for _, unit := range equalityUnits {
		count := equalityCaseCount(unit)
		if count > equalityProgramLimit {
			t.Fatalf("unit %q has %d cases, more than one program holds (%d)", unit.name, count, equalityProgramLimit)
		}
		placed := false
		for i := range programs {
			if count <= room[i] {
				programs[i] = append(programs[i], unit)
				room[i] -= count
				placed = true
				break
			}
		}
		if !placed {
			programs = append(programs, []equalityUnit{unit})
			room = append(room, equalityProgramLimit-count)
		}
	}
	total := 0
	for number, units := range programs {
		src, cases := equalityProgram(units)
		total += len(cases)
		name := fmt.Sprintf("equality_%d", number)
		comp := func() Compilation { return New().WithSource(name+".oak", src) }
		report := func(t *testing.T, lane string, got int64, abnormal bool) {
			t.Helper()
			switch {
			case abnormal:
				t.Errorf("%s: the program trapped\n%s", lane, src)
			case got < 0 || got > int64(len(cases)):
				t.Errorf("%s: main returned %d, outside the %d cases\n%s", lane, got, len(cases), src)
			case got != 0:
				failed := cases[got-1]
				t.Errorf("%s: case %d does not hold: %s (%s)\n%s", lane, got, failed.oak, failed.unit, src)
			}
		}
		t.Run(name, func(t *testing.T) {
			t.Run("interpreter", func(t *testing.T) {
				report(t, "interpreter", interpretCheckedCompilation(t, comp()), false)
			})
			t.Run("c", func(t *testing.T) {
				_, code, abnormal := buildAndRunFrom(t, name, comp())
				report(t, "C backend", int64(code), abnormal)
			})
			t.Run("native", func(t *testing.T) {
				// Which bodies the native backend lowered itself and which
				// it left to the C backend is part of what this lane ran.
				var lowered, left []string
				sink := func(d *diagnostic.Diagnostic) {
					if d.Source != "native" {
						return
					}
					if strings.Contains(d.Message, "left to the C backend") {
						left = append(left, d.Message)
					} else if strings.Contains(d.Message, "asm unit ") {
						lowered = append(lowered, d.Message)
					}
				}
				code, abnormal := buildNativeAndRun(t, name+"_native", comp().WithDiagnosticSink(sink))
				report(t, "native backend", int64(code), abnormal)
				t.Logf("native backend: %d bodies lowered, %d left to the C backend", len(lowered), len(left))
				for _, message := range append(lowered, left...) {
					t.Logf("  %s", message)
				}
			})
		})
	}
	t.Logf("%d cases in %d programs, each on the interpreter, the C backend and the native backend", total, len(programs))
}
