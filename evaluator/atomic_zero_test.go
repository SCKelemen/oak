package evaluator

import (
	"reflect"
	"testing"

	"github.com/SCKelemen/oak/object"
)

// A record that holds an atomic cell is zero-initialized by the routine that
// zero-initializes every other record (zeroValue), so each of its other
// fields starts at the zero of its own type: `false` for a Bool, the first
// variant for a sum, zero elements for an array (docs/spec/10-syntax.md
// section 2, docs/spec/30-adts-patterns.md section 2). Such a record once
// gave every other field the integer 0 whatever its type, so `!r.ready` on a
// zero-initialized record was false, a sum field matched no variant and an
// array field could not be indexed.

// zeroFieldCases are the field types a zero-initialized record may hold,
// each with the declarations it needs and its zero value as Inspect prints
// it.
var zeroFieldCases = []struct{ name, declarations, field, want string }{
	{"Bool", "", "Bool", "false"},
	{"u8", "", "u8", "0"},
	{"u16", "", "u16", "0"},
	{"u32", "", "u32", "0"},
	{"u64", "", "u64", "0"},
	{"i8", "", "i8", "0"},
	{"i16", "", "i16", "0"},
	{"i32", "", "i32", "0"},
	{"i64", "", "i64", "0"},
	{"u128", "", "u128", "0"},
	{"int", "", "int", "0"},
	{"uint", "", "uint", "0"},
	{"ptr", "", "ptr", "0"},
	{"uptr", "", "uptr", "0"},
	{"byte", "", "byte", "0"},
	{"rune", "", "rune", "0"},
	{"f32", "", "f32", "0"},
	{"f64", "", "f64", "0"},
	{"f16", "", "f16", "0"},
	{"bf16", "", "bf16", "0"},
	{"f8e4m3", "", "f8e4m3", "0"},
	{"f8e5m2", "", "f8e5m2", "0"},
	{"unit", "", "()", "null"},
	{"record", "Inner: type = struct {\n  a: u32\n}\n", "Inner", "{a: 0}"},
	{"record of a Bool", "Flag: type = struct {\n  set: Bool\n}\n", "Flag", "{set: false}"},
	{"array", "", "[2]u32", "[0, 0]"},
	{"array of Bool", "", "[2]Bool", "[false, false]"},
	{"array of records", "Inner: type = struct {\n  a: u32\n}\n", "[2]Inner", "[{a: 0}, {a: 0}]"},
	{"nested array", "", "[2][2]u8", "[[0, 0], [0, 0]]"},
	{"empty array", "", "[0]u8", "[]"},
	{"enum", "Color: type = Red | Green | Blue\n", "Color", "Color.Red"},
	{"sum with a first payload", "Shape: type = Box: u8 | Dot\n", "Shape", "Shape.Box(0)"},
	{"sum with a later payload", "Shape: type = Dot | Box: u8\n", "Shape", "Shape.Dot"},
	{"sum with a Bool payload", "Lamp: type = Lit: Bool | Dark\n", "Lamp", "Lamp.Lit(false)"},
	{"sum with a record payload", "Inner: type = struct {\n  a: u32\n}\nCrate: type = Packed: Inner | Unpacked\n", "Crate", "Crate.Packed({a: 0})"},
	{"Option", "Option[T]: type = Some: T | None\n", "Option[u32]", "Option.Some(0)"},
	{"Option of Bool", "Option[T]: type = Some: T | None\n", "Option[Bool]", "Option.Some(false)"},
	{"Option of Option", "Option[T]: type = Some: T | None\n", "Option[Option[u8]]", "Option.Some(Option.Some(0))"},
	{"Option of an array", "Option[T]: type = Some: T | None\n", "Option[[2]u8]", "Option.Some([0, 0])"},
	{"Option of a record", "Inner: type = struct {\n  a: u32\n}\nOption[T]: type = Some: T | None\n", "Option[Inner]", "Option.Some({a: 0})"},
	{"array of Option", "Option[T]: type = Some: T | None\n", "[2]Option[u32]", "[Option.Some(0), Option.Some(0)]"},
	{"Result", "Result[T, E]: type = Ok: T | Err: E\n", "Result[Bool, u8]", "Result.Ok(false)"},
	{"generic sum with no first payload", "Maybe[T]: type = Nothing | Just: T\n", "Maybe[u32]", "Maybe.Nothing"},
	{"generic sum with a fixed first payload", "Tagged[T]: type = Count: u16 | Item: T\n", "Tagged[Bool]", "Tagged.Count(0)"},
	{"refinement", "Slot: type = u16 where value < u16(8)\n", "Slot", "0"},
	{"generic record", "Pair[T]: type = struct {\n  a: T\n}\n", "Pair[Bool]", "{a: false}"},
	// A view and a span of zeroed storage are the empty window.
	{"view", "", "[]u8", "view[0:0]"},
	{"span", "", "[*]u8", "span[0:0]"},
	{"view of records", "Inner: type = struct {\n  a: u32\n}\n", "[]Inner", "view[0:0]"},
	// The types of the compiler-known libraries.
	{"simd vector", "", "simd.U32x4", "simd.U32x4(00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00)"},
	{"simd vector of floats", "", "simd.F64x2", "simd.F64x2(00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00)"},
	{"c integer", "", "c.Int32", "0"},
	{"c size", "", "c.Size", "0"},
	{"c float", "", "c.Double", "0"},
	{"c Bool", "", "c.Bool", "false"},
	// A record type written where the field is declared.
	{"record written in place", "", "{ a: u8, b: Bool }", "{a: 0, b: false}"},
}

// For every field type, the field of a record with a cell and the field of
// the same record without one have equal zero values, and that value is the
// type's zero. The cell is a cell, and the same holds for the elements of an
// array of such records.
func TestAtomicRecordFieldsHaveTheirOwnZero(t *testing.T) {
	for _, c := range zeroFieldCases {
		t.Run(c.name, func(t *testing.T) {
			env := object.NewEnvironment()
			evalAtomicStatements(t, env, c.declarations+`
Plain: type = struct {
  f: `+c.field+`
}
Celled: type = struct {
  hits: Atomic[u8]
  f: `+c.field+`
  lanes: [2]Atomic[i16]
}
plain: Plain
celled: Celled
several: [2]Celled
`)
			field := func(name string, index int) (object.Object, *object.Record) {
				t.Helper()
				bound, _ := env.Get(name)
				if array, isArray := bound.(*object.Array); isArray && index < len(array.Elements) {
					bound = array.Elements[index]
				}
				record, isRecord := bound.(*object.Record)
				if !isRecord || record.Fields["f"] == nil {
					t.Fatalf("%s is %v, want a record with the field f", name, bound)
				}
				return record.Fields["f"], record
			}
			plain, _ := field("plain", 0)
			if got := plain.Inspect(); got != c.want {
				t.Errorf("without a cell the field is %s, want %s", got, c.want)
			}
			for _, holder := range []struct {
				name  string
				index int
			}{{"celled", 0}, {"several", 0}, {"several", 1}} {
				got, record := field(holder.name, holder.index)
				if !reflect.DeepEqual(got, plain) {
					t.Errorf("%s[%d]: the field beside a cell is %s (%T), without one %s (%T)", holder.name, holder.index, got.Inspect(), got, plain.Inspect(), plain)
				}
				if cell, isCell := record.Fields["hits"].(*object.AtomicCell); !isCell || cell.Inspect() != "Atomic[u8](0)" {
					t.Errorf("%s[%d]: hits is %v, want the cell Atomic[u8](0)", holder.name, holder.index, record.Fields["hits"])
				}
				if lanes, isArray := record.Fields["lanes"].(*object.Array); !isArray || lanes.Inspect() != "[Atomic[i16](0), Atomic[i16](0)]" {
					t.Errorf("%s[%d]: lanes is %v, want two i16 cells", holder.name, holder.index, record.Fields["lanes"])
				}
			}
		})
	}
}

// The reported program: a zero-initialized Bool beside a cell is false, as a
// local, as a global, and in an array of such records; and the fields are
// values of their types, so the program can use them.
func TestAtomicRecordBoolFieldStartsFalse(t *testing.T) {
	result := evalAtomicStatements(t, object.NewEnvironment(), `
Rec: type = struct {
  hits: Atomic[u8]
  ready: Bool
  data: [2]u32
}

global: Rec

main: (): u32 {
  r: Rec
  recs: [2]Rec
  r.data[1] = u32(40)
  recs[1].ready = true
  atomic_store_relaxed(recs[1].hits, u8(2))
  not_ready: Bool = !r.ready && !global.ready && !recs[0].ready && recs[1].ready
  not_ready ? r.data[1] + r.data[0] + recs[0].data[1] + u32(atomic_load_relaxed(recs[1].hits)) | u32(7)
}

main()
`)
	integer, isInt := result.(*object.Integer)
	if !isInt || integer.Value != 42 {
		t.Fatalf("main() = %s, want 42", result.Inspect())
	}
}
