package compiler

import (
	"fmt"
	"strings"
	"testing"
)

// A record that holds an atomic cell is zero-initialized like every other
// record: each of its other fields starts at the zero of its own type
// (docs/spec/10-syntax.md section 2; docs/spec/30-adts-patterns.md section 2
// for a sum's first variant). The interpreter once gave those fields the
// integer 0 whatever their type, so a Bool beside a cell did not read as
// false, a sum matched no variant and an array could not be indexed, while
// the compiled program's storage is zero.

// atomicZeroFields are the field types a zero-initialized record may hold
// that the C backend lays out: each field's name, its type, and the check
// that a field is that type's zero (%s is the field's path).
var atomicZeroFields = []struct{ name, typ, isZero string }{
	{"ready", "Bool", "!%s"},
	{"narrow", "u8", "%s == u8(0)"},
	{"short", "u16", "%s == u16(0)"},
	{"word", "u32", "%s == u32(0)"},
	{"long", "u64", "%s == u64(0)"},
	{"signed_narrow", "i8", "%s == i8(0)"},
	{"signed_short", "i16", "%s == i16(0)"},
	{"signed_word", "i32", "%s == i32(0)"},
	{"signed_long", "i64", "%s == i64(0)"},
	{"wide", "u128", "%s == u128(0)"},
	{"single", "f32", "%s == f32(0.0)"},
	{"double", "f64", "%s == 0.0"},
	{"half", "f16", "f32(%s) == f32(0.0)"},
	{"brain", "bf16", "f32(%s) == f32(0.0)"},
	{"tiny", "f8e4m3", "f32(%s) == f32(0.0)"},
	{"wee", "f8e5m2", "f32(%s) == f32(0.0)"},
	{"inner", "Inner", "%[1]s.count == u32(0) && !%[1]s.set"},
	{"words", "[2]u32", "%[1]s[0] == u32(0) && %[1]s[1] == u32(0)"},
	{"flags", "[2]Bool", "!%[1]s[0] && !%[1]s[1]"},
	{"inners", "[2]Inner", "%[1]s[1].count == u32(0) && !%[1]s[1].set"},
	{"grid", "[2][2]u8", "%[1]s[0][1] == u8(0) && %[1]s[1][1] == u8(0)"},
	{"color", "Color", "%s == .Red"},
	{"shape", "Shape", "%s ? | .Box(v) => v == u8(0) | .Dot => false"},
	{"crate", "Crate", "%s ? | .Packed(v) => v.count == u32(0) && !v.set | .Unpacked => false"},
	{"phase", "Phase", "%s ? | .Idle => true | .Busy(v) => false"},
	{"maybe", "Option[u32]", "%s ? | .Some(v) => v == u32(0) | .None => false"},
	{"outcome", "Result[Bool, u8]", "%s ? | .Ok(v) => !v | .Err(e) => false"},
	{"slot", "Slot", "u16(%s) == u16(0)"},
	{"pair", "Pair[u32]", "%[1]s.left == u32(0) && %[1]s.right == u32(0)"},
}

// atomicZeroProgram declares the same record with and without a cell, and
// checks field by field that both hold the type's zero; then that an array
// of such records and a global of such a record type do, and that the cells
// are cells beside ordinary storage. main returns how many checks passed
// before the first that did not.
func atomicZeroProgram() (string, []string) {
	var fields, body strings.Builder
	var checks []string
	check := func(what, condition string) {
		k := len(checks) + 1
		fmt.Fprintf(&body, "  passed = tally(passed, u32(%d), %s)\n", k, condition)
		checks = append(checks, what)
	}
	for _, field := range atomicZeroFields {
		fmt.Fprintf(&fields, "  %s: %s\n", field.name, field.typ)
		fmt.Fprintf(&body, "  plain_%s: Bool = %s\n", field.name, fmt.Sprintf(field.isZero, "plain."+field.name))
		fmt.Fprintf(&body, "  celled_%s: Bool = %s\n", field.name, fmt.Sprintf(field.isZero, "celled."+field.name))
		check(fmt.Sprintf("the zero of a %s field, without a cell and beside one", field.typ),
			fmt.Sprintf("plain_%[1]s && celled_%[1]s", field.name))
	}
	check("the fields of the records in an array of records that hold cells",
		"!several[0].ready && !several[1].ready && several[1].words[1] == u32(0) && several[1].color == .Red && several[0].single == f32(0.0)")
	check("the fields of a global record that holds cells",
		"!global.ready && global.words[1] == u32(0) && global.color == .Red && global.single == f32(0.0)")
	body.WriteString(`  atomic_store_relaxed(celled.hits, u8(250))
  atomic_store_relaxed(several[1].lanes[1], u16(65535))
  atomic_store_relaxed(global.hits, u8(7))
  celled.ready = true
  celled.words[1] = u32(9)
  several[1].flags[0] = true
  bumped: u8 = atomic_fetch_add_relaxed(celled.hits, u8(10))
  wrapped: u16 = atomic_fetch_add_relaxed(several[1].lanes[1], u16(2))
`)
	check("the cells beside the fields",
		"bumped == u8(250) && atomic_load_relaxed(celled.hits) == u8(4) && wrapped == u16(65535) && atomic_load_relaxed(several[1].lanes[1]) == u16(1) && atomic_load_relaxed(global.hits) == u8(7)")
	check("the fields beside the cells, once written",
		"celled.ready && celled.words[1] == u32(9) && celled.words[0] == u32(0) && several[1].flags[0] && !several[0].flags[0] && !several[1].flags[1]")

	program := fmt.Sprintf(`
Inner: type = struct {
  count: u32
  set: Bool
}

Color: type = Red | Green | Blue
Shape: type = Box: u8 | Dot
Crate: type = Packed: Inner | Unpacked
Phase: type = Idle | Busy: u8
Option[T]: type = Some: T | None
Result[T, E]: type = Ok: T | Err: E
Slot: type = u16 where value < u16(8)

Pair[T]: type = struct {
  left: T
  right: T
}

Plain: type = struct {
%[1]s}

Celled: type = struct {
  hits: Atomic[u8]
%[1]s  lanes: [2]Atomic[u16]
}

global: Celled

tally: (passed: u32, k: u32, ok: Bool): u32 = (passed + u32(1) == k && ok) ? k | passed

main: (): i32 {
  plain: Plain
  celled: Celled
  several: [2]Celled
  passed: u32 = 0
%[2]s  i32_bits_u32(passed)
}
`, fields.String(), body.String())
	return program, checks
}

func TestDifferentialAtomicRecordZeroValues(t *testing.T) {
	src, checks := atomicZeroProgram()
	report := func(lane string, passed int64) {
		t.Helper()
		if passed == int64(len(checks)) {
			return
		}
		if passed < 0 || passed > int64(len(checks)) {
			t.Errorf("%s: main returned %d, want %d (every check passed)", lane, passed, len(checks))
			return
		}
		t.Errorf("%s: check %d of %d failed: %s", lane, passed+1, len(checks), checks[passed])
	}
	_, compiled, abnormal := buildAndRunOutput(t, "atomic_record_zero", src)
	if abnormal {
		t.Fatalf("the compiled program trapped")
	}
	report("compiled C", int64(compiled))
	report("interpreter", interpretChecked(t, src))
}

// The standard library's sums, under both spellings of the optional type
// (`Optional[T]` is `Option[T]`, stdlib/std.oak): a field of one starts at
// the first variant with a zero payload — `.Some(0)`, `.Ok(0)` — with or
// without a cell beside it, in both realizations. The interpreter had no
// zero value for an instantiation of a generic sum, so a record holding one
// could not be declared without an initializer there.
func TestDifferentialOptionalFieldBesideCell(t *testing.T) {
	src := `
import(std)

Plain: type = struct {
  maybe: Option[u32]
  other: Optional[Bool]
  outcome: Result[u8, Bool]
}

Celled: type = struct {
  hits: Atomic[u8]
  maybe: Option[u32]
  other: Optional[Bool]
  outcome: Result[u8, Bool]
}

main: (): i32 {
  plain: Plain
  celled: Celled
  a: Bool = plain.maybe ? | .Some(v) => v == u32(0) | .None => false
  b: Bool = plain.other ? | .Some(v) => !v | .None => false
  c: Bool = plain.outcome ? | .Ok(v) => v == u8(0) | .Err(e) => false
  d: Bool = celled.maybe ? | .Some(v) => v == u32(0) | .None => false
  e: Bool = celled.other ? | .Some(v) => !v | .None => false
  f: Bool = celled.outcome ? | .Ok(v) => v == u8(0) | .Err(e) => false
  atomic_store_relaxed(celled.hits, u8(36))
  ok: Bool = a && b && c && d && e && f
  ok ? i32(atomic_load_relaxed(celled.hits)) + 6 | 7
}
`
	if code, abnormal := buildAndRun(t, "optional_field_beside_cell", src); abnormal || code != 42 {
		t.Errorf("compiled: exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
	if got := interpretChecked(t, src); got != 42 {
		t.Errorf("interpreter: %d, want 42", got)
	}
}
