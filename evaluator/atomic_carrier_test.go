package evaluator

import (
	"fmt"
	"math"
	"testing"

	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// An atomic cell holds values of its carrier
// (docs/spec/65-machine-memory.md sections 1, 4 and 8). These programs run
// without the checker's width oracle unless a test installs one, so the
// interpreter's own operators do not wrap here: `u8(250) + u8(10)` is 260.
// Whatever reaches a cell is folded into the cell's carrier all the same.

// evalAtomicStatements evaluates top-level statements in env and returns the
// last value.
func evalAtomicStatements(t *testing.T, env *object.Environment, input string) object.Object {
	t.Helper()
	p := parser.New(scanner.New("package main\n" + input))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("parser errors: %v\n%s", errs, input)
	}
	result := Eval(program, env)
	if failed, isErr := result.(*object.Error); isErr {
		t.Fatalf("interpreter error: %s\n%s", failed.Message, input)
	}
	return result
}

// boundInteger reads the integer a program bound to name.
func boundInteger(t *testing.T, env *object.Environment, name string) int64 {
	t.Helper()
	bound, found := env.Get(name)
	integer, isInt := bound.(*object.Integer)
	if !found || !isInt {
		t.Fatalf("%s is %v, want an integer", name, bound)
	}
	return integer.Value
}

// A fetch-add wraps at the carrier width, in two's complement for a signed
// carrier, and returns the prior value: at and across the wrap point of every
// carrier, upward and downward.
func TestAtomicEvaluatorFetchAddWrapsAtCarrierWidth(t *testing.T) {
	for _, c := range []struct {
		carrier      string
		start, delta string
		prior, after int64
	}{
		{"u8", "u8(254)", "u8(1)", 254, 255},
		{"u8", "u8(255)", "u8(1)", 255, 0},
		{"u8", "u8(250)", "u8(10)", 250, 4},
		{"u8", "u8(16)", "u8(0) - u8(8)", 16, 8},
		{"u16", "u16(65534)", "u16(1)", 65534, 65535},
		{"u16", "u16(65535)", "u16(1)", 65535, 0},
		{"u16", "u16(16)", "u16(0) - u16(8)", 16, 8},
		{"u32", "u32(4294967294)", "u32(1)", 4294967294, 4294967295},
		{"u32", "u32(4294967295)", "u32(1)", 4294967295, 0},
		// The reported case: 16 + (2^32 - 8) is 8 in a u32 cell.
		{"u32", "u32(16)", "u32(4294967288)", 16, 8},
		// A u64 at or above 2^63 is its bit pattern in an Integer.
		{"u64", "u64(18446744073709551614)", "u64(1)", -2, -1},
		{"u64", "u64(18446744073709551615)", "u64(2)", -1, 1},
		{"u64", "u64(16)", "u64(18446744073709551608)", 16, 8},
		{"i8", "i8(126)", "i8(1)", 126, 127},
		{"i8", "i8(127)", "i8(1)", 127, -128},
		{"i8", "i8(-127)", "i8(-1)", -127, -128},
		{"i8", "i8(-128)", "i8(-1)", -128, 127},
		{"i8", "i8(-1)", "i8(1)", -1, 0},
		{"i8", "i8(-128)", "i8(-128)", -128, 0},
		{"i16", "i16(32767)", "i16(1)", 32767, -32768},
		{"i16", "i16(-32768)", "i16(-1)", -32768, 32767},
		{"i32", "i32(2147483647)", "i32(1)", 2147483647, -2147483648},
		{"i32", "i32(-2147483648)", "i32(-1)", -2147483648, 2147483647},
		{"i64", "i64(9223372036854775807)", "i64(1)", math.MaxInt64, math.MinInt64},
		{"i64", "i64(-9223372036854775807) - i64(1)", "i64(-1)", math.MinInt64, math.MaxInt64},
	} {
		t.Run(fmt.Sprintf("%s %s + %s", c.carrier, c.start, c.delta), func(t *testing.T) {
			env := object.NewEnvironment()
			evalAtomicStatements(t, env, fmt.Sprintf(`
cell: Atomic[%[1]s]
atomic_store_relaxed(cell, %[2]s)
prior: %[1]s = atomic_fetch_add_relaxed(cell, %[3]s)
after: %[1]s = atomic_load_relaxed(cell)
`, c.carrier, c.start, c.delta))
			if got := boundInteger(t, env, "prior"); got != c.prior {
				t.Errorf("fetch-add returned %d, want the prior value %d", got, c.prior)
			}
			if got := boundInteger(t, env, "after"); got != c.after {
				t.Errorf("the cell holds %d, want %d", got, c.after)
			}
		})
	}
}

// A store, an exchange and both operands of a compare-exchange are folded
// into the carrier, and the compare-exchange compares carrier values.
func TestAtomicEvaluatorOperandsFoldIntoCarrier(t *testing.T) {
	for _, c := range []struct {
		name, program string
		want          map[string]int64
	}{
		{"u8", `
cell: Atomic[u8]
atomic_store_seq_cst(cell, u8(250) + u8(10))
stored: u8 = atomic_load_seq_cst(cell)
swapped: u8 = atomic_exchange_acq_rel(cell, u8(200) + u8(100))
held: u8 = atomic_load_acquire(cell)
missed: u8 = atomic_compare_exchange_seq_cst_seq_cst(cell, u8(250) + u8(51), u8(9))
kept: u8 = atomic_load_relaxed(cell)
taken: u8 = atomic_compare_exchange_acq_rel_acquire(cell, u8(250) + u8(50), u8(255) + u8(2))
final: u8 = atomic_load_relaxed(cell)
`, map[string]int64{"stored": 4, "swapped": 4, "held": 44, "missed": 44, "kept": 44, "taken": 44, "final": 1}},
		{"i16", `
cell: Atomic[i16]
atomic_store_release(cell, i16(32767) + i16(1))
stored: i16 = atomic_load_seq_cst(cell)
swapped: i16 = atomic_exchange_seq_cst(cell, i16(-32768) - i16(2))
held: i16 = atomic_load_acquire(cell)
missed: i16 = atomic_compare_exchange_relaxed_relaxed(cell, i16(32767) + i16(32767), i16(9))
kept: i16 = atomic_load_relaxed(cell)
taken: i16 = atomic_compare_exchange_seq_cst_acquire(cell, i16(-32768) - i16(2), i16(32767) + i16(32767) + i16(1))
final: i16 = atomic_load_relaxed(cell)
`, map[string]int64{"stored": -32768, "swapped": -32768, "held": 32766, "missed": 32766, "kept": 32766, "taken": 32766, "final": -1}},
	} {
		t.Run(c.name, func(t *testing.T) {
			env := object.NewEnvironment()
			evalAtomicStatements(t, env, c.program)
			for name, want := range c.want {
				if got := boundInteger(t, env, name); got != want {
					t.Errorf("%s = %d, want %d", name, got, want)
				}
			}
		})
	}
}

// A cell's carrier is its static type where it is created: a named cell's
// annotation, an array's element type, a record field's declared type. Every
// shape of atomic storage gives each of its cells the carrier written there.
func TestAtomicEvaluatorCellTakesDeclaredCarrier(t *testing.T) {
	for _, carrier := range []string{"u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64"} {
		declarations := fmt.Sprintf(`
Rec: type = struct {
  pad: u32
  hits: Atomic[%[1]s]
  lanes: [2]Atomic[%[1]s]
}
scalar: Atomic[%[1]s]
cells: [2]Atomic[%[1]s]
grid: [2][2]Atomic[%[1]s]
rec: Rec
recs: [2]Rec
`, carrier)
		for _, path := range []string{
			"scalar", "cells[1]", "grid[1][0]", "rec.hits", "rec.lanes[1]", "recs[1].hits", "recs[0].lanes[1]",
		} {
			cell, isCell := evalAtomicStatements(t, object.NewEnvironment(), declarations+path).(*object.AtomicCell)
			if !isCell {
				t.Fatalf("Atomic[%s]: %s is not a cell", carrier, path)
			}
			if got, want := cell.Inspect(), "Atomic["+carrier+"](0)"; got != want {
				t.Errorf("%s is %s, want %s", path, got, want)
			}
		}
	}
	// Cells of different carriers in one record each keep their own.
	env := object.NewEnvironment()
	evalAtomicStatements(t, env, `
Mixed: type = struct {
  narrow: Atomic[u8]
  pad: u32
  signed: Atomic[i16]
  wide: [2]Atomic[u32]
}
mixed: [2]Mixed
atomic_store_relaxed(mixed[1].narrow, u8(250))
atomic_store_relaxed(mixed[1].signed, i16(32767))
atomic_store_relaxed(mixed[1].wide[1], u32(4294967295))
a: u8 = atomic_fetch_add_relaxed(mixed[1].narrow, u8(10))
b: i16 = atomic_fetch_add_relaxed(mixed[1].signed, i16(1))
c: u32 = atomic_fetch_add_relaxed(mixed[1].wide[1], u32(2))
narrow: u8 = atomic_load_relaxed(mixed[1].narrow)
signed: i16 = atomic_load_relaxed(mixed[1].signed)
wide: u32 = atomic_load_relaxed(mixed[1].wide[1])
untouched: u32 = atomic_load_relaxed(mixed[0].wide[1])
`)
	for name, want := range map[string]int64{"a": 250, "b": 32767, "c": 4294967295, "narrow": 4, "signed": -32768, "wide": 1, "untouched": 0} {
		if got := boundInteger(t, env, name); got != want {
			t.Errorf("%s = %d, want %d", name, got, want)
		}
	}
}

// The reported program, as the type-checked tree runs it: with the checker's
// width oracle the delta `u32(0) - EIGHT` is the u32 value 2^32 - 8, and the
// cell holding 16 must wrap to 8 — one unit left — as the compiled program's
// `_Atomic(u32)` does, not hold 2^32 + 8.
func TestAtomicEvaluatorWrappedDeltaThroughSpan(t *testing.T) {
	env := object.NewEnvironment()
	env.SetArithmeticWidths(func(token.Token) (string, bool) { return "u32", true })
	result := evalAtomicStatements(t, env, `
EIGHT: u32 = 8

Rec: type = struct {
  pad: u32
  hits: Atomic[u32]
}

drop: (cells: [*]Atomic[u32]): u32 {
  atomic_fetch_add_relaxed(cells[0], u32(0) - EIGHT)
}

units: (cells: [*]Atomic[u32]): u32 {
  atomic_load_relaxed(cells[0]) >> u32(3)
}

drop_field: (recs: [*]Rec): u32 {
  atomic_fetch_add_relaxed(recs[0].hits, u32(0) - EIGHT)
}

units_field: (recs: [*]Rec): u32 {
  atomic_load_relaxed(recs[0].hits) >> u32(3)
}

counter: Atomic[u32]

main: (): u32 {
  cells: [1]Atomic[u32]
  atomic_store_relaxed(cells[0], u32(16))
  prior: u32 = drop(span(&cells))
  recs: [1]Rec
  atomic_store_relaxed(recs[0].hits, u32(16))
  prior_field: u32 = drop_field(span(&recs))
  atomic_store_relaxed(counter, u32(16))
  prior_global: u32 = atomic_fetch_add_relaxed(counter, u32(0) - EIGHT)
  units(span(&cells)) * u32(100) + units_field(span(&recs)) * u32(10) + (atomic_load_relaxed(counter) >> u32(3))
}

main()
`)
	integer, isInt := result.(*object.Integer)
	if !isInt || integer.Value != 111 {
		t.Fatalf("units left = %v, want 111: one unit in the span's cell, in the record's cell and in the global cell", result.Inspect())
	}
}

// Atomic storage of no elements is storage like any other. An array of no
// cells, of no records that hold cells, or of no arrays of cells is an empty
// array, and a record's zero-length array of cells is an empty field; an
// array of some such elements still gives each element its own cells. The
// first element of an array of records was once taken unconditionally, so
// `recs: [0]Rec` stopped the interpreter with an index out of range.
func TestAtomicEvaluatorZeroLengthStorage(t *testing.T) {
	declarations := `
Rec: type = struct {
  pad: u32
  hits: Atomic[u8]
}
Lanes: type = struct {
  lanes: [0]Atomic[u8]
}
Mixed: type = struct {
  hits: Atomic[u8]
  lanes: [0]Atomic[u8]
}
Box[T]: type = struct {
  item: T
  hits: Atomic[u8]
}
`
	for _, c := range []struct{ declaration, path, want string }{
		{"recs: [0]Rec", "recs", "[]"},
		{"cells: [0]Atomic[u8]", "cells", "[]"},
		{"grid: [0][2]Atomic[u8]", "grid", "[]"},
		{"grid: [2][0]Atomic[u8]", "grid", "[[], []]"},
		{"deep: [0][0]Atomic[u8]", "deep", "[]"},
		{"lanes: Lanes", "lanes", "{lanes: []}"},
		{"none: [0]Lanes", "none", "[]"},
		{"two: [2]Lanes", "two", "[{lanes: []}, {lanes: []}]"},
		{"mixed: Mixed", "mixed.lanes", "[]"},
		{"mixed: Mixed", "mixed.hits", "Atomic[u8](0)"},
		{"mixes: [0]Mixed", "mixes", "[]"},
		{"boxes: [0]Box[u32]", "boxes", "[]"},
		{"one: [1]Rec", "one[0].hits", "Atomic[u8](0)"},
	} {
		result := evalAtomicStatements(t, object.NewEnvironment(), declarations+c.declaration+"\n"+c.path)
		if got := result.Inspect(); got != c.want {
			t.Errorf("%s: %s is %s, want %s", c.declaration, c.path, got, c.want)
		}
	}
	// Every element of an array of records has its own cells.
	env := object.NewEnvironment()
	evalAtomicStatements(t, env, declarations+`
recs: [3]Rec
atomic_store_relaxed(recs[0].hits, u8(1))
atomic_store_relaxed(recs[1].hits, u8(2))
atomic_store_relaxed(recs[2].hits, u8(3))
a: u8 = atomic_load_relaxed(recs[0].hits)
b: u8 = atomic_load_relaxed(recs[1].hits)
c: u8 = atomic_load_relaxed(recs[2].hits)
`)
	for name, want := range map[string]int64{"a": 1, "b": 2, "c": 3} {
		if got := boundInteger(t, env, name); got != want {
			t.Errorf("%s = %d, want %d", name, got, want)
		}
	}
}
