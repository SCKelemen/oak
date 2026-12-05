package compiler

import (
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

// A call has two typed boundaries (docs/spec/20-types.md section 3.1): each
// argument is checked against its parameter's declared type and converted
// to it, and the body's value against the declared result. The source
// inliner (compiler/inline.go; docs/spec/90-backend.md section 9) replaces
// the call and has to keep both. It kept the first and lost the second:
//
//	wide: (v: u8): u32 = v
//
//	main: (): i32 {
//	  b: u8 = 200
//	  n := wide(b)
//	  m := n + n
//	  (m > 150) ? | true => 7 | false => 1
//	}
//
// exited 1 on every compiled lane, because `n := wide(b)` became `n := b`
// and the binding was then inferred from the argument: `u8 n = b; u8 m =
// oak_add_u8(n, n);`. `oak prove` decided a theorem that says the same
// function returns the wide sum.
//
// The tests in this file hold the pass to the class. Each cell is one
// program: a kind of result, a kind of argument, a place the call stands
// in, or a kind of helper. The program is checked as written and inlined,
// interpreted from both trees, and built and run on the C lane and the
// native lane, and it is compared with the same program in which the
// helpers are `pub`, which is the cheapest way to keep the pass off them:
// a `pub` function is no candidate (inliner.candidate), and in a single
// file nothing else changes.

// boundaryCell is one program of the sweep. Its helpers are the functions
// whose names start with `h_`; `cell` holds the calls and is `pub`, so
// that only the helpers are inlined; `law` is the theorem `oak prove`
// decides about `cell` (two cells whose helper writes a global state
// none); and `main` exits 7 exactly when the program computes what the
// language says.
type boundaryCell struct {
	name   string
	source string
	// inlined names the helpers the pass must expand at least once, and
	// calls the ones every call to which must stay a call.
	inlined []string
	calls   []string
}

var boundaryCells = []boundaryCell{
	// ---- The result: what the tail is, and what the call's value is. ----

	// The program of the report. The tail is the parameter, a u8; the
	// call's value is a u32, and so is the binding inferred from it.
	{name: "result/widening_u8_u32", inlined: []string{"h_wide"}, source: `
h_wide: (v: u8): u32 = v

pub cell: (b: u8): u32 {
  n := h_wide(b)
  n + n
}

law: theorem (b: u8) { cell(b) == u32(b) + u32(b) }

main: (): i32 = cell(200) == 400 ? 7 | 1
`},
	{name: "result/widening_i8_i64", inlined: []string{"h_wide"}, source: `
h_wide: (v: i8): i64 = v

pub cell: (b: i8): i64 {
  n := h_wide(b)
  n * 1000
}

law: theorem (b: i8) { cell(b) == i64(b) * 1000 }

main: (): i32 = cell(-100) == -100000 ? 7 | 1
`},
	// A u8 shifted by 40 traps; a u64 does not.
	{name: "result/widening_u8_u64", inlined: []string{"h_wide"}, source: `
h_wide: (v: u8): u64 = v

pub cell: (b: u8): u64 {
  n := h_wide(b)
  n << 40
}

law: theorem (b: u8) { cell(b) == u64(b) << 40 }

main: (): i32 = cell(3) == 3298534883328 ? 7 | 1
`},
	// A refined value flows to its base (docs/spec/20-types.md section
	// 12): the call's value is a u16, which takes any u16 afterwards. A
	// binding inferred from the construction would be a Slot and refuse it.
	{name: "result/refinement_to_base", inlined: []string{"h_checked"}, source: `
Slot: type = u16 where value < u16(8)

h_checked: (v: u16): u16 = Slot(v)

pub cell: (b: u8): u16 {
  n := h_checked(u16(b) % 8)
  n = n + 300
  n
}

law: theorem (b: u8) { cell(b) == u16(b) % 8 + 300 }

main: (): i32 = cell(205) == 305 ? 7 | 1
`},
	{name: "result/refined_global_to_base", inlined: []string{"h_limit"}, source: `
Slot: type = u16 where value < u16(8)

limit: Slot = 5

h_limit: (): u16 = limit

pub cell: (): u16 {
  n := h_limit()
  n = n + 300
  n
}

law: theorem () { cell() == 305 }

main: (): i32 = cell() == 305 ? 7 | 1
`},
	// A literal where a refinement is expected is checked at compile time
	// and is a value of the refinement; the same literal with no expected
	// type is an int, which no Slot parameter takes.
	{name: "result/literal_to_refinement", inlined: []string{"h_slot"}, source: `
Slot: type = u16 where value < u16(8)

h_slot: (): Slot = 5

pub after: (s: Slot): u16 = s + 1

pub cell: (): u16 {
  n := h_slot()
  after(n)
}

law: theorem () { cell() == 6 }

main: (): i32 = cell() == 6 ? 7 | 1
`},
	// byte is u8 and rune is u32 (docs/spec/70-strings.md section 9).
	{name: "result/builtin_aliases", inlined: []string{"h_byte", "h_rune"}, source: `
h_byte: (v: u8): byte = v

h_rune: (v: u8): rune = v

pub cell: (b: u8): u32 {
  n := h_byte(b)
  r := h_rune(b)
  q := r + r
  q + u32(n + n)
}

law: theorem (b: u8) { cell(b) == u32(b) + u32(b) + u32(b + b) }

main: (): i32 = cell(200) == 544 ? 7 | 1
`},
	// A literal body takes its type from the declared result. Put where
	// the call stood it has none, and is an int.
	{name: "result/literal_body_u64", inlined: []string{"h_one"}, source: `
h_one: (): u64 = 1

pub cell: (): u64 {
  x := h_one()
  x + 4294967295
}

law: theorem () { cell() == 4294967296 }

main: (): i32 = cell() == 4294967296 ? 7 | 1
`},
	// -300 wraps to -44 in an i8.
	{name: "result/literal_body_i8", inlined: []string{"h_minus"}, source: `
h_minus: (): i8 = -100

pub cell: (): i8 {
  x := h_minus()
  x + x + x
}

law: theorem () { cell() == -44 }

main: (): i32 = cell() == -44 ? 7 | 1
`},
	// Literal arithmetic is folded in the width of its expected type:
	// 200 + 100 is 44 in a u8.
	{name: "result/literal_arithmetic_body", inlined: []string{"h_sum"}, source: `
h_sum: (): u8 = 200 + 100

pub cell: (): u8 {
  x := h_sum()
  x
}

law: theorem () { cell() == 44 }

main: (): i32 = cell() == 44 ? 7 | 1
`},
	{name: "result/bool", inlined: []string{"h_big"}, source: `
h_big: (v: u8): Bool = v > 100

pub cell: (b: u8): Bool {
  p := h_big(b)
  !p
}

law: theorem (b: u8) { cell(b) == (b <= 100) }

main: (): i32 = cell(200) ? 1 | 7
`},
	// 16777217 is not an f32: the literal is 16777216 there, and stays
	// 16777217 in the f64 a literal with no expected type is.
	{name: "result/float_literal_body", inlined: []string{"h_big"}, source: `
h_big: (): f32 = 16777217.0

pub cell: (): Bool {
  x := h_big()
  x == 16777216.0
}

law: theorem () { cell() }

main: (): i32 = cell() ? 7 | 1
`},
	// f32 does not widen by itself, so the conversion is written and the
	// tail is an f64 already: a control.
	{name: "result/float_width", inlined: []string{"h_double"}, source: `
h_double: (v: f32): f64 = f64(v)

pub cell: (a: f32): Bool {
  n := h_double(a)
  n + 1.0 > n
}

law: theorem () { cell(16777216.0) }

main: (): i32 = cell(16777216.0) ? 7 | 1
`},
	{name: "result/record", inlined: []string{"h_pair"}, source: `
Pair: type = struct { a: u32, b: u32 }

h_pair: (v: u8): Pair = Pair { a: v, b: v }

pub cell: (b: u8): u32 {
  p := h_pair(b)
  p.a + p.b
}

law: theorem (b: u8) { cell(b) == u32(b) + u32(b) }

main: (): i32 = cell(200) == 400 ? 7 | 1
`},
	// A record template's literal takes its type arguments from the
	// expected type (docs/spec/20-types.md section 9); with none it is an
	// error.
	{name: "result/generic_record", inlined: []string{"h_box"}, source: `
Box[T]: type = struct { a: T }

h_box: (v: u8): Box[u32] = Box { a: v }

pub cell: (b: u8): u32 {
  p := h_box(b)
  p.a + p.a
}

law: theorem (b: u8) { cell(b) == u32(b) + u32(b) }

main: (): i32 = cell(200) == 400 ? 7 | 1
`},
	{name: "result/sum", inlined: []string{"h_some"}, source: `
Maybe: type = Some: u32 | None

h_some: (v: u8): Maybe = Maybe.Some(v)

pub cell: (b: u8): u32 {
  m := h_some(b)
  m ?
    | .Some(v) => v + v
    | .None => 0
}

law: theorem (b: u8) { cell(b) == u32(b) + u32(b) }

main: (): i32 = cell(200) == 400 ? 7 | 1
`},
	// The payload of a generic sum is typed by the instance the result
	// declares; with no expected type it would be the argument's u8.
	{name: "result/generic_sum", inlined: []string{"h_some", "h_none"}, source: `
Opt[T]: type = Some: T | None

h_some: (v: u8): Opt[u32] = Opt.Some(v)

h_none: (): Opt[u32] = Opt.None

pub cell: (b: u8): u32 {
  m := h_some(b)
  e := h_none()
  first: u32 = m ?
    | .Some(v) => v + v
    | .None => 0
  second: u32 = e ?
    | .Some(v) => v
    | .None => 1
  first + second
}

law: theorem (b: u8) { cell(b) == u32(b) + u32(b) + 1 }

main: (): i32 = cell(200) == 401 ? 7 | 1
`},
	// Inside the arm the scrutinee is narrowed to one variant; the helper
	// returns it as its sum type, which takes another variant afterwards.
	{name: "result/narrowed_variant_as_its_sum", inlined: []string{"h_same"}, source: `
Shape: type = Circle: u32 | Square: u32

h_same: (s: Shape): Shape = s

pub cell: (r: u8): u32 {
  s: Shape = Shape.Circle(r)
  s ?
    | .Circle(q) => {
      held := h_same(s)
      held = Shape.Square(q + 1)
      held ?
        | .Circle(a) => a
        | .Square(a) => a + 1000
    }
    | .Square(a) => a
}

law: theorem (r: u8) { cell(r) == u32(r) + 1001 }

main: (): i32 = cell(5) == 1006 ? 7 | 1
`},
	// A function of type never has no leaf body: it calls another one. So
	// its call stays a call.
	{name: "result/never", calls: []string{"h_stop"}, source: `
spin: (): never = spin()

h_stop: (): never = spin()

pub cell: (b: u8): u32 {
  b == 0 ?
    | true => {
      n := h_stop()
      1
    }
    | false => u32(b) + 1
}

law: theorem (b: u8) { b == 0 || cell(b) == u32(b) + 1 }

main: (): i32 = cell(200) == 201 ? 7 | 1
`},
	// A unit helper: nothing reads its value.
	{name: "result/unit", inlined: []string{"h_add", "h_log"}, source: `
total: u32 = 0

h_add: (n: u8): () {
  total = total + n
}

h_log: (n: u8): () = h_add(n)

pub cell: (b: u8): u32 {
  h_add(b)
  h_log(b)
  total
}

main: (): i32 = cell(200) == 400 ? 7 | 1
`},

	// ---- The parameters. ----

	// An argument narrower than its parameter is converted at the call:
	// the body adds two u32 values.
	{name: "parameter/narrower_argument", inlined: []string{"h_twice"}, source: `
h_twice: (v: u32): u32 = v + v

pub cell: (b: u8): u32 = h_twice(b)

law: theorem (b: u8) { cell(b) == u32(b) + u32(b) }

main: (): i32 = cell(200) == 400 ? 7 | 1
`},
	{name: "parameter/narrower_signed_argument", inlined: []string{"h_triple"}, source: `
h_triple: (v: i64): i64 = v * 3

pub cell: (b: i8): i64 {
  m := h_triple(b)
  m
}

law: theorem (b: i8) { cell(b) == i64(b) * 3 }

main: (): i32 = cell(-100) == -300 ? 7 | 1
`},
	// The argument is evaluated in its own width, then converted: b + b
	// wraps in a u8 before the body doubles it as a u32.
	{name: "parameter/argument_expression", inlined: []string{"h_twice"}, source: `
h_twice: (v: u32): u32 = v + v

pub cell: (b: u8): u32 {
  n := h_twice(b + b)
  n
}

law: theorem (b: u8) { cell(b) == u32(b + b) + u32(b + b) }

main: (): i32 = cell(200) == 288 ? 7 | 1
`},
	// An untyped literal takes the parameter's type: 3000000000 doubled
	// wraps in a u32, and 200 doubled in a u8.
	{name: "parameter/literal_argument", inlined: []string{"h_twice", "h_wrap"}, source: `
h_twice: (v: u32): u32 = v + v

h_wrap: (v: u8): u8 = v + v

pub cell: (): u32 {
  a := h_twice(3000000000)
  c := h_wrap(200)
  a + c
}

law: theorem () { cell() == 1705032848 }

main: (): i32 = cell() == 1705032848 ? 7 | 1
`},
	// A parameter of type byte is a u8 in the body, where the sum wraps,
	// whether the argument is a bare literal, the literal's conversion as
	// written or a u8 name. `byte(21) + byte(21)` is no such sum: the
	// checker refuses it, so the literal must not stand for the parameter
	// inside its conversion.
	{name: "parameter/byte_parameter", inlined: []string{"h_twice"}, source: `
h_twice: (x: byte): byte = x + x

pub cell: (b: u8): u32 {
  bare := h_twice(21)
  written := h_twice(byte(21))
  named := h_twice(b)
  u32(bare) + u32(written) + u32(named)
}

law: theorem (b: u8) { cell(b) == 84 + u32(b + b) }

main: (): i32 = cell(200) == 228 ? 7 | 1
`},
	// A literal for a parameter of a machine-sized type. The conversions
	// `int(21)` and `uint(21)` have no C (road map Q4), so the literal
	// reaches the parameter through a typed temporary, as the call's
	// argument did.
	{name: "parameter/machine_sized_parameter", inlined: []string{"h_twice", "h_double"}, source: `
h_twice: (x: int): int = x + x

h_double: (x: uint): uint = x + x

pub cell: (): Bool {
  a := h_twice(21)
  c := h_double(21)
  a == 42 && c == 42
}

law: theorem () { cell() }

main: (): i32 = cell() ? 7 | 1
`},
	// 33554434 is 33554432 as an f32, and half of that is 16777216.
	{name: "parameter/float_literal_argument", inlined: []string{"h_half"}, source: `
h_half: (v: f32): f32 = v * 0.5

pub cell: (): Bool {
  x := h_half(33554434.0)
  x == 16777216.0
}

law: theorem () { cell() }

main: (): i32 = cell() ? 7 | 1
`},
	// A refined argument reaches a base parameter at the base.
	{name: "parameter/refined_argument_to_base", inlined: []string{"h_far"}, source: `
Slot: type = u16 where value < u16(8)

h_far: (v: u16): u16 = v + 300

pub cell: (): u16 {
  s: Slot = 5
  n := h_far(s)
  n
}

law: theorem () { cell() == 305 }

main: (): i32 = cell() == 305 ? 7 | 1
`},
	// A name is the parameter only when it is declared with the
	// parameter's type in every scope that declares it (#908).
	{name: "parameter/name_declared_twice", inlined: []string{"h_double"}, source: `
h_double: (v: u64): u64 = v + v

pub cell: (b: u8): u64 {
  r: u64 = 0
  {
    y: u32 = 4294967295
    r = h_double(y)
  }
  {
    y: u64 = b
    r = r + y
  }
  r
}

law: theorem (b: u8) { cell(b) == u64(8589934590) + u64(b) }

main: (): i32 = cell(7) == 8589934597 ? 7 | 1
`},
	// The scrutinee is narrowed to one variant where it is passed; the
	// parameter is the sum type, and the body matches on it.
	{name: "parameter/narrowed_argument", inlined: []string{"h_code"}, source: `
Mode: type = Idle | Busy

h_code: (m: Mode): u32 = m ?
  | .Idle => 1
  | .Busy => 2

pub cell: (busy: Bool): u32 {
  m: Mode = busy ? Mode.Busy | Mode.Idle
  m ?
    | .Idle => {
      n: u32 = h_code(m)
      n + 10
    }
    | .Busy => {
      n: u32 = h_code(m)
      n + 20
    }
}

law: theorem (busy: Bool) { cell(busy) == (busy ? u32(22) | u32(11)) }

main: (): i32 = cell(true) == 22 ? 7 | 1
`},

	// ---- The place the call stands in. ----

	{name: "place/annotated_binding", inlined: []string{"h_wide"}, source: `
h_wide: (v: u8): u32 = v

pub cell: (b: u8): u32 {
  n: u32 = h_wide(b)
  n + n
}

law: theorem (b: u8) { cell(b) == u32(b) + u32(b) }

main: (): i32 = cell(200) == 400 ? 7 | 1
`},
	// The binding is wider than the result: the tail is still folded as
	// the u8 the helper declares, and 44 is what the binding holds.
	{name: "place/wider_annotated_binding", inlined: []string{"h_sum"}, source: `
h_sum: (): u8 = 200 + 100

pub cell: (): u64 {
  n: u64 = h_sum()
  n
}

law: theorem () { cell() == 44 }

main: (): i32 = cell() == 44 ? 7 | 1
`},
	// Assigned to a name of the result's type, of a wider type, and to a
	// name whose declaration states no type.
	{name: "place/assignment", inlined: []string{"h_wide", "h_sum"}, source: `
h_wide: (v: u8): u32 = v

h_sum: (): u8 = 200 + 100

pub cell: (b: u8): u64 {
  same: u32 = 0
  same = h_wide(b)
  wider: u64 = 0
  wider = h_sum()
  inferred := u64(0)
  inferred = h_sum()
  u64(same) + wider + inferred
}

law: theorem (b: u8) { cell(b) == u64(b) + 88 }

main: (): i32 = cell(200) == 288 ? 7 | 1
`},
	// A refined result in a place of its base type: the tail is still
	// checked as the refinement, a literal against the predicate at
	// compile time and a construction at run time.
	{name: "place/refinement_in_a_base_place", inlined: []string{"h_slot", "h_made"}, source: `
Slot: type = u16 where value < u16(8)

h_slot: (): Slot = 5

h_made: (v: u16): Slot = Slot(v)

pub cell: (b: u8): u16 {
  n: u16 = h_slot()
  m: u16 = 0
  m = h_made(u16(b) % 8)
  n + m
}

law: theorem (b: u8) { cell(b) == 5 + u16(b) % 8 }

main: (): i32 = cell(205) == 10 ? 7 | 1
`},
	// An early return and the rest of the body are both the function's
	// value.
	{name: "place/early_return", inlined: []string{"h_wide", "h_sum"}, source: `
h_wide: (v: u8): u32 = v

h_sum: (): u8 = 200 + 100

pub cell: (b: u8): u64 {
  b == 0 ? { return h_sum() }
  n := h_wide(b)
  n + n
}

law: theorem (b: u8) { cell(b) == (b == 0 ? u64(44) | (u64(b) + u64(b))) }

main: (): i32 = (cell(0) == 44 && cell(200) == 400) ? 7 | 1
`},
	// Operands of arithmetic that wraps or traps in the narrower width,
	// of a shift and of a comparison.
	{name: "place/operands", inlined: []string{"h_wide"}, source: `
h_wide: (v: u8): u32 = v

pub cell: (b: u8): u32 {
  sum := h_wide(b) + h_wide(b)
  product := h_wide(b) * h_wide(b)
  one: u32 = 1
  shifted := one << h_wide(b)
  small: Bool = h_wide(b) < 300
  small ? sum + product + shifted | 0
}

law: theorem (b: u8) { b >= 32 || cell(b) == u32(b) + u32(b) + u32(b) * u32(b) + (u32(1) << u32(b)) }

main: (): i32 = cell(20) == 1049016 ? 7 | 1
`},
	{name: "place/argument_of_a_call", inlined: []string{"h_wide", "h_sum"}, source: `
h_wide: (v: u8): u32 = v

h_sum: (): u8 = 200 + 100

pub add64: (a: u64, c: u64): u64 = a + c

pub cell: (b: u8): u64 = add64(h_wide(b), h_sum())

law: theorem (b: u8) { cell(b) == u64(b) + 44 }

main: (): i32 = cell(200) == 244 ? 7 | 1
`},
	{name: "place/index", inlined: []string{"h_index"}, source: `
h_index: (v: u8): u32 = v

pub cell: (b: u8): u8 {
  xs: [4]u8 = [10, 20, 30, 40]
  xs[h_index(b)]
}

law: theorem (b: u8) { b >= 4 || cell(b) == 10 * (b + 1) }

main: (): i32 = cell(2) == 30 ? 7 | 1
`},
	// Returned: as an expression body and as a block's last statement,
	// from a function of the result's type and of a wider one.
	{name: "place/returned_value", inlined: []string{"h_wide", "h_sum"}, source: `
h_wide: (v: u8): u32 = v

h_sum: (): u8 = 200 + 100

pub same: (b: u8): u32 = h_wide(b)

pub wider: (): u64 = h_sum()

pub block: (b: u8): u64 {
  h_wide(b)
}

pub cell: (b: u8): u64 = u64(same(b)) + wider() + block(b)

law: theorem (b: u8) { cell(b) == u64(b) + u64(b) + 44 }

main: (): i32 = cell(200) == 444 ? 7 | 1
`},
	// The arms of a conditional that is a function's value: each arm is
	// held to the function's result, the result's type or a wider one.
	{name: "place/arm_of_a_returned_conditional", inlined: []string{"h_wide", "h_sum"}, source: `
h_wide: (v: u8): u32 = v

h_sum: (): u8 = 200 + 100

pub same: (c: Bool, b: u8): u32 {
  c ?
    | true => h_wide(b)
    | false => 300
}

pub wider: (c: Bool): u64 {
  c ?
    | true => h_sum()
    | false => 0
}

pub blocks: (c: Bool, b: u8): u64 {
  c ?
    | true => {
      n := h_wide(b)
      n + n
    }
    | false => {
      h_sum()
    }
}

pub cell: (b: u8): u64 = u64(same(true, b)) + u64(same(false, b)) + wider(true) + blocks(true, b) + blocks(false, b)

law: theorem (b: u8) { cell(b) == u64(b) * 3 + 388 }

main: (): i32 = cell(200) == 988 ? 7 | 1
`},
	// A scrutinee: 200 + 100 is 44 in the helper's u8 and matches the
	// pattern.
	{name: "place/scrutinee", inlined: []string{"h_sum", "h_wide"}, source: `
h_sum: (): u8 = 200 + 100

h_wide: (v: u8): u32 = v

pub cell: (b: u8): u32 {
  first: u32 = h_sum() ?
    | 44 => 1
    | _ => 0
  second: u32 = (h_wide(b) > 199) ?
    | true => 10
    | false => 20
  first + second
}

law: theorem (b: u8) { cell(b) == (b > 199 ? u32(11) | u32(21)) }

main: (): i32 = cell(200) == 11 ? 7 | 1
`},
	{name: "place/field_and_element", inlined: []string{"h_wide", "h_sum"}, source: `
Wide: type = struct { a: u64, b: u64 }

h_wide: (v: u8): u32 = v

h_sum: (): u8 = 200 + 100

pub cell: (b: u8): u64 {
  p: Wide = Wide { a: h_wide(b), b: h_sum() }
  xs: [2]u64 = [h_wide(b), h_sum()]
  p.a + p.b + xs[0] + xs[1]
}

law: theorem (b: u8) { cell(b) == u64(b) * 2 + 88 }

main: (): i32 = cell(200) == 488 ? 7 | 1
`},
	// A generic helper is no candidate: its calls stay calls at both
	// instances. Nothing is inlined into a generic function either: it
	// is a template, and only its instances are checked
	// (docs/spec/20-types.md section 11.2).
	{name: "place/generic", calls: []string{"h_same", "h_wide"}, source: `
h_same[T]: (v: T): T = v

h_wide: (v: u8): u32 = v

twice[T]: (x: T, b: u8): u32 {
  n := h_wide(b)
  n + n
}

pub cell: (b: u8): u32 {
  small := h_same[u8](b)
  large := h_same[u32](u32(b) + 300)
  u32(small) + large + twice[u8](small, b) + twice[u32](large, b)
}

law: theorem (b: u8) { cell(b) == u32(b) * 6 + 300 }

main: (): i32 = cell(200) == 1500 ? 7 | 1
`},
	// A statement, a discard and a binding of one helper that also
	// writes a global: the value is read only by the binding.
	{name: "place/statement_and_discard", inlined: []string{"h_next"}, source: `
count: u32 = 0

h_next: (v: u8): u32 {
  count = count + 1
  v
}

pub cell: (b: u8): u32 {
  h_next(b)
  _ = h_next(b)
  n := h_next(b)
  n + count
}

main: (): i32 = cell(200) == 203 ? 7 | 1
`},
	// Nothing moves out of a loop's condition; the body's assignment is
	// an ordinary one.
	{name: "place/loop", inlined: []string{"h_step"}, calls: []string{"h_wide"}, source: `
h_wide: (v: u8): u32 = v

h_step: (v: u32): u32 = v + 1

pub cell: (b: u8): u32 {
  i: u32 = 0
  n: u32 = 0
  while i < h_wide(b) {
    n = n + 2
    i = h_step(i)
  }
  n
}

law: theorem (b: u8) { cell(b) == u32(b) * 2 }

main: (): i32 = cell(200) == 400 ? 7 | 1
`},
	// A theorem is a Bool function, and its body is a place like another.
	{name: "place/theorem_body", inlined: []string{"h_either"}, source: `
h_either: (v: u8): Bool = v < 8 || v >= 8

pub cell: (b: u8): Bool = h_either(b)

law: theorem (b: u8) { h_either(b) }

main: (): i32 = cell(3) ? 7 | 1
`},

	// ---- The helper. ----

	// A block body with a local: the tail is the local, a u8.
	{name: "helper/block_body", inlined: []string{"h_next"}, source: `
h_next: (v: u8): u32 {
  bumped: u8 = v + 1
  bumped
}

pub cell: (b: u8): u32 {
  n := h_next(b)
  n + 256
}

law: theorem (b: u8) { cell(b) == u32(b + 1) + 256 }

main: (): i32 = cell(255) == 256 ? 7 | 1
`},
	// The sum wraps in the parameter's u8 and is then a u32.
	{name: "helper/arithmetic_body", inlined: []string{"h_inc"}, source: `
h_inc: (v: u8): u32 = v + 1

pub cell: (b: u8): u32 {
  n := h_inc(b)
  n + 256
}

law: theorem (b: u8) { cell(b) == u32(b + 1) + 256 }

main: (): i32 = cell(255) == 256 ? 7 | 1
`},
	// A conditional body: each arm is held to the declared result.
	{name: "helper/conditional_body", inlined: []string{"h_pick"}, source: `
h_pick: (c: Bool, v: u8): u32 = c ? v | 300

pub cell: (b: u8): u32 {
  n := h_pick(true, b)
  m := h_pick(false, b)
  n + n + m
}

law: theorem (b: u8) { cell(b) == u32(b) + u32(b) + 300 }

main: (): i32 = cell(200) == 700 ? 7 | 1
`},
	// A helper that calls a helper: the inner one is expanded into the
	// outer, whose result is wider, and the outer into the caller.
	{name: "helper/calls_a_helper", inlined: []string{"h_inner", "h_outer"}, source: `
h_inner: (v: u8): u32 = v

h_outer: (v: u8): u64 = h_inner(v)

pub cell: (b: u8): u64 {
  n := h_outer(b)
  n << 40
}

law: theorem (b: u8) { cell(b) == u64(b) << 40 }

main: (): i32 = cell(3) == 3298534883328 ? 7 | 1
`},
	// A method is no candidate, and a call written with a receiver stays
	// a call whatever it calls (docs/spec/10-syntax.md section 13).
	{name: "helper/method_and_receiver_call", calls: []string{"h_wide", "h_first"}, source: `
Shape: type = Circle: u8 | Square: u8

fn (s: Shape) side(): u32 = s ?
  | .Circle(r) => r
  | .Square(a) => a

Pair: type = struct { a: u8, b: u8 }

h_first: (p: Pair): u32 = p.a

h_wide: (v: u8): u32 = v

pub cell: (b: u8): u32 {
  s: Shape = Shape.Circle(b)
  p: Pair = Pair { a: b, b: b }
  k := s.side()
  n := p.h_first()
  m := b.h_wide()
  k + k + n + n + m + m
}

law: theorem (b: u8) { cell(b) == u32(b) * 6 }

main: (): i32 = cell(200) == 1200 ? 7 | 1
`},
}

// helperNames are the helpers a cell declares: the top-level functions
// named `h_...`.
var helperNames = regexp.MustCompile(`(?m)^h_[a-z0-9_]*`)

// notInlinable is the cell with every helper `pub`, which no rule of the
// pass takes (inliner.candidate): the same program with its calls left
// as calls.
func notInlinable(source string) string {
	return helperNames.ReplaceAllStringFunc(source, func(name string) string { return "pub " + name })
}

// runsOnTheNativeLane builds the program as `oak build --native` does and
// requires want as its exit status. The native backend lowers on AArch64
// only; elsewhere the lane is the C lane again and is not repeated.
func runsOnTheNativeLane(t *testing.T, source string, want int) {
	t.Helper()
	if runtime.GOARCH != "arm64" {
		return
	}
	if code, abnormal := runNativeLane(t, "boundary", source); abnormal || code != want {
		t.Fatalf("native exit = %d, abnormal %t, want %d\n%s", code, abnormal, want, source)
	}
}

// TestInlinedCallKeepsItsTypedBoundaries is the sweep. The cell names are
// the rows of the table in the pull request that fixed the pass; with
// OAK_INLINE_BOUNDARY_CELLS set to a directory the test also writes each
// cell there as a file, for the lanes a test of this package does not
// drive: `oak build --opt 0|1|2`, `oak run` and `oak prove`.
func TestInlinedCallKeepsItsTypedBoundaries(t *testing.T) {
	dump := os.Getenv("OAK_INLINE_BOUNDARY_CELLS")
	for _, cell := range boundaryCells {
		t.Run(cell.name, func(t *testing.T) {
			t.Parallel()
			if dump != "" {
				path := filepath.Join(dump, strings.ReplaceAll(cell.name, "/", "-")+".oak")
				if err := os.WriteFile(path, []byte(strings.TrimPrefix(cell.source, "\n")), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			// As written and inlined: one verdict, and the interpreter
			// computes the same from both trees.
			inlined := agreesOnEveryTree(t, cell.source, 7)
			for _, helper := range cell.inlined {
				if inlinedCalls(inlined, helper) == 0 {
					t.Errorf("%s was not inlined: the cell does not test what it names\n%s", helper, cell.source)
				}
			}
			for _, helper := range cell.calls {
				if n := inlinedCalls(inlined, helper); n != 0 {
					t.Errorf("%s was inlined %d time(s), and must stay a call\n%s", helper, n, cell.source)
				}
			}
			// The same program with the helpers left as calls.
			kept := notInlinable(cell.source)
			called := agreesOnEveryTree(t, kept, 7)
			for _, helper := range helperNames.FindAllString(cell.source, -1) {
				if n := inlinedCalls(called, helper); n != 0 {
					t.Fatalf("pub %s was inlined %d time(s): the comparison has no call left\n%s", helper, n, kept)
				}
			}
			runsOnTheCLane(t, cell.source, 7)
			runsOnTheCLane(t, kept, 7)
			runsOnTheNativeLane(t, cell.source, 7)
		})
	}
}

// A private helper of an imported package is inlined into that package's
// own functions, with the package's own type names: the binding takes the
// annotation `Box[u32]`, a type the importing package cannot name. The
// package's `pub` functions stay calls from outside.
func TestInlinedCallKeepsItsTypedBoundariesAcrossPackages(t *testing.T) {
	library := func(helper string) string {
		return `package lib

Box[T]: type = struct { a: T }

` + helper + `box: (v: u8): Box[u32] = Box { a: v }

` + helper + `wide: (v: u8): u32 = v

pub doubled: (b: u8): u32 {
  n := wide(b)
  p := box(b)
  n + n + p.a + p.a
}
`
	}
	const program = `package main

import("example.com/hello/lib")

main: (): i32 = {
  b: u8 = 200
  m := lib.doubled(b)
  m == 800 ? 7 | 1
}
`
	for _, variant := range []struct{ name, helper string }{{"inlined", ""}, {"calls", "pub "}} {
		t.Run(variant.name, func(t *testing.T) {
			root := writeModule(t, map[string]string{"oak.mod": helloManifest, "lib/lib.oak": library(variant.helper), "main.oak": program})
			if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); abnormal || code != 7 {
				t.Fatalf("exit = %d, abnormal %t, want 7", code, abnormal)
			}
		})
	}
}

// The native lane has an inliner of its own (nativegen/inline.go): it
// expands helpers that take or return a record and helpers over the
// processor's instructions, after the program is checked, and the source
// pass takes neither when they are `pub`. A parameter there is bound to a
// name of another width without a conversion written, and the body's
// operations take their widths from the types the checker recorded for
// the helper, so both boundaries hold; these programs keep it so. Each is
// compared with the C lane, where the helper is a C function, and for
// each that the backend lowers the test requires that main holds no call:
// the helper was expanded, and by this inliner, since the source pass
// leaves a `pub` function alone.
func TestNativeInlinerKeepsTheCallsTypes(t *testing.T) {
	for _, test := range []struct {
		name, source string
		// stays: main is left to the C backend, with the helper's call.
		stays bool
	}{
		// A narrower signed local stands for an i64 parameter.
		{name: "signed_argument", source: `
Pair: type = struct { a: i64, b: i64 }

pub total: (p: Pair, k: i64): i64 = p.a + k

main: (): i32 {
  p: Pair = Pair { a: 1000, b: 2 }
  s: i8 = -100
  n: i64 = total(p, s)
  n == 900 ? 7 | 1
}
`},
		// A narrower unsigned local is multiplied as the parameter's u32.
		{name: "unsigned_argument", source: `
Pair: type = struct { a: u32, b: u32 }

pub scaled: (p: Pair, k: u32): u32 = k * k + p.a

main: (): i32 {
  p: Pair = Pair { a: 1, b: 2 }
  s: u8 = 200
  n: u32 = scaled(p, s)
  n == 40001 ? 7 | 1
}
`},
		// An i8 field is the helper's i64 result.
		{name: "signed_result", source: `
Pair: type = struct { a: i8, b: i8 }

pub first: (p: Pair): i64 = p.a

main: (): i32 {
  p: Pair = Pair { a: -100, b: 2 }
  n: i64 = first(p)
  m: i64 = n + n + n
  m == -300 ? 7 | 1
}
`},
		// A record built from a narrower argument, bound without a type.
		{name: "record_result", stays: true, source: `
Pair: type = struct { a: u32, b: u32 }

pub pair: (v: u8): Pair = Pair { a: v, b: v }

main: (): i32 {
  b: u8 = 200
  p := pair(b)
  m := p.a + p.b
  m == 400 ? 7 | 1
}
`},
		// A literal body in the helper's width, and a local of the body
		// declared without a type.
		{name: "literal_and_inferred_local", source: `
Pair: type = struct { a: u8, b: u8 }

pub wrapped: (p: Pair, k: u32): u32 {
  folded := p.a + 200
  twice := k + k
  u32(folded) + twice
}

main: (): i32 {
  p: Pair = Pair { a: 100, b: 2 }
  s: u8 = 200
  n: u32 = wrapped(p, s)
  n == 444 ? 7 | 1
}
`},
		// The call's result bound without a type. The verifier does not
		// type such a local from the source alone, so main is not a unit
		// it can read, and a function whose own body it does not type is
		// left to the C backend (docs/spec/94-assembler.md section 9, "A
		// body the verifier does not type"): the native inliner is not
		// reached for it, and the C backend's call has the value. The
		// rows above bind the result with its type, so that main is still
		// the lane's and the expanded call's types are still read.
		{name: "result_bound_without_a_type", stays: true, source: `
Pair: type = struct { a: i64, b: i64 }

pub total: (p: Pair, k: i64): i64 = p.a + k

main: (): i32 {
  p: Pair = Pair { a: 1000, b: 2 }
  s: i8 = -100
  n := total(p, s)
  n == 900 ? 7 | 1
}
`},
	} {
		t.Run(test.name, func(t *testing.T) {
			if got := interpretChecked(t, test.source); got != 7 {
				t.Fatalf("interpreter = %d, want 7", got)
			}
			runsOnTheCLane(t, test.source, 7)
			runsOnTheNativeLane(t, test.source, 7)
			model, err := nativeShapeModel("native_inline.oak", test.source)
			if err != nil {
				t.Fatal(err)
			}
			var lowered *asm.Function
			for _, fn := range model.AsmFunctions {
				if fn.Name == "main" {
					lowered = fn
				}
			}
			if test.stays {
				if lowered != nil {
					t.Fatal("main is lowered natively now: say what its body holds")
				}
				return
			}
			if lowered == nil {
				t.Fatalf("main was not lowered natively: %s", model.NativeFallbacks["main"])
			}
			for _, item := range lowered.Items {
				if instruction, isInstruction := item.(asm.Instruction); isInstruction && instruction.Mnemonic == "bl" {
					t.Errorf("main calls %v: the helper was not expanded, and the test does not reach the native inliner", instruction.Operands)
				}
			}
		})
	}
}

// boundaryProgram is checked the way the compilation checks an expanded
// program: parsed, inlined with every call allowed, and typed by a checker
// that watches the seams. tamper changes the expanded tree before it is
// typed.
func boundaryProgram(t *testing.T, source string, tamper func(*ast.Program)) (*typechecker.TypeChecker, []inlineSeam) {
	t.Helper()
	tree, err := New().WithSource("seam.oak", source).Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	_, seams := inlineHelpers(tree.Root, nil, func(*ast.InvocationExpression, string) bool { return true }, nil)
	if len(seams) == 0 {
		t.Fatalf("nothing was inlined\n%s", source)
	}
	if tamper != nil {
		tamper(tree.Root)
	}
	tc := typechecker.NewWithPlatformSizes(object.NewEnvironment(), 64, 64)
	watchInlineSeams(tc, seams)
	tc.CheckProgram(tree.Root)
	return tc, seams
}

// The guard (inlineSeamFailures) reads the checker's own types of the
// expanded program, so it does not depend on the pass having applied its
// rule: here the tree the pass made is changed back to what the pass made
// before, one boundary at a time, and each change is reported. Nothing is
// reported for the tree as the pass leaves it.
func TestInlineSeamGuardReportsALostBoundary(t *testing.T) {
	const program = `
wide: (v: u8): u32 = v

sum: (): u8 = 200 + 100

twice: (v: u32): u32 = v + v

inferred: (b: u8): u32 {
  n := wide(b)
  n + n
}

assigned: (): u64 {
  k: u64 = 0
  k = sum()
  k
}

returned: (): u64 = sum()

argument: (b: u8): u32 = twice(b + b)

main: (): i32 = 0
`
	tc, seams := boundaryProgram(t, program, nil)
	if failures := inlineSeamFailures(tc, seams); len(failures) != 0 {
		t.Fatalf("the pass's own tree fails its guard:\n%s", strings.Join(failures, "\n"))
	}
	if len(tc.Diagnostics()) != 0 {
		t.Fatalf("the expanded program is not accepted: %v", tc.Diagnostics())
	}

	// declarations returns the declarations of a function's body, by name.
	declarations := func(program *ast.Program, function string) map[string]*ast.VariableDeclaration {
		found := map[string]*ast.VariableDeclaration{}
		walkSyntax(reflect.ValueOf(functionNamed(t, program, function).Body), func(node any) bool {
			if declaration, isDeclaration := node.(*ast.VariableDeclaration); isDeclaration && declaration.Name != nil {
				found[declaration.Name.Value] = declaration
			}
			return true
		})
		return found
	}
	for _, test := range []struct {
		name   string
		tamper func(*ast.Program)
		want   string
	}{
		// `n := wide(b)` as `n := b`: the binding is the argument's u8.
		{"the annotation of an inferred binding", func(program *ast.Program) {
			declarations(program, "inferred")["n"].Type = nil
		}, "wide inlined into inferred at 9:12: the value is checked against no type, not the declared result u32"},
		// `k = sum()` as `k = 200 + 100`: the sum is folded in the u64 of k.
		{"the temporary of a wider assignment", func(program *ast.Program) {
			body := functionNamed(t, program, "assigned").Body.(*ast.BlockExpression).Block
			for i, statement := range body.Statements {
				if temporary, isDeclaration := statement.(*ast.VariableDeclaration); isDeclaration && strings.HasPrefix(temporary.Name.Value, "__inl") {
					body.Statements[i+1].(*ast.AssignmentStatement).Value = temporary.Value
					body.Statements = append(body.Statements[:i], body.Statements[i+1:]...)
					return
				}
			}
			t.Fatal("the assignment has no result temporary")
		}, "sum inlined into assigned at 15:10: the value is checked against u64, not the declared result u8"},
		// `returned: (): u64 = sum()` as `= 200 + 100`.
		{"the temporary of a wider result", func(program *ast.Program) {
			body := functionNamed(t, program, "returned").Body.(*ast.BlockExpression).Block
			temporary := body.Statements[0].(*ast.VariableDeclaration)
			body.Statements = []ast.Statement{&ast.ExpressionStatement{Token: temporary.Token, Expression: temporary.Value}}
		}, "sum inlined into returned at 19:24: the value is checked against u64, not the declared result u8"},
		// `twice(b + b)` with the u8 sum where the u32 parameter stood.
		{"the temporary of an argument", func(program *ast.Program) {
			for _, declaration := range declarations(program, "argument") {
				declaration.Type = &ast.Identifier{Token: declaration.Token, Value: "u8"}
			}
		}, "twice inlined into argument at 21:31: the argument is checked against u8, not the declared type of parameter v u32"},
	} {
		t.Run(test.name, func(t *testing.T) {
			tc, seams := boundaryProgram(t, program, test.tamper)
			failures := inlineSeamFailures(tc, seams)
			if len(failures) != 1 || failures[0] != test.want {
				t.Fatalf("failures = %q, want %q", failures, test.want)
			}
			// The compilation stops on it, as an internal error.
			defer func() {
				if recovered := recover(); recovered == nil || !strings.Contains(recovered.(string), test.want) {
					t.Fatalf("checkInlineSeams: recovered %v, want a panic naming the boundary", recovered)
				}
			}()
			checkInlineSeams(tc, seams)
		})
	}
}

// A name that stands for a parameter must have the parameter's type where
// it stands (#908 closed the case of a name another scope declares with
// another type). The guard reports a name the pass would substitute
// wrongly: here the rule that stops it is taken away by handing the pass a
// scope that types every name as the parameter is typed.
func TestInlineSeamGuardReportsAMistypedName(t *testing.T) {
	const program = `
double: (v: u64): u64 = v + v

caller: (): u64 {
  y: u32 = 4294967295
  double(y)
}

main: (): i32 = 0
`
	tree, err := New().WithSource("seam.oak", program).Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	in := &inliner{
		allows:    func(*ast.InvocationExpression, string) bool { return true },
		functions: map[string]*ast.FunctionStatement{}, candidates: map[string]*inlineCandidate{}, transitions: map[string]bool{},
		applied: map[inlineEdge]int{}, refinements: map[string]bool{}, globalTypes: map[string]ast.Expression{},
	}
	double, caller := functionNamed(t, tree.Root, "double"), functionNamed(t, tree.Root, "caller")
	in.functions["double"], in.caller = double, "caller"
	in.candidates["double"] = in.candidate(double)
	if in.candidates["double"] == nil {
		t.Fatal("double is no candidate")
	}
	scope := collectCallerScope(caller, true)
	scope.types["y"] = double.Parameters[0].Type // the mistake: y is a u32
	in.inlineBlock(caller.Body.(*ast.BlockExpression).Block, scope, resultUse(caller))
	tc := typechecker.NewWithPlatformSizes(object.NewEnvironment(), 64, 64)
	watchInlineSeams(tc, in.seams)
	tc.CheckProgram(tree.Root)
	if len(tc.Diagnostics()) != 0 {
		t.Fatalf("the mistaken tree is not even accepted, so the guard is not what stops it: %v", tc.Diagnostics())
	}
	failures := inlineSeamFailures(tc, in.seams)
	const want = "double inlined into caller at 6:9: y stands for the parameter and has type u32, not the declared type of parameter v u64"
	if len(failures) != 2 || failures[0] != want || failures[1] != want {
		t.Fatalf("failures = %q, want two of %q (one for each use of v)", failures, want)
	}
}
