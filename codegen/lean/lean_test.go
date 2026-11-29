package lean

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

func extract(t *testing.T, src string) (string, error) {
	t.Helper()
	p := parser.New(scanner.New(src))
	program := p.ParseProgram()
	if len(p.Errors()) != 0 {
		t.Fatalf("parse: %v", p.Errors())
	}
	tc := typechecker.New(object.NewEnvironment())
	tc.CheckProgram(program)
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatalf("typecheck: %v", errs)
	}
	return Emit(program, tc, "Test", nil)
}

// The translation's shape (docs/spec/95-extraction.md): fixed-width
// integers are Lean UInts, arrays are Arrays, a span parameter is returned
// with the result, a while loop is a fuel-indexed helper over the outer
// variables it reads and writes, a conditional rebinds what its arms assign.
func TestExtractionShape(t *testing.T) {
	src := `
Pair: type = struct { lo: u32, hi: u32 }
fill: (dst: [*]u8, n: u32): u32 {
  i: u32 = 0
  while i < n && i < len(dst) {
    dst[i] = u8_trunc_u32(i)
    i = i + u32(1)
  }
  i
}
classify: (v: []u8, at: u32): Pair {
  p: Pair = Pair { lo: u32(0), hi: u32(0) }
  v[at] < u8(128) ? { p.lo = u32(1) } | { p.hi = u32(1) }
  p
}
`
	_ = src
	// u8_trunc_u32 is a conversion outside the first subset; use a
	// widening instead so the program stays inside it.
	src = strings.Replace(src, "u8_trunc_u32(i)", "u8(7)", 1)
	out, err := extract(t, src)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"structure Pair where\n  lo : UInt32\n  hi : UInt32\n  deriving Repr, BEq, DecidableEq\ninstance : Inhabited Pair := ⟨{ lo := (0 : UInt32), hi := (0 : UInt32) }⟩",
		"def fill.loop1 (dst : Array UInt8) (n : UInt32) (i : UInt32) : Nat → Option (Array UInt8 × UInt32)",
		"  | 0 => none",
		"if ((decide (i < n)) && (decide (i < (dst.size.toUInt32)))) then do",
		"let dst := dst.setIfInBounds i.toNat (7 : UInt8)",
		"fill.loop1 dst n i fuel",
		"def fill (dst : Array UInt8) (n : UInt32) (fuel : Nat) : Option (UInt32 × Array UInt8) := do",
		"let (dst, i) ← fill.loop1 dst n i fuel",
		"pure (i, dst)",
		"def classify (v : Array UInt8) (at_ : UInt32) (fuel : Nat) : Option (Pair) := do",
		"let p ← (if (decide ((v.getD at_.toNat (0 : UInt8)) < (128 : UInt8))) then (do",
		"let p := { p with lo := (1 : UInt32) }",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("extraction lacks %q:\n%s", want, out)
		}
	}
	if strings.Contains(out, "sorry") {
		t.Fatalf("extraction contains sorry:\n%s", out)
	}
}

// Calls are hoisted before the statement that uses them and bound with the
// spans they write; callees precede callers whatever the source order.
func TestExtractionCallsAndOrder(t *testing.T) {
	src := `
main_check: (text: []u8): Bool {
  state: [2]u32
  kind: u32 = next(text, span(&state))
  kind == u32(1) && state[0] > u32(0)
}
next: (text: []u8, state: [*]u32): u32 {
  state[0] = state[0] + u32(1)
  state[0] < len(text) ? u32(1) | u32(0)
}
`
	out, err := extract(t, src)
	if err != nil {
		t.Fatal(err)
	}
	if strings.Index(out, "def next ") > strings.Index(out, "def main_check ") {
		t.Fatalf("callee must precede caller:\n%s", out)
	}
	for _, want := range []string{
		"let (r1, state) ← next text state fuel",
		"let kind : UInt32 := r1",
		"pure ((if (decide ((state.getD 0 (0 : UInt32)) < (text.size.toUInt32))) then (1 : UInt32) else (0 : UInt32)), state)",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("extraction lacks %q:\n%s", want, out)
		}
	}
}

// Everything outside the subset is an error, never an approximation.
// Integer-constant matches extract as equality chains, in value and in
// statement position, and the integer conversion rows as Lean's wrapping
// and clamping conversions (the ml subset: an op dispatch on constants,
// u64 index arithmetic narrowed to u32).
func TestExtractionIntegerMatchesAndConversions(t *testing.T) {
	src := `
apply: (op: u32, a: u64, b: u64): u64 {
  op ? {
    | 0 => a + b
    | 1 => a - b
    | _ => u64(0)
  }
}
narrow: (x: u64, y: i32): u32 {
  total: u32 = u32_trunc_u64(x)
  op: u32 = u32(2)
  op ? {
    | 0 => { total = total + u32(1) }
    | 2 => { total = total + u8_saturating_u32(total) }
    | _ => { total = u32(0) }
  }
  total + u32_bits_i32(y) + u32_bits_i32(i32(i8_saturating_i32(y)))
}
`
	out, err := extract(t, src)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"(if (op == (0 : UInt32)) then (a + b) else if (op == (1 : UInt32)) then (a - b) else (0 : UInt64))",
		"(x.toUInt32)",
		"let total ← (if (op == (0 : UInt32)) then (do",
		"else if (op == (2 : UInt32)) then (do",
		"(if total > (255 : UInt32) then (255 : UInt8) else total.toUInt8).toUInt32",
		"(y.toUInt32)",
		"(if y > (127 : Int32) then (127 : Int8) else if y < (-128 : Int32) then (-128 : Int8) else y.toInt8)",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
}

func TestExtractionFailsClosed(t *testing.T) {
	// Self-recursion is extracted with a fuel argument since
	// compiler/e2e_lean_recursion_test.go; only the shapes below stay
	// outside the subset.
	cases := map[string]struct{ src, want string }{
		"trunc":          {"f: (x: f32): f32 = trunc(x)", "no Lean carrier"},
		"min":            {"f: (x: f32, y: f32): f32 = min(x, y)", "no Lean carrier"},
		"f16 row":        {"f: (x: f32): u16 = u16_bits_f16(f16_round_f32(x))", "f32/f64 conversions only"},
		"mixed patterns": {"f: (n: u32): u32 = n ? | 0 => u32(1) | k => k", "outside the extracted subset"},
		"template call":  {"Kind: type = Word | Line\nf[T]: (k: T): T = k\ng: (k: Kind): Kind = f[Kind](k)\nh: (): u32 = u32(1)", ""},
	}
	for name, c := range cases {
		out, err := extract(t, c.src)
		if c.want == "" {
			if err != nil {
				t.Fatalf("%s: %v", name, err)
			}
			if !strings.Contains(out, "def f_Kind (k : Kind)") || strings.Contains(out, "def f (") {
				t.Fatalf("%s: instantiation must be extracted under its mangled name and the template never:\n%s", name, out)
			}
			continue
		}
		if err == nil || !strings.Contains(err.Error(), c.want) {
			t.Fatalf("%s: err = %v, want %q", name, err, c.want)
		}
	}
}

// Sum types extract as inductives (generic ones per recorded instantiation
// under the checker's mangled name), variant construction as constructor
// application, matches over variants as Lean matches in value and statement
// position, a value-position arm carrying statements or calls as a bound
// do-block, bitwise operators as their Lean spellings, and a checked
// conversion as the Result it builds.
func TestExtractionSumTypes(t *testing.T) {
	src := `
Option[T]: type = Some: T | None
Result[T, E]: type = Ok: T | Err: E
Overflow: type = | Overflow
Fault: type = Short | Bad: u32
Item: type = struct { value: u64, next: u32 }
size: (value: u64): u32 {
  n: u32 = u32(1)
  rest: u64 = value >> u64(7)
  while rest != u64(0) {
    rest = rest >> u64(7)
    n = n + u32(1)
  }
  n
}
encode: (dst: [*]u8, value: u64): Result[u32, Fault] {
  n: u32 = size(value)
  n > len(dst) ? { .Err(.Bad(n)) } | {
    dst[0] = u8_trunc_u64(value & u64(127)) | u8(128)
    .Ok(n)
  }
}
first: (src: []u8): Option[Item] = len(src) == u32(0) ? .None | .Some(Item { value: u64(src[0]), next: u32(1) })
value_of: (r: Result[u32, Fault]): u32 = r ? | .Ok(n) => n | .Err(.Bad(k)) => k | .Err(_) => u32(0)
count: (src: []u8): u32 {
  total: u32 = u32(0)
  first(src) ? | .Some(item) => { total = item.next ^ u32(3) } | .None => { total = u32(0) }
  total
}
narrow: (n: u32): Result[u8, Overflow] = u8_checked_u32(n)
`
	out, err := extract(t, src)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"inductive Fault where\n  | Short\n  | Bad (payload : UInt32)\n  deriving Repr, Inhabited, BEq, DecidableEq",
		"inductive Result_u32_Fault where\n  | Ok (payload : UInt32)\n  | Err (payload : Fault)",
		"inductive Option_Item where\n  | Some (payload : Item)\n  | None",
		"structure Item where\n  value : UInt64\n  next : UInt32\n  deriving Repr, BEq, DecidableEq\ninstance : Inhabited Item := ⟨{ value := (0 : UInt64), next := (0 : UInt32) }⟩",
		"def encode (dst : Array UInt8) (value : UInt64) (fuel : Nat) : Option (Result_u32_Fault × Array UInt8) := do",
		"let (r2, dst) ← (\n    if (decide (n > (dst.size.toUInt32))) then (do",
		"pure ((Result_u32_Fault.Err (Fault.Bad n)), dst))",
		"let dst := dst.setIfInBounds 0 (((value &&& (127 : UInt64)).toUInt8) ||| (128 : UInt8))",
		"pure ((Result_u32_Fault.Ok n), dst))",
		"let rest : UInt64 := (value >>> (7 : UInt64))",
		"(if ((src.size.toUInt32) == (0 : UInt32)) then Option_Item.None else (Option_Item.Some ({ value := ((src.getD 0 (0 : UInt8)).toUInt64), next := (1 : UInt32) } : Item)))",
		"(match r with | (.Ok n) => n | (.Err (.Bad k)) => k | (.Err _) => (0 : UInt32))",
		"let total ← (match r1 with\n    | (.Some item) => (do\n      let total := (item.next ^^^ (3 : UInt32))\n      pure total)\n    | .None => (do\n      let total := (0 : UInt32)\n      pure total))",
		"(if n > (255 : UInt32) then Result_u8_Overflow.Err Overflow.Overflow else Result_u8_Overflow.Ok n.toUInt8)",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("extraction lacks %q:\n%s", want, out)
		}
	}
	if strings.Contains(out, "inductive Option where") || strings.Contains(out, "inductive Result where") {
		t.Fatalf("templates must never be emitted:\n%s", out)
	}
}

// Top-level constants extract as definitions, array literals as Lean array
// literals, and a view of a constant table is the table's value; a
// writable span of a global fails closed.
func TestExtractionTablesAndGlobals(t *testing.T) {
	src := `
SYMBOLS: [4]u8 = [4]u8{ 48, 49, 50, 51 }
LIMIT: u32 = 3
digit: (n: u32, upper: Bool): u8 {
  table: []u8 = upper ? view(&SYMBOLS) | view(&SYMBOLS)
  n < LIMIT ? table[n] | SYMBOLS[0]
}
pair: (a: u32): [2]u32 = [2]u32{ a, a + u32(1) }
`
	out, err := extract(t, src)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"def SYMBOLS : Array UInt8 := (#[(48 : UInt8), (49 : UInt8), (50 : UInt8), (51 : UInt8)] : Array UInt8)",
		"def LIMIT : UInt32 := (3 : UInt32)",
		"let table : Array UInt8 := (if upper then SYMBOLS else SYMBOLS)",
		"pure (if (decide (n < LIMIT)) then (table.getD n.toNat (0 : UInt8)) else (SYMBOLS.getD 0 (0 : UInt8)))",
		"pure (#[a, (a + (1 : UInt32))] : Array UInt32)",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("extraction lacks %q:\n%s", want, out)
		}
	}
	if strings.Index(out, "def SYMBOLS") > strings.Index(out, "def digit") {
		t.Fatalf("constants must precede the functions that read them:\n%s", out)
	}
	// A writable span of a global hands it to a writer: the global is
	// package state (docs/spec/95-extraction.md section 3), a parameter of
	// the function and, written, a component of its result.
	out, err = extract(t, "TABLE: [2]u8 = [2]u8{ 1, 2 }\nzap: (): () { s: [*]u8 = span(&TABLE)\n  s[0] = u8(0) }")
	if err != nil {
		t.Fatalf("span of a global is package state: %v", err)
	}
	for _, want := range []string{
		"def TABLE_init : Array UInt8 := (#[(1 : UInt8), (2 : UInt8)] : Array UInt8)",
		"def zap (TABLE : Array UInt8) (fuel : Nat) : Option (Unit × Array UInt8) := do",
		"let s : Array UInt8 := TABLE",
		"let TABLE := s",
		"pure ((), TABLE)",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("state through a span lacks %q:\n%s", want, out)
		}
	}
}

// subslice(v, start, n) is the window of n elements from start as
// Array.extract; Oak traps past the end, the extraction clamps
// (docs/spec/95-extraction.md section 3).
func TestExtractionSubslice(t *testing.T) {
	src := `
window_sum: (src: []u8, at: u32): u32 {
  win: []u8 = subslice(src, at, u32(4))
  total: u32 = 0
  i: u32 = 0
  while i < len(win) {
    total = total + u32(win[i])
    i = i + u32(1)
  }
  total
}
`
	out, err := extract(t, src)
	if err != nil {
		t.Fatal(err)
	}
	want := "let win : Array UInt8 := (src.extract at_.toNat (at_.toNat + (4 : UInt32).toNat))"
	if !strings.Contains(out, want) {
		t.Fatalf("extraction lacks %q:\n%s", want, out)
	}
}

// A target constant (docs/spec/92-ffi.md section 2.11) is a value the
// target's C headers define, unknown to Oak: it extracts as an opaque
// constant of its c.* scalar type, so a theorem about code that reads it
// holds for every value (95-extraction.md section 3).
func TestExtractionTargetConstant(t *testing.T) {
	src := `
CLOCK_MONOTONIC: c.Int = c.const("CLOCK_MONOTONIC", "<time.h>")
BUFFER_BYTES: c.Size = c.const("BUFSIZ", "<stdio.h>")
clock_id: (): c.Int = CLOCK_MONOTONIC
`
	out, err := extract(t, src)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"opaque CLOCK_MONOTONIC : Int32",
		"def clock_id",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("extraction lacks %q:\n%s", want, out)
		}
	}
	if strings.Contains(out, "BUFSIZ") || strings.Contains(out, "time.h") {
		t.Fatalf("the C identifier or header leaked into the extraction:\n%s", out)
	}
}

// f32 and f64 extract onto Lean's Float32 and Float: literals exactly by bit
// pattern, the operators and comparisons as themselves, negation as the sign
// flip, the conversion rows of section 11.3.4 onto toFloat/toFloat32/ofBits/
// toBits/toUIntN, and the correctly rounded intrinsics Lean carries
// (docs/spec/95-extraction.md sections 2 and 3).
func TestExtractionFloats(t *testing.T) {
	src := `
dot: (a: []f32, b: []f32): f32 {
  acc: f32 = 0.0
  i: u32 = 0
  while i < len(a) && i < len(b) {
    acc = acc + a[i] * b[i]
    i = i + u32(1)
  }
  acc
}
mean_above: (xs: []f64, floor_value: f64): f64 {
  total: f64 = 0.0
  count: u32 = 0
  i: u32 = 0
  while i < len(xs) {
    xs[i] > floor_value ? {
      total = total + xs[i]
      count = count + u32(1)
    }
    i = i + u32(1)
  }
  count == u32(0) ? -1.0 | total / f64_round_u32(count)
}
rows: (x: f64, n: i32, bits: u64): u32 {
  narrow: f32 = f32_round_f64(x)
  wide: f64 = f64(narrow)
  back: u64 = u64_bits_f64(wide) ^ bits
  again: f64 = f64_bits_u64(back)
  fromInt: f32 = f32_round_i32(n)
  sat: u8 = u8_saturating_f64(again)
  tr: i32 = i32_trunc_f32(fromInt)
  u32(sat) + u32_bits_f32(sqrt(abs(-fromInt))) + u32_bits_i32(tr) + (is_nan(x) ? u32(1) | u32(0))
}
`
	out, err := extract(t, src)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"def dot (a : Array Float32) (b : Array Float32) (fuel : Nat) : Option (Float32)",
		"let acc : Float32 := (Float32.ofBits (0x00000000 : UInt32) /- 0.0 -/)",
		"let acc := (acc + ((a.getD i.toNat (Float32.ofBits 0)) * (b.getD i.toNat (Float32.ofBits 0))))",
		"if (decide ((xs.getD i.toNat (Float.ofBits 0)) > floor_value)) then",
		"then (-(Float.ofBits (0x3FF0000000000000 : UInt64) /- 1.0 -/)) else (total / (count.toFloat))",
		"let narrow : Float32 := (x.toFloat32)",
		"let wide : Float := (narrow.toFloat)",
		"let back : UInt64 := ((wide.toBits) ^^^ bits)",
		"let again : Float := (Float.ofBits back)",
		"let fromInt : Float32 := (n.toFloat32)",
		"let sat : UInt8 := (again.toUInt8)",
		"let tr : Int32 := (fromInt.toInt32)",
		"(Float32.sqrt (Float32.abs (-fromInt))).toBits",
		"(if (Float.isNaN x) then (1 : UInt32) else (0 : UInt32))",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("extraction lacks %q:\n%s", want, out)
		}
	}
}

// fma, copysign, and round_even go through the bit-exact carriers of
// Oak.FloatOps, and a module using them imports it.
func TestExtractionFloatOps(t *testing.T) {
	src := `
kernel: (a: f64, b: f64, c: f64): f64 = fma(a, b, -c)
fused64: (a: f64, b: f64, c: f64): f64 = fma(a, b, c)
fused32: (a: f32, b: f32, c: f32): f32 = fma(a, b, c)
mixed: (a: f32, b: f32, x: f64, y: f64): f64 = fma(f64(a + b), x, y)
sum64: (a: f64, b: f64): f64 = a + b
diff64: (a: f64, b: f64): f64 = a - b
product64: (a: f64, b: f64): f64 = a * b
quotient64: (a: f64, b: f64): f64 = a / b
separate64: (a: f64, b: f64, c: f64): f64 = a * b + c
mixed_arithmetic: (a: f32, b: f32, x: f64, y: f64): f64 = f64(a + b) * x + y
signed: (x: f32, y: f32): f32 = copysign(abs(x), y)
nearest: (x: f64): f64 = round_even(x)
`
	out, err := extract(t, src)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"import Oak.FloatOps",
		"(Oak.FloatOps.fma64 a b (-c))",
		"(Oak.FloatOps.fma64 a b c)",
		"(Oak.FloatOps.fma32 a b c)",
		"(Oak.FloatOps.fma64 ((a + b).toFloat) x y)",
		"(a + b)",
		"(a - b)",
		"(a * b)",
		"(a / b)",
		"((a * b) + c)",
		"((((a + b).toFloat) * x) + y)",
		"(Oak.FloatOps.copysign32 (Float32.abs x) y)",
		"(Oak.FloatOps.roundEven64 x)",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	plain, err := extract(t, "f: (x: f64): f64 = sqrt(x)")
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(plain, "import Oak.FloatOps") {
		t.Fatalf("a module without the three intrinsics must not import Oak.FloatOps:\n%s", plain)
	}
}

// The UTF-8 validity intrinsic decides Table 3-7 over the carrier through
// Oak.Utf8Exec.valid, imported only when used; a field store through an
// element of a span reads the element record, replaces the field, and
// stores it back at the same index.
func TestExtractionUtf8ValidAndElementFieldStore(t *testing.T) {
	src := `
Cursor: type = struct { next: u32, done: Bool }
advance: (cursor: [*]Cursor, src: []u8): Bool {
  ok: Bool = is_valid_utf8(src)
  cursor[0].next = cursor[0].next + u32(1)
  cursor[0].next >= len(src) ? { cursor[0].done = true }
  ok
}
`
	out, err := extract(t, src)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"import Oak.Utf8Exec",
		"(Oak.Utf8Exec.valid src)",
		"let cursor := cursor.setIfInBounds 0 { (cursor.getD 0 (default : Cursor)) with next :=",
		"let cursor := cursor.setIfInBounds 0 { (cursor.getD 0 (default : Cursor)) with done := true }",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
	plain := `
count: (src: []u8): u32 = len(src)
`
	out, err = extract(t, plain)
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(out, "Oak.Utf8Exec") {
		t.Fatalf("Utf8Exec imported without a use:\n%s", out)
	}
}

// Methods extract under the receiver type's name with the receiver first,
// and strings as their UTF-8 bytes: literals, `str_bytes`, and
// `str_from_utf8` under its validity guard (docs/spec/95-extraction.md
// section 4).
func TestExtractionMethodsAndStrings(t *testing.T) {
	out, err := extract(t, `
Handle: type = Live: u32 | Dead
fn (h: Handle) peek(): u32 = h ? | .Live(id) => id | .Dead => u32(0)
fn (h: Handle) merge(other: Handle): u32 = h.peek() + other.peek()
Handle_peek: (h: Handle): u32 = u32(7)
greet: (): string = "hi"
size: (s: string): u32 = len(str_bytes(s))
retag: (v: []u8): string = str_from_utf8(v)
total: (h: Handle, g: Handle): u32 = h.merge(g) + size(greet()) + Handle_peek(h)
`)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"def Handle.peek (h : Handle) (fuel : Nat) : Option (UInt32) := do",
		"def Handle.merge (h : Handle) (other : Handle) (fuel : Nat) : Option (UInt32) := do",
		"let r1 ← Handle.peek h fuel",
		"let r2 ← Handle.peek other fuel",
		"def Handle_peek (h : Handle) (fuel : Nat)",
		"pure (#[104, 105] : Array UInt8)",
		"def size (s : Array UInt8) (fuel : Nat) : Option (UInt32) := do",
		"pure (s.size.toUInt32)",
		"def retag (v : Array UInt8) (fuel : Nat) : Option (Array UInt8) := do",
		"let r1 : Array UInt8 := v",
		"let () ← (if Oak.Utf8Exec.valid r1 then pure () else none)",
		"let r1 ← Handle.merge h g fuel",
		"let r4 ← Handle_peek h fuel",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing %q in:\n%s", want, out)
		}
	}
}

// Calendar fields exercise range-preserving unsigned-to-signed constructors.
// Lean has no UInt8.toInt64 or UInt32.toInt64; zero extension must precede
// same-width reinterpretation, including when the source high bit is set.
func TestExtractionUnsignedSignedWidening(t *testing.T) {
	out, err := extract(t, `
 small: (x: u8): i16 = i16(x)
 medium: (x: u16): i32 = i32(x)
 wide: (x: u32): i64 = i64(x)
 calendar: (x: u8): i64 = i64(x)
 `)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"x.toUInt16.toInt16", "x.toUInt32.toInt32", "x.toUInt64.toInt64"} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing unsigned widening %q:\n%s", want, out)
		}
	}
}

func TestCheckedStringConstructionStaysInSelectedArm(t *testing.T) {
	out, err := extract(t, `pick: (take: Bool, xs: []u8): string = take ? str_from_utf8(xs) | "ok"`)
	if err != nil {
		t.Fatal(err)
	}
	branch, guard := strings.Index(out, "if take then (do"), strings.Index(out, "Oak.Utf8Exec.valid")
	if branch < 0 || guard < branch {
		t.Fatalf("UTF-8 validation escaped its arm:\n%s", out)
	}
}

// Left-to-right evaluation matters when one vector operand reads package
// state and evaluating the next operand updates it.
func TestExtractionByteVectorOperandOrder(t *testing.T) {
	out, err := extract(t, `
BYTE: u8 = 1
reset: (): simd.U8x16 {
  BYTE = u8(2)
  simd.splat_u8x16(BYTE)
}
changed: (): Bool =
  simd.any_u8x16(simd.eq_u8x16(simd.splat_u8x16(BYTE), reset()))
`)
	if err != nil {
		t.Fatal(err)
	}
	left := strings.Index(out, ":= (Oak.Simd.Bytes16.splat BYTE)\n")
	right := strings.Index(out, "← reset BYTE fuel")
	if left < 0 || right < left || strings.Count(out[right:], "Oak.Simd.Bytes16.splat BYTE") != 0 {
		t.Fatalf("left operand must capture BYTE before reset:\n%s", out)
	}

	_, err = extract(t, "f: (v: simd.U8x16): simd.U8x16 = simd.add_u8x16(v, v)")
	if err == nil || !strings.Contains(err.Error(), "simd.add_u8x16 is outside the extracted subset") {
		t.Fatalf("unmodeled vector operation: %v", err)
	}
}

// A cross-block shift has three operands. A call in its count can change the
// package state read by both vectors, and its failed bind must stay conditional.
func TestExtractionCheckedByteShift(t *testing.T) {
	out, err := extract(t, `
BYTE: u8 = 1
reset_amount: (): u32 { BYTE = u8(2)
  u32(17)
}
shift_if: (enabled: Bool): Bool =
  enabled && simd.any_u8x16(simd.prev_u8x16(simd.splat_u8x16(BYTE), simd.splat_u8x16(BYTE), reset_amount()))
right_if: (enabled: Bool, v: simd.U8x16, n: u32): Bool =
  enabled && simd.any_u8x16(simd.shr_u8x16(v, n))
`)
	if err != nil {
		t.Fatal(err)
	}
	start := strings.Index(out, "def shift_if")
	end := strings.Index(out, "def right_if")
	if start < 0 || end < start {
		t.Fatalf("missing shift functions:\n%s", out)
	}
	prev := out[start:end]
	branch := strings.Index(prev, "if enabled then (do")
	reset := strings.Index(prev, "← reset_amount BYTE fuel")
	shift := strings.Index(prev, "← (Oak.Simd.Bytes16.prev")
	if branch < 0 || reset <= branch || shift <= reset ||
		strings.Count(prev[branch:reset], ":= (Oak.Simd.Bytes16.splat BYTE)") != 2 {
		t.Fatalf("shift operands must capture BYTE before the count changes it:\n%s", prev)
	}
	right := out[end:]
	branch = strings.Index(right, "if enabled then (do")
	shift = strings.Index(right, "← (Oak.Simd.Bytes16.shr v n)")
	if branch < 0 || shift <= branch {
		t.Fatalf("a failed shift must only affect the selected arm:\n%s", right)
	}
}
