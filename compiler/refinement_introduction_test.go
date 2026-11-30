package compiler

import (
	"errors"
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/typechecker"
)

// A refined value enters only through a check (docs/spec/20-types.md
// section 12). A literal where a refinement is expected is decided against
// the predicate at compile time, an operator yields its operands' base, and
// an argument is an assignment to its parameter. Before these rules each
// program was accepted with a value outside its refinement; the first four
// read or wrote past an eight-element table through an unchecked index.
func TestScalarRefinementIntroductionRejected(t *testing.T) {
	const slot = "Slot: type = u16 where value < u16(8)\n"
	const pos = "Pos: type = u8 where value > u8(0)\n"
	const table = "P: type = struct { table: [8]u8, secret: [8]u8 }\n"
	const fill = "  p: P = P { table: [0, 0, 0, 0, 0, 0, 0, 0], secret: [61, 62, 63, 64, 65, 66, 67, 68] }\n"
	for _, tc := range []struct {
		name, source, code, message string
		line, column                int
	}{
		// The review's programs, named after their probes.
		{"rf_literal", slot + table + "main: (): i32 = {\n" + fill + "  s: Slot = 14\n  i32(p.table[s])\n}",
			typechecker.CodeRefinementLiteral, "literal 14 is outside the refinement Slot", 5, 13},
		{"rf_write", slot + table + "main: (): i32 = {\n  p: P\n  s: Slot = 15\n  p.table[s] = 99\n  i32(p.secret[7])\n}",
			typechecker.CodeRefinementLiteral, "literal 15 is outside the refinement Slot", 5, 13},
		{"rf_param_literal", slot + table + "at: (p: P, s: Slot): u8 = p.table[s]\nmain: (): i32 = {\n" + fill + "  i32(at(p, 13))\n}",
			typechecker.CodeRefinementLiteral, "literal 13 is outside the refinement Slot", 6, 13},
		{"rf_arith", slot + table + "main: (): i32 = {\n" + fill + "  s: Slot = Slot(7)\n  t: Slot = s + s\n  i32(p.table[t])\n}",
			typechecker.CodeTypeMismatch, "variable t: expected type Slot, got u16", 6, 3},
		{"f06_arith_drops", slot + "main: (): i32 = { s: Slot = Slot(7); t: Slot = s + s; 0 }",
			typechecker.CodeTypeMismatch, "variable t: expected type Slot, got u16", 2, 38},
		{"f08_field_literal", pos + "R: type = struct { p: Pos }\nmain: (): i32 = { r: R = R { p: 0 }; i32(r.p) }",
			typechecker.CodeRefinementLiteral, "literal 0 is outside the refinement Pos", 3, 33},
		{"f17_index_assign_refined", pos + "main: (): i32 = { xs: [2]Pos = [Pos(1), Pos(2)]; xs[0] = 0; i32(xs[0]) }",
			typechecker.CodeRefinementLiteral, "literal 0 is outside the refinement Pos", 2, 58},
		{"f20_array_literal_refined", pos + "main: (): i32 = { xs: [2]Pos = [0, 0]; i32(xs[0]) }",
			typechecker.CodeRefinementLiteral, "literal 0 is outside the refinement Pos", 2, 33},
		// A base value passed to an explicit refinement instance. The
		// checker already refuses these, because a refinement is a type
		// argument distinct from its base (section 11.2); no test held it.
		{"f18_generic_identity", slot + "identity[T]: (value: T): T = value\nmain: (): i32 = { x: u16 = 200; s := identity[Slot](x); 0 }",
			typechecker.CodeTypeMismatch, "argument 1: expected Slot, got u16", 3, 53},
		{"rf_identity", slot + "identity[T]: (value: T): T = value\n" + table + "main: (): i32 = {\n" + fill + "  x: u16 = 14\n  s := identity[Slot](x)\n  i32(p.table[s])\n}",
			typechecker.CodeTypeMismatch, "argument 1: expected Slot, got u16", 7, 23},

		// The other positions a literal can stand in.
		{"assigned literal", slot + "main: (): i32 = { s: Slot = Slot(3); s = 14; i32(s) }",
			typechecker.CodeRefinementLiteral, "literal 14 is outside the refinement Slot", 2, 42},
		{"global initializer", slot + "G: Slot = 14\nmain: (): i32 = i32(G)",
			typechecker.CodeRefinementLiteral, "literal 14 is outside the refinement Slot", 2, 11},
		{"returned literal", slot + "f: (): Slot = 14\nmain: (): i32 = i32(f())",
			typechecker.CodeRefinementLiteral, "literal 14 is outside the refinement Slot", 2, 15},
		{"sum payload", slot + "Box: type = Some: Slot | Empty\nmain: (): i32 = { b: Box = Box.Some(14); b ? | .Some(v) => i32(v) | .Empty => 0 }",
			typechecker.CodeRefinementLiteral, "literal 14 is outside the refinement Slot", 3, 37},
		{"conditional arm", slot + "main: (): i32 = { c: Bool = true; t: Slot = c ? 14 | 3; i32(t) }",
			typechecker.CodeRefinementLiteral, "literal 14 is outside the refinement Slot", 2, 49},
		{"variadic argument", slot + "count: (xs: ...Slot): u32 = u32(len(xs))\nmain: (): i32 = i32_bits_u32(count(1, 14))",
			typechecker.CodeRefinementLiteral, "literal 14 is outside the refinement Slot", 3, 39},
		{"negated literal", "Rise: type = i16 where value >= i16(0)\nmain: (): i32 = { t: Rise = -5; i32(t) }",
			typechecker.CodeRefinementLiteral, "literal -5 is outside the refinement Rise", 2, 29},
		{"application bound", "IrqId[N: u32]: type = u16 where value < N\nmain: (): i32 = { i: IrqId[4] = 4; i32(i) }",
			typechecker.CodeRefinementLiteral, "literal 4 is outside the refinement IrqId[4]", 2, 33},
		// The discharge does not evaluate 128-bit arithmetic, so the
		// predicate is undecided and the literal is refused, not assumed.
		{"undecided predicate", "Big: type = u128 where value * u128(2) < u128(100)\nmain: (): i32 = { b: Big = 5; i32_bits_u32(u32_trunc_u128(b)) }",
			typechecker.CodeRefinementLiteral, "literal 5 is not proven inside the refinement Big", 2, 28},

		// Every operator yields the base, whatever its operands carry.
		{"bitwise or", slot + "main: (): i32 = { s: Slot = Slot(7); t: Slot = s | u16(8); i32(t) }",
			typechecker.CodeTypeMismatch, "variable t: expected type Slot, got u16", 2, 38},
		{"shift", slot + "main: (): i32 = { s: Slot = Slot(7); t: Slot = s << 1; i32(t) }",
			typechecker.CodeTypeMismatch, "variable t: expected type Slot, got u16", 2, 38},
		{"complement", slot + "main: (): i32 = { s: Slot = Slot(7); t: Slot = ^s; i32(t) }",
			typechecker.CodeTypeMismatch, "variable t: expected type Slot, got u16", 2, 38},
		{"negation", "Rise: type = i16 where value >= i16(0)\nmain: (): i32 = { s: Rise = Rise(7); t: Rise = -s; i32(t) }",
			typechecker.CodeTypeMismatch, "variable t: expected type Rise, got i16", 2, 38},
		{"remainder by a base value", slot + "main: (): i32 = { s: Slot = Slot(7); n: u16 = 300; t: Slot = s % n; i32(t) }",
			typechecker.CodeTypeMismatch, "variable t: expected type Slot, got u16", 2, 52},
		{"narrower base peer", slot + "main: (): i32 = { s: Slot = Slot(7); n: u8 = 200; t: Slot = s + n; i32(t) }",
			typechecker.CodeTypeMismatch, "variable t: expected type Slot, got u16", 2, 51},
		{"two refinements of one base", slot + "Wide: type = u16 where value < u16(100)\nmain: (): i32 = { s: Slot = Slot(7); w: Wide = Wide(90); t: Slot = s * w; i32(t) }",
			typechecker.CodeTypeMismatch, "variable t: expected type Slot, got u16", 3, 58},
		{"literal arithmetic", slot + "main: (): i32 = { t: Slot = 7 + 7; i32(t) }",
			typechecker.CodeTypeMismatch, "variable t: expected type Slot, got u16", 2, 19},
		{"returned sum", slot + "double: (s: Slot): Slot = s + s\nmain: (): i32 = i32(double(Slot(7)))",
			typechecker.CodeTypeMismatch, "function double: expected return type Slot, got u16", 2, 1},
		{"array literal of mixed elements", slot + "main: (): i32 = { s: Slot = Slot(3); n: u16 = 14; xs := [s, n]; t: Slot = xs[1]; i32(t) }",
			typechecker.CodeTypeMismatch, "variable t: expected type Slot, got u16", 2, 65},
		{"generic body", slot + "add[T]: (a: T, b: T): T = a + b\nmain: (): i32 = { s: Slot = Slot(7); t: Slot = add(s, s); i32(t) }",
			typechecker.CodeTypeMismatch, "function add[Slot]: expected return type Slot, got u16", 2, 1},
		// The assignment form has no stable code yet.
		{"loop counter", slot + "main: (): i32 {\n  i: Slot = 0\n  while i < 7 {\n    i = i + 1\n  }\n  i32(i)\n}",
			"", "variable i has type Slot, cannot assign u16", 5, 5},
	} {
		t.Run(tc.name, func(t *testing.T) {
			comp := New().WithSource("refinement_introduction.oak", tc.source)
			_, err := comp.Check().Get()
			var rejected *DiagnosticError
			if !errors.As(err, &rejected) {
				t.Fatalf("want a diagnostic rejection, got %v", err)
			}
			found := false
			for _, d := range rejected.Diagnostics {
				if d == nil || !strings.Contains(d.Message, tc.message) || (tc.code != "" && d.Code != tc.code) {
					continue
				}
				found = found || (d.Range.Start.Line+1 == tc.line && d.Range.Start.Character+1 == tc.column)
			}
			if !found {
				t.Fatalf("no %s %q at %d:%d among:\n%v", tc.code, tc.message, tc.line, tc.column, err)
			}
			// The build pipeline inlines helpers before it checks: it must
			// refuse the same program and emit nothing.
			if generated, err := comp.EmitC().Get(); err == nil || generated != "" {
				t.Fatalf("the build pipeline accepted the program: %v\n%s", err, generated)
			}
		})
	}
}

// A sum of refined values used directly as an index is an ordinary u16
// index: it keeps its bounds check, where it used to be emitted unchecked
// as a proven refined index and read secret[6]. 7 + 7 traps.
func TestScalarRefinementSumIndexIsChecked(t *testing.T) {
	const src = `
Slot: type = u16 where value < u16(8)
P: type = struct { table: [8]u8, secret: [8]u8 }
main: (): i32 = {
  p: P = P { table: [0, 0, 0, 0, 0, 0, 0, 0], secret: [61, 62, 63, 64, 65, 66, 67, 68] }
  s: Slot = Slot(7)
  i32(p.table[s + s])
}
`
	output, err := New().WithSource("refinement_sum_index.oak", src).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(output, "oak_0index( ") {
		t.Fatalf("the sum's index lost its bounds check:\n%s", output)
	}
	if code, abnormal := buildAndRun(t, "refinement_sum_index", src); !abnormal {
		t.Fatalf("exit %d, want the bounds trap", code)
	}
}

// A literal that satisfies the predicate is admitted in every position
// and is no construction: nothing is guarded and nothing is discharged.
func TestScalarRefinementLiteralsAdmitted(t *testing.T) {
	const src = `
Slot: type = u16 where value < u16(8)
Pos: type = u8 where value > u8(0)
Temp: type = i16 where value >= i16(-40) && value <= i16(125)
Big: type = u128 where value < u128(100)
IrqId[N: u32]: type = u16 where value < N
R: type = struct { p: Pos, s: Slot }
Box: type = Some: Slot | Empty
TABLE: [8]u8 = [8]u8{ 1, 2, 3, 4, 5, 6, 7, 8 }
G: Slot = 6
at: (s: Slot): u8 = TABLE[s]
low: (): Slot = 2
first: (i: IrqId[4]): u8 = TABLE[i]
main: (): i32 {
  s: Slot = 5
  r: R = R { p: 1, s: 3 }
  xs: [2]Pos = [1, 2]
  xs[0] = 2
  s = 7
  r.s = 4
  b: Box = Box.Some(1)
  t: Temp = -5
  wide: Big = 99
  c: Bool = true
  u: Slot = c ? 1 | 0
  i: IrqId[4] = 3
  payload: i32 = b ? | .Some(v) => i32(at(v)) | .Empty => 0
  // 8 + 5 + 7 + 3 + 2 + 2 + 4 + 2 + 5 - 5 + 9 = 42
  wide < u128(100) ? i32(at(s)) + i32(at(r.s)) + i32(at(G)) + i32(at(low())) + i32(xs[0]) + payload + i32(first(i)) + i32(at(u)) + i32(at(4)) + i32(t) + 9 | 1
}
`
	model, err := New().WithSource("refinement_literals.oak", src).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	if guarded, discharged := model.TypeChecker.RefinementConstructions(); guarded != 0 || discharged != 0 {
		t.Fatalf("literals recorded %d guarded and %d discharged constructions", guarded, discharged)
	}
	if got := interpretChecked(t, src); got != 42 {
		t.Fatalf("interpreted %d, want 42", got)
	}
	if got := buildAndReturn(t, "refinement_literals", src); got != 42 {
		t.Fatalf("compiled %d, want 42", got)
	}
}

// Each operator over refined operands has its operands' base as its checked
// type, so `Slot(7) + Slot(7)` is a u16. A literal peer is typed at the
// base, where it need not satisfy the predicate.
func TestScalarRefinementOperatorsYieldBase(t *testing.T) {
	const prelude = `
Slot: type = u16 where value < u16(8)
Wide: type = u16 where value < u16(100)
Rise: type = i16 where value >= i16(0)
`
	cases := []struct{ expression, want string }{
		{"Slot(7) + Slot(7)", "u16"},
		{"s + s", "u16"},
		{"s - w", "u16"},
		{"w * s", "u16"},
		{"w / s", "u16"},
		{"s % n", "u16"},
		{"n & s", "u16"},
		{"s | w", "u16"},
		{"s ^ n", "u16"},
		{"s << 1", "u16"},
		{"w >> s", "u16"},
		{"^s", "u16"},
		{"-r", "i16"},
		{"s + 9", "u16"},
		{"300 * s", "u16"},
		{"s + b", "u16"},
		{"x + s", "u32"},
	}
	var source strings.Builder
	source.WriteString(prelude)
	for i, tc := range cases {
		fmt.Fprintf(&source, "scalar_%d: (s: Slot, w: Wide, r: Rise, n: u16, b: u8, x: u32): %s = %s\n", i, tc.want, tc.expression)
	}
	model, err := New().WithSource("refinement_operators.oak", source.String()).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	bodies := scalarFunctionBodies(t, model.Tree.Root)
	for i, tc := range cases {
		typ, ok := model.TypeChecker.Env().CheckedExpressionType(bodies[fmt.Sprintf("scalar_%d", i)]).(*typechecker.PrimitiveType)
		if !ok || typ.Name != tc.want || typ.Refinement != "" {
			t.Errorf("%s: checked as %v, want %s", tc.expression, typ, tc.want)
		}
	}
}

// Refined operands compute, compare and flow to their base as before, and
// a result returns to the refinement through the construction.
func TestScalarRefinementOperatorsExecute(t *testing.T) {
	const src = `
Slot: type = u16 where value < u16(8)
Wide: type = u16 where value < u16(100)
Rise: type = i16 where value >= i16(-40)
TABLE: [8]u8 = [8]u8{ 1, 2, 3, 4, 5, 6, 7, 8 }
at: (s: Slot): u8 = TABLE[s]
plain: (n: u16): u16 = n
main: (): i32 {
  s: Slot = Slot(7)
  w: Wide = Wide(50)
  r: Rise = Rise(-5)
  b: u8 = 200
  c: Bool = true
  sum: u16 = Slot(7) + Slot(7)
  inferred := s + s
  either: u16 = c ? s | s + 1
  ok: Bool = s < 8 && s == 7 && s != w && 9 > s
  assert_eq(s + s, u16(14))
  i: Slot = 0
  steps: u16 = 0
  while i < 7 {
    steps = steps + u16(at(i))
    i = Slot(i + 1)
  }
  back: Slot = Slot((s + s) & 7)
  // 14 + 14 + 7 + 16 + 57 + 207 + 3 + 14 + 28 = 360, 65528 - 65528 = 0
  total: u16 = plain(sum) + plain(inferred) + either + (s + 9) + (s + w) + (s + b) + (s & 3) + (s << 1) + steps - 360 + (^s - 65528)
  // 0 + 5 + at(6) + 30 = 42
  ok ? i32(total) + i32(-r) + i32(at(back)) + 30 | 1
}
`
	if got := interpretChecked(t, src); got != 42 {
		t.Fatalf("interpreted %d, want 42", got)
	}
	if got := buildAndReturn(t, "refinement_operators", src); got != 42 {
		t.Fatalf("compiled %d, want 42", got)
	}
}
