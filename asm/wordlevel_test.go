package asm

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

func checkWordLevelFixture(t *testing.T, source string) (map[string]*ast.FunctionStatement, Declarations) {
	t.Helper()
	p := parser.New(layout.New(scanner.New(source)))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("parse failed: %v\nsource:\n%s", errs, source)
	}
	tc := typechecker.New(object.NewEnvironment())
	tc.CheckProgram(program)
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatalf("typecheck failed: %v\nsource:\n%s", errs, source)
	}
	functions := map[string]*ast.FunctionStatement{}
	for _, stmt := range program.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Name != nil {
			functions[fn.Name.Value] = fn
		}
	}
	return functions, Declarations{CheckedTypes: tc.Env()}
}

func requireWordLevelProven(t *testing.T, source string, names ...string) {
	t.Helper()
	functions, decls := checkWordLevelFixture(t, source)
	for _, name := range names {
		t.Run(name, func(t *testing.T) {
			fn := functions[name]
			if fn == nil {
				t.Fatalf("missing theorem %q", name)
			}
			d, ok := WordLevelDecision(fn, functions, nil, decls)
			if !ok || d.Kind != DecisionProven {
				lowered, _ := lowerTheorem(fn, functions, nil, decls)
				simplified := simplifyLowered(lowered)
				full := DecideTheoremWith(fn, functions, nil, decls)
				t.Fatalf("WordLevelDecision(%s) = (%v, %v); full=%v (%s)\nclaim=%s\ntraps=%v", name, d, ok, full.Kind, full.Message, simplified.claim, simplified.traps)
			}
		})
	}
}

func requireRefutedNotWordLevel(t *testing.T, source string, expectTrap bool, names ...string) {
	t.Helper()
	functions, decls := checkWordLevelFixture(t, source)
	for _, name := range names {
		t.Run(name, func(t *testing.T) {
			fn := functions[name]
			if fn == nil {
				t.Fatalf("missing theorem %q", name)
			}
			if d, ok := WordLevelDecision(fn, functions, nil, decls); ok {
				t.Fatalf("SOUNDNESS VIOLATION: WordLevelDecision(%s) falsely decided (%s)", name, d.Message)
			}
			full := DecideTheoremWith(fn, functions, nil, decls)
			if full.Kind != DecisionRefuted {
				t.Fatalf("DecideTheoremWith(%s) = %v (%s), want DecisionRefuted", name, full.Kind, full.Message)
			}
			if expectTrap && !strings.Contains(full.Message, "traps") {
				t.Fatalf("DecideTheoremWith(%s) message = %q, want trap refutation", name, full.Message)
			}
		})
	}
}

func TestWordLevelDivisionAndRemainder(t *testing.T) {
	const src = `
u16_divmod: theorem (x: u16, y: u16) { y == u16(0) || (x / y) * y + (x % y) == x }
u32_divmod: theorem (x: u32, y: u32) { y == u32(0) || (x / y) * y + (x % y) == x }
u64_divmod: theorem (x: u64, y: u64) { y == u64(0) || (x / y) * y + (x % y) == x }
u64_divmod_ite: theorem (x: u64, y: u64) { y != u64(0) ? (x / y) * y + (x % y) == x | true }
u64_divmod_gt: theorem (x: u64, y: u64) { y > u64(0) ? (x / y) * y + (x % y) == x | true }
u64_divmod_expr: theorem (x: u64, y: u64) { y + u64(1) == u64(0) || (x / (y + u64(1))) * (y + u64(1)) + (x % (y + u64(1))) == x }

i16_divmod: theorem (x: i16, y: i16) { y == i16(0) || (x / y) * y + (x % y) == x }
i32_divmod: theorem (x: i32, y: i32) { y == i32(0) || (x / y) * y + (x % y) == x }
i64_divmod: theorem (x: i64, y: i64) { y == i64(0) || (x / y) * y + (x % y) == x }
i64_divmod_guarded_min: theorem (x: i64, y: i64) {
  y == i64(0) || (x == (i64(-9223372036854775807) - i64(1)) && y == i64(-1)) || (x / y) * y + (x % y) == x
}
i32_divmod_ite: theorem (x: i32, y: i32) { y != i32(0) ? (x / y) * y + (x % y) == x | true }

u16_div_le: theorem (x: u16, y: u16) { y == u16(0) || x / y <= x }
u32_div_le: theorem (x: u32, y: u32) { y == u32(0) || x / y <= x }
u64_div_le: theorem (x: u64, y: u64) { y == u64(0) || x / y <= x }
u64_div_ge: theorem (x: u64, y: u64) { y == u64(0) || x >= x / y }
u64_div_le_ite: theorem (x: u64, y: u64) { y != u64(0) ? x / y <= x | true }
u64_div_le_ge1: theorem (x: u64, y: u64) { y >= u64(1) ? x / y <= x && x % y < y | true }

u16_rem_lt: theorem (x: u16, y: u16) { y == u16(0) || x % y < y }
u32_rem_lt: theorem (x: u32, y: u32) { y == u32(0) || x % y < y }
u64_rem_lt: theorem (x: u64, y: u64) { y == u64(0) || x % y < y }
u64_rem_gt: theorem (x: u64, y: u64) { y == u64(0) || y > x % y }
u64_rem_lt_ite: theorem (x: u64, y: u64) { y != u64(0) ? x % y < y | true }
u64_rem_le_x: theorem (x: u64, y: u64) { y == u64(0) || x % y <= x }
u64_mul_div_le: theorem (x: u64, y: u64) { y == u64(0) || (x / y) * y <= x }
u64_const_div_mul: theorem (x: u64) { (x / u64(3)) * u64(3) <= x }
u64_const_rem: theorem (x: u64) { x % u64(7) < u64(7) }

u64_shr_le: theorem (x: u64, n: u64) { n >= u64(64) || (x >> n) <= x }
u64_shr_le_ite: theorem (x: u64, n: u64) { n < u64(64) ? (x >> n) <= x | true }

main: (): i32 = 0
`
	requireWordLevelProven(t, src,
		"u16_divmod", "u32_divmod", "u64_divmod", "u64_divmod_ite", "u64_divmod_gt", "u64_divmod_expr",
		"i16_divmod", "i32_divmod", "i64_divmod", "i64_divmod_guarded_min", "i32_divmod_ite",
		"u16_div_le", "u32_div_le", "u64_div_le", "u64_div_ge", "u64_div_le_ite", "u64_div_le_ge1",
		"u16_rem_lt", "u32_rem_lt", "u64_rem_lt", "u64_rem_gt", "u64_rem_lt_ite", "u64_rem_le_x",
		"u64_mul_div_le", "u64_const_div_mul", "u64_const_rem",
		"u64_shr_le", "u64_shr_le_ite",
	)
}

func TestWordLevelBitwiseAndRingIdentities(t *testing.T) {
	const src = `
xor_assoc: theorem (x: u64, y: u64, z: u64) { (x ^ y) ^ z == x ^ (y ^ z) }
and_assoc: theorem (x: u64, y: u64, z: u64) { (x & y) & z == x & (y & z) }
or_assoc: theorem (x: u64, y: u64, z: u64) { (x | y) | z == x | (y | z) }
xor_cancel: theorem (x: u64, y: u64) { (x ^ y) ^ y == x }
xor_chain_cancel: theorem (x: u64, y: u64, z: u64) { (x ^ y) ^ (y ^ z) == x ^ z }
xor_self: theorem (x: u64) { x ^ x == u64(0) }
xor_zero: theorem (x: u64) { x ^ u64(0) == x }
not_not: theorem (x: u64) { ^(^x) == x }
and_idem: theorem (x: u64) { x & x == x }
and_zero: theorem (x: u64) { x & u64(0) == u64(0) }
and_comp: theorem (x: u64) { x & (^x) == u64(0) }
or_idem: theorem (x: u64) { x | x == x }
or_zero: theorem (x: u64) { x | u64(0) == x }
or_comp: theorem (x: u64) { x | (^x) == ^u64(0) }
absorb_and_or: theorem (x: u64, y: u64) { x & (x | y) == x }
absorb_or_and: theorem (x: u64, y: u64) { x | (x & y) == x }
absorb_and_or_comm: theorem (x: u64, y: u64) { (y | x) & x == x }
poly_xor_cancel: theorem (x: u64, y: u64, z: u64) { ((x + y) ^ z) ^ (y + x) == z }
and_le_u64: theorem (x: u64, y: u64) { (x & y) <= x }
or_ge_u64: theorem (x: u64, y: u64) { x <= (x | y) }
diff_squares: theorem (x: u64, y: u64) { (x + y) * (x - y) == x * x - y * y }
main: (): i32 = 0
`
	requireWordLevelProven(t, src,
		"xor_assoc", "and_assoc", "or_assoc", "xor_cancel", "xor_chain_cancel",
		"xor_self", "xor_zero", "not_not",
		"and_idem", "and_zero", "and_comp",
		"or_idem", "or_zero", "or_comp",
		"absorb_and_or", "absorb_or_and", "absorb_and_or_comm",
		"poly_xor_cancel", "and_le_u64", "or_ge_u64", "diff_squares",
	)
}

func TestWordLevelEqualityHypotheses(t *testing.T) {
	const src = `
pin_u32_mul_ite: theorem (x: u32, y: u32) { x == u32(7) && y == u32(9) ? x * y == u32(63) | true }
pin_u32_div_or: theorem (x: u32, y: u32) { x != u32(7) || y != u32(9) || x / y == u32(0) }
pin_u32_rem_not: theorem (x: u32, y: u32) { !(x == u32(7) && y == u32(9)) || x % y == u32(7) }
pin_u64_mul: theorem (x: u64, y: u64) { x == u64(1000003) && y == u64(999983) ? x * y == u64(999985999949) | true }
pin_u64_div_rem: theorem (x: u64, y: u64) { x != u64(1000000007) || y != u64(97) || (x / y == u64(10309278) && x % y == u64(41)) }
pin_i32_div_rem: theorem (x: i32, y: i32) { x == i32(-7) && y == i32(2) ? x / y == i32(-3) && x % y == i32(-1) | true }
pin_i64_mul: theorem (x: i64, y: i64) { x != i64(-7) || y != i64(9) || x * y == i64(-63) }
pin_i64_min_div: theorem (x: i64, y: i64) {
  x == (i64(-9223372036854775807) - i64(1)) && y == i64(-1) ? x / y == x && x % y == i64(0) | true
}
pin_nested_ite: theorem (x: u64, y: u64) { x == u64(7) ? (y == u64(9) ? x * y == u64(63) | true) | true }
pin_neg_conj: theorem (x: u64, y: u64) { !(x == u64(7) && y == u64(9) && x * y != u64(63)) }
pin_chain: theorem (x: u64, y: u64) { x != u64(7) || y != x + u64(2) || x * y == u64(63) }
pin_shift: theorem (x: u64, n: u64) { x != u64(5) || n != u64(3) || (x << n) == u64(40) }
pin_param_eq: theorem (x: u64, y: u64) { x != y || x * x == y * y }
pin_param_eq_ite: theorem (x: u64, y: u64, z: u64) { x == y ? (x + z) * x == (y + z) * y | true }
pin_param_eq_div: theorem (x: u64, y: u64) { x != y || y == u64(0) || x / y == y / x }
pin_contradiction: theorem (x: u64, y: u64) { x != u64(7) || x != u64(8) || x * y == u64(0) }
main: (): i32 = 0
`
	requireWordLevelProven(t, src,
		"pin_u32_mul_ite", "pin_u32_div_or", "pin_u32_rem_not",
		"pin_u64_mul", "pin_u64_div_rem", "pin_i32_div_rem", "pin_i64_mul", "pin_i64_min_div",
		"pin_nested_ite", "pin_neg_conj", "pin_chain", "pin_shift",
		"pin_param_eq", "pin_param_eq_ite", "pin_param_eq_div", "pin_contradiction",
	)
}

func TestWordLevelSoundnessTraps(t *testing.T) {
	const src = `
unguarded_div_le: theorem (x: u64, y: u64) { x / y <= x }
unguarded_rem_lt: theorem (x: u64, y: u64) { x % y < y }
unguarded_u64_divmod: theorem (x: u64, y: u64) { (x / y) * y + (x % y) == x }
unguarded_i64_divmod: theorem (x: i64, y: i64) { (x / y) * y + (x % y) == x }
wrong_guard_div: theorem (x: u64, y: u64) { y == u64(1) || x / y <= x }
reversed_guard_div: theorem (x: u64, y: u64) { x / y <= x || y == u64(0) }
reversed_guard_divmod: theorem (x: u64, y: u64) { (x / y) * y + (x % y) == x || y == u64(0) }
trap_in_hyp_ite: theorem (x: u32, y: u32) { x / y == u32(0) && y == u32(9) ? true | true }
trap_in_hyp_or: theorem (x: u32, y: u32) { !(x / y == u32(0) && y == u32(9)) || true }
pin_div_zero_or: theorem (x: u32, y: u32) { x != u32(7) || y != u32(0) || x / y == u32(0) }
pin_rem_zero_ite: theorem (x: u64, y: u64) { x == u64(7) && y == u64(0) ? x % y == u64(0) | true }
pin_shift32_trap: theorem (x: u32, n: u32) { x != u32(7) || n != u32(32) || (x << n) == u32(0) }
pin_shift64_trap: theorem (x: u64, n: u64) { x != u64(7) || n != u64(64) || (x >> n) == u64(0) }
unguarded_shr: theorem (x: u64, n: u64) { (x >> n) <= x }
off_by_one_shr: theorem (x: u64, n: u64) { n > u64(64) || (x >> n) <= x }
off_by_one_shr_expr: theorem (x: u64, n: u64) { n > u64(63) ? true | (x >> (n + u64(1))) <= x }
main: (): i32 = 0
`
	requireRefutedNotWordLevel(t, src, true,
		"unguarded_div_le", "unguarded_rem_lt", "unguarded_u64_divmod", "unguarded_i64_divmod",
		"wrong_guard_div", "reversed_guard_div", "reversed_guard_divmod",
		"trap_in_hyp_ite", "trap_in_hyp_or",
		"pin_div_zero_or", "pin_rem_zero_ite", "pin_shift32_trap", "pin_shift64_trap",
		"unguarded_shr", "off_by_one_shr", "off_by_one_shr_expr",
	)
}

func TestWordLevelSoundnessFalseClaims(t *testing.T) {
	const src = `
false_pin_mul_or: theorem (x: u32, y: u32) { x != u32(7) || y != u32(9) || x * y == u32(64) }
false_pin_mul_ite: theorem (x: u32, y: u32) { x == u32(7) && y == u32(9) ? x * y == u32(64) | true }
false_pin_div_or: theorem (x: u64, y: u64) { x != u64(7) || y != u64(9) || x / y == u64(1) }
false_pin_div_ite: theorem (x: u64, y: u64) { x == u64(7) && y == u64(9) ? x / y == u64(1) | true }
false_pin_rem_or: theorem (x: u64, y: u64) { x != u64(7) || y != u64(9) || x % y == u64(6) }
false_pin_sdiv: theorem (x: i64, y: i64) { x != i64(-7) || y != i64(2) || x / y == i64(-4) }
false_param_eq: theorem (x: u64, y: u64) { x != y || x * y == x * x + u64(1) }
false_trunc_hyp: theorem (x: u64) { u32_trunc_u64(x) != u32(7) || x == u64(7) }
false_mask_hyp: theorem (x: u64) { (x & u64(1)) != u64(1) || x == u64(1) }
false_signed_div_le: theorem (x: i64, y: i64) { y == i64(0) || x / y <= x }
false_signed_rem_lt: theorem (x: i64, y: i64) { y == i64(0) || x % y < y }
false_strict_div_lt: theorem (x: u64, y: u64) { y == u64(0) || x / y < x }
false_strict_rem_lt_x: theorem (x: u64, y: u64) { y == u64(0) || x % y < x }
false_div_le_y: theorem (x: u64, y: u64) { y == u64(0) || x / y <= y }
false_u64_wrap: theorem (x: u64) { x + u64(1) > x }
false_i64_wrap: theorem (x: i64) { x + i64(1) > x }
false_widen_wrap: theorem (x: u32) { u64(x + u32(1)) == u64(x) + u64(1) }
false_and_xor: theorem (x: u64, y: u64) { x & (x ^ y) == x }
false_or_xor: theorem (x: u64, y: u64) { x | (x ^ y) == x }
false_bit_dist: theorem (x: u64, y: u64, z: u64) { (x & y) | z == x & (y | z) }
false_xor_or: theorem (x: u64, y: u64) { x ^ y == x | y }
false_xor_drop: theorem (x: u64, y: u64, z: u64) { (x ^ y) ^ z == x ^ y }
main: (): i32 = 0
`
	requireRefutedNotWordLevel(t, src, false,
		"false_pin_mul_or", "false_pin_mul_ite", "false_pin_div_or", "false_pin_div_ite",
		"false_pin_rem_or", "false_pin_sdiv", "false_param_eq",
		"false_trunc_hyp", "false_mask_hyp",
		"false_signed_div_le", "false_signed_rem_lt",
		"false_strict_div_lt", "false_strict_rem_lt_x", "false_div_le_y",
		"false_u64_wrap", "false_i64_wrap", "false_widen_wrap",
		"false_and_xor", "false_or_xor", "false_bit_dist", "false_xor_or", "false_xor_drop",
	)
}

func TestWordLevelPreservesSharedBooleanTerms(t *testing.T) {
	// Forty distinct OR nodes represent over a trillion paths. The last
	// disjunct also uses x negatively, so polarity matters for deduplication.
	x := paramTerm("x", 1)
	y := paramTerm("y", 1)
	root := binaryTerm("or", x, y)
	for range 40 {
		root = &term{kind: termBinary, op: "or", width: 1, left: root, right: root}
	}
	open := simplifyLowered(&loweredTheorem{claim: root})
	if open.claim != root {
		t.Fatal("an undecided OR rebuilt the input DAG despite having no simplifying facts")
	}
	both := binaryTerm("or", root, binaryTerm("xor", x, constTerm(1, 1)))
	closed := simplifyLowered(&loweredTheorem{claim: both})
	if closed.claim.kind != termConst || closed.claim.value != 1 {
		t.Fatal("the opposite-polarity occurrence of x must close the disjunction")
	}
}

func TestWordLevelLimitsSharedConditionalSpecialization(t *testing.T) {
	// Each conditional reaches the same child twice under different facts.
	// Its Boolean function still depends on x, so neither proof pass may
	// turn it into a tautology when it runs out of work.
	root := paramTerm("x", 1)
	for i := range 24 {
		guard := paramTerm(fmt.Sprintf("g%d", i), 1)
		negated := binaryTerm("xor", root, constTerm(1, 1))
		root = iteTerm(guard, negated, root)
	}
	work := hypothesisWork{remaining: hypothesisVisitLimit}
	work.propagateHypothesesBool(root, 32)
	if work.remaining >= 0 {
		t.Fatal("fixture did not exercise the speculative visit limit")
	}
	got := simplifyLowered(&loweredTheorem{claim: root})
	if got.claim != root {
		t.Fatal("an abandoned rewrite must return the exact original conditional DAG")
	}
}

func TestWordLevelSharedXorParity(t *testing.T) {
	x, y := paramTerm("x", 8), paramTerm("y", 8)
	// Overlapping branches must contribute at their full multiplicity:
	// ((x ^ y) ^ x) ^ ((x ^ y) ^ y) = x ^ y.
	shared := binaryTerm("xor", x, y)
	graph := binaryTerm("xor", binaryTerm("xor", shared, x), binaryTerm("xor", shared, y))
	n := newWordNormalizer()
	if !n.form(graph, 8).equal(n.form(shared, 8)) {
		t.Fatal("a repeated XOR subtree lost its parity")
	}
	for range 40 {
		graph = &term{kind: termBinary, op: "xor", width: 8, left: graph, right: graph}
	}
	claim := cmpTerm("eq", graph, constTerm(0, 8))
	got := simplifyLowered(&loweredTheorem{claim: claim}).claim
	if got.kind != termConst || got.value != 1 {
		t.Fatal("repeated XOR operands must cancel")
	}
}
