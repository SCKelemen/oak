package codegen_test

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/toolchain"
)

// The depth of the emitted C (docs/spec/90-backend.md section 15a).
//
// Each program here is long or deep in one way: a run of early returns, a
// chain of one operator, a match of many arms, a construct nested as deep
// as the parser allows (docs/spec/10-syntax.md section 15). The programs
// are generated, at sizes past what the C compiler read when the emitted C
// nested as the syntax tree does, and each checks its own answer: it exits
// 0 when the value is the one the source states, and the cases about order
// say which way they must end. The test emits the C, holds every function
// of it to a depth, compiles it with the flags of `oak build` (the C
// compiler must print nothing), and runs it.

const (
	// depthBuilds is the status of a program that computed what it states.
	depthBuilds = 0
	// depthTraps asks for a program that ends in Oak's trap.
	depthTraps = -1
	// maxEmittedBrackets is the deepest any function of the emitted C may
	// nest its brackets, braces included. The parser allows 1,024 levels of
	// nesting and the backend emits a block or a few parentheses for each,
	// so the bound is on the programs that nest nothing: no row of any
	// length comes near it.
	maxEmittedBrackets = 400
)

type depthCase struct {
	name   string
	source string
	want   int // an exit status, or depthTraps
	// nested says the program nests its source to the parser's limit: the
	// emitted C is then as deep as the source, and is held to the C
	// compiler's own limit and not to maxEmittedBrackets.
	nested bool
}

func u32Literal(v uint64) string { return fmt.Sprintf("u32(%d)", uint32(v)) }

// padded keeps a function of one line out of the source inliner's reach: a
// function of at most twelve lines that calls nothing is inlined into its
// caller, and the shape would then stand in main.
const padded = "\n\n\n\n\n\n\n\n\n\n\n\n\n"

func mainOf(lines ...string) string {
	return "\nmain: (): i32 {\n  " + strings.Join(lines, "\n  ") + "\n}\n"
}

func repeat(n int, piece func(i int) string) string {
	var b strings.Builder
	for i := 0; i < n; i++ {
		b.WriteString(piece(i))
	}
	return b.String()
}

func chainOf(typ, op string, n int) string {
	return fmt.Sprintf("f: (x: %s, y: %s): %s {%s  x%s\n}\n", typ, typ, typ, padded, strings.Repeat(" "+op+" y", n))
}

func depthCases() []depthCase {
	const row = 2000    // terms of a chain: 1,000 built before, 2,000 did not
	const guards = 3000 // early returns: 2,000 built before, 3,000 did not
	const arms = 5000   // arms of one match: 2,000 built before, 5,000 did not
	const limit = 1000  // nesting: under the parser's 1,024 levels
	pow3 := uint64(1)
	for i := 0; i < row; i++ {
		pow3 = pow3 * 3 % (1 << 32)
	}
	cases := []depthCase{
		{name: "guard_clauses", want: depthBuilds, source: "pick: (x: u32): u32 {\n" +
			repeat(guards, func(i int) string { return fmt.Sprintf("  x == u32(%d) ? { return u32(%d) }\n", i, i+1) }) +
			"  u32(0)\n}\n" +
			mainOf(fmt.Sprintf("pick(u32(%d)) == u32(%d) && pick(u32(%d)) == u32(0) && pick(u32(0)) == u32(1) ? 0 | 1", guards-1, guards, guards))},
		{name: "guard_clauses_in_a_unit_function", want: depthBuilds, source: "store: (x: u32, out: [*]u32): () {\n" +
			repeat(guards, func(i int) string { return fmt.Sprintf("  x == u32(%d) ? { out[0] = u32(%d); return }\n", i, i+1) }) +
			"  out[0] = u32(0)\n}\n" +
			mainOf("cell: [1]u32 = [u32(7)]",
				fmt.Sprintf("store(u32(%d), span(&cell))", guards-1),
				"last: u32 = cell[0]",
				"store(u32(0), span(&cell))",
				"first: u32 = cell[0]",
				fmt.Sprintf("store(u32(%d), span(&cell))", guards),
				fmt.Sprintf("last == u32(%d) && first == u32(1) && cell[0] == u32(0) ? 0 | 1", guards))},
		// The return is in the second branch, so the statements after it are
		// in the first: the `if` tests the negation. The run is short: the
		// front end takes memory with the square of this one (150 MB for
		// 200 of them, 2 GB for 800).
		{name: "guard_clauses_that_return_in_the_second_branch", want: depthBuilds, source: "pick: (x: u32): u32 {\n" +
			repeat(200, func(i int) string { return fmt.Sprintf("  x != u32(%d) ? { } | { return u32(%d) }\n", i, i+1) }) +
			"  u32(0)\n}\n" +
			mainOf("pick(u32(199)) == u32(200) && pick(u32(200)) == u32(0) && pick(u32(0)) == u32(1) ? 0 | 1")},
		// A local between the guards: each is declared in the block the `if`
		// statements stand in, and a later sibling scope may reuse a name.
		{name: "guard_clauses_between_locals", want: depthBuilds, source: "pick: (x: u32, wide: Bool): u32 {\n" +
			repeat(guards, func(i int) string {
				return fmt.Sprintf("  x == u32(%d) ? { return u32(%d) }\n  v%d: u32 = x + u32(%d)\n", i, i+1, i, i)
			}) +
			fmt.Sprintf("  wide ? {\n    row: [4]u32 = [v0, v1, v2, v%d]\n    row[3]\n  } | {\n    row: [2]u32 = [v0, v1]\n    row[1] + u32(len(view(&row)))\n  }\n}\n", guards-1) +
			mainOf(fmt.Sprintf("pick(u32(%d), true) == u32(%d) && pick(u32(%d), false) == u32(%d) && pick(u32(7), true) == u32(8) ? 0 | 1",
				guards+5, 2*guards+4, guards+5, guards+8))},
		{name: "returns_from_arms_of_a_sum_type", want: depthBuilds, source: "Opt: type = | None | Some: u32\n\n" +
			"get: (i: u32, x: u32): Opt {" + padded + "  i == x ? .None | .Some(i)\n}\n\n" +
			"all: (x: u32): u32 {\n  s: u32 = u32(0)\n" +
			repeat(300, func(i int) string {
				return fmt.Sprintf("  get(u32(%d), x) ? .None => { return u32(%d) } | .Some(k) => { s = s + k }\n", i, i+1)
			}) +
			"  s\n}\n" +
			mainOf(fmt.Sprintf("all(u32(299)) == u32(300) && all(u32(70)) == u32(71) && all(u32(300)) == u32(%d) ? 0 | 1", 299*300/2))},
		{name: "try_after_try", want: depthBuilds, source: "import(std)\n\n" +
			"step: (i: u32, x: u32): Result[u32, u32] {" + padded + "  i == x ? .Err(i) | .Ok(i)\n}\n\n" +
			"run: (x: u32): Result[u32, u32] {\n  s: u32 = u32(0)\n" +
			repeat(200, func(i int) string { return fmt.Sprintf("  v%d: u32 = try step(u32(%d), x)\n  s = s + v%d\n", i, i, i) }) +
			"  .Ok(s)\n}\n\n" +
			"value: (r: Result[u32, u32]): u32 {" + padded + "  r ? | .Ok(v) => v | .Err(e) => e + u32(1000000)\n}\n" +
			mainOf(fmt.Sprintf("value(run(u32(200))) == u32(%d) && value(run(u32(199))) == u32(1000199) && value(run(u32(3))) == u32(1000003) ? 0 | 1", 199*200/2))},

		{name: "sum", want: depthBuilds, source: chainOf("u32", "+", row) + mainOf(fmt.Sprintf("f(u32(5), u32(3)) == %s ? 0 | 1", u32Literal(5+3*row)))},
		{name: "difference", want: depthBuilds, source: chainOf("u32", "-", row) + mainOf(fmt.Sprintf("f(u32(5), u32(3)) == %s ? 0 | 1", u32Literal(uint64(1<<32+5-3*row))))},
		{name: "product", want: depthBuilds, source: chainOf("u32", "*", row) + mainOf(fmt.Sprintf("f(u32(5), u32(3)) == %s ? 0 | 1", u32Literal(5*pow3)))},
		{name: "quotient", want: depthBuilds, source: chainOf("u32", "/", row) + mainOf("f(u32(4000000000), u32(1)) == u32(4000000000) ? 0 | 1")},
		{name: "remainder", want: depthBuilds, source: chainOf("u32", "%", row) + mainOf("f(u32(1000), u32(7)) == u32(6) ? 0 | 1")},
		{name: "bitwise_and", want: depthBuilds, source: chainOf("u32", "&", row) + mainOf("f(u32(65295), u32(4080)) == u32(3840) ? 0 | 1")},
		{name: "bitwise_or", want: depthBuilds, source: chainOf("u32", "|", row) + mainOf("f(u32(65295), u32(4080)) == u32(65535) ? 0 | 1")},
		{name: "bitwise_xor", want: depthBuilds, source: chainOf("u32", "^", row+1) + mainOf("f(u32(65295), u32(4080)) == u32(61695) ? 0 | 1")},
		{name: "shift_left", want: depthBuilds, source: chainOf("u32", "<<", 31) + mainOf("f(u32(1), u32(1)) == u32(2147483648) ? 0 | 1")},
		{name: "shift_right", want: depthBuilds, source: chainOf("u32", ">>", row) + mainOf("f(u32(3), u32(0)) == u32(3) ? 0 | 1")},
		// A temporary narrower than its operand would cut these.
		{name: "sum_of_u64", want: depthBuilds, source: chainOf("u64", "+", row) + mainOf(fmt.Sprintf("f(u64(5), u64(4294967296)) == u64(%d) ? 0 | 1", uint64(5)+uint64(row)<<32))},
		{name: "sum_of_i64", want: depthBuilds, source: chainOf("i64", "-", row) + mainOf(fmt.Sprintf("f(i64(5), i64(4294967296)) == i64(%d) ? 0 | 1", int64(5)-int64(row)<<32))},
		// A temporary wider than its operand would keep what wraps.
		{name: "sum_of_u8_then_a_quotient", want: depthBuilds, source: fmt.Sprintf("f: (x: u8, y: u8): u8 {%s  (x%s) / u8(2)\n}\n", padded, strings.Repeat(" + y", row)) +
			mainOf(fmt.Sprintf("f(u8(5), u8(3)) == u8(%d) ? 0 | 1", ((5+3*row)%256)/2))},
		{name: "sum_of_f64", want: depthBuilds, source: chainOf("f64", "+", row) + mainOf(fmt.Sprintf("f(1.0, 0.5) == %d.0 ? 0 | 1", 1+row/2))},
		{name: "sum_of_f32", want: depthBuilds, source: chainOf("f32", "+", row) + mainOf(fmt.Sprintf("f(f32(1.0), f32(0.5)) == f32(%d.0) ? 0 | 1", 1+row/2))},
		// Float literals are not folded: the chain is C's.
		{name: "sum_of_float_literals", want: depthBuilds, source: mainOf("x: f64 = 0.25"+strings.Repeat(" + 0.25", row), fmt.Sprintf("x == %d.25 ? 0 | 1", row/4))},
		// Integer literals are folded in the type of their context, here
		// u8, whatever the length of the chain: 1 + 2,000 is 209.
		{name: "sum_of_integer_literals", want: depthBuilds, source: mainOf("x: u8 = 1"+strings.Repeat(" + 1", row), fmt.Sprintf("x == u8(%d) ? 0 | 1", (1+row)%256))},
		{name: "conversions_of_literals", want: depthBuilds, source: mainOf("x: u32 = u32(1)"+strings.Repeat(" + u32(1)", row), fmt.Sprintf("x == u32(%d) ? 0 | 1", 1+row))},
		// 600 and 300 terms, where the others have 2,000: the checker's time
		// on a chain of `&&` grows faster than the square of its length.
		{name: "and_then", want: depthBuilds, source: "f: (a: Bool, b: Bool): Bool {" + padded + "  a" + strings.Repeat(" && b", 600) + "\n}\n" +
			mainOf("f(true, true) && !f(true, false) && !f(false, true) ? 0 | 1")},
		{name: "or_else", want: depthBuilds, source: "f: (a: Bool, b: Bool): Bool {" + padded + "  a" + strings.Repeat(" || b", row) + "\n}\n" +
			mainOf("f(false, true) && !f(false, false) && f(true, false) ? 0 | 1")},
		// The right operands of `&&` are evaluated only while the left
		// holds: the last of them would trap.
		{name: "and_then_does_not_reach_a_trap", want: depthBuilds, source: "f: (x: u32, z: u32): Bool {" + padded + "  x > u32(9)" + strings.Repeat(" && x > u32(1)", 300) + " && x / z == u32(1)\n}\n" +
			mainOf("!f(u32(5), u32(0)) && f(u32(10), u32(10)) ? 0 | 1")},
		{name: "calls_of_an_inlined_helper", want: depthBuilds, source: "twice: (v: u32): u32 = v + v\n\n" +
			"f: (x: u32): u32 {" + padded + "  twice(x)" + strings.Repeat(" + twice(x)", row) + "\n}\n" +
			mainOf(fmt.Sprintf("f(u32(3)) == u32(%d) ? 0 | 1", 6*(row+1)))},
		// Each term has an effect, and the value tells the order they ran
		// in: next gives 1, 2, 3, and the chain is 1 - 2 - 3 - ...
		{name: "calls_in_source_order", want: depthBuilds, source: "next: (c: [*]u32): u32 {" + padded + "  c[0] = c[0] + u32(1)\n  c[0]\n}\n" +
			mainOf("cell: [1]u32 = [u32(0)]",
				"v: u32 = next(span(&cell))"+strings.Repeat(" - next(span(&cell))", row),
				fmt.Sprintf("v == %s ? 0 | 1", u32Literal(uint64(int64(1<<32)+1-int64((row+1)*(row+2)/2-1)))))},
		// A call and a deep operand that reads what the call writes: the
		// operand is read after the call, as it is written.
		{name: "deep_operand_reads_what_a_call_wrote", want: depthBuilds, source: "bump: (c: [*]u32): u32 {" + padded + "  c[0] = c[0] + u32(1)\n  c[0]\n}\n" +
			mainOf("cell: [1]u32 = [u32(0)]",
				"v: u32 = bump(span(&cell)) + (cell[0]"+strings.Repeat(" + cell[0]", row)+")",
				fmt.Sprintf("v == u32(%d) ? 0 | 1", 1+row+1))},
		{name: "checked_reads", want: depthBuilds, source: "f: (v: []u32, i: u32): u32 {" + padded + "  v[i]" + strings.Repeat(" + v[i]", row) + "\n}\n" +
			mainOf("a: [4]u32 = [u32(1), u32(2), u32(3), u32(4)]", fmt.Sprintf("f(view(&a), u32(2)) == u32(%d) ? 0 | 1", 3*(row+1)))},
		{name: "a_division_by_zero_in_the_middle", want: depthTraps, source: "f: (x: u32, y: u32, z: u32): u32 {" + padded +
			"  x" + strings.Repeat(" / y", row/2) + " / z" + strings.Repeat(" / y", row/2) + "\n}\n" +
			mainOf("f(u32(9), u32(1), u32(0)) == u32(9) ? 0 | 1")},
		{name: "a_read_past_the_end_in_the_middle", want: depthTraps, source: "f: (v: []u32, i: u32, j: u32): u32 {" + padded +
			"  v[i]" + strings.Repeat(" + v[i]", row/2) + " + v[j]" + strings.Repeat(" + v[i]", row/2) + "\n}\n" +
			mainOf("a: [4]u32 = [u32(1), u32(2), u32(3), u32(4)]", "f(view(&a), u32(2), u32(4)) == u32(0) ? 0 | 1")},
		{name: "calls_by_uniform_call_syntax", want: depthBuilds, source: "inc: (v: u32): u32 {\n  r: u32 = v\n  i: u32 = u32(0)\n  while i < u32(1) {\n    r = r + u32(1)\n    i = i + u32(1)\n  }\n  r\n}\n\n" +
			"f: (x: u32): u32 {" + padded + "  x" + strings.Repeat(".inc()", row) + "\n}\n" +
			mainOf(fmt.Sprintf("f(u32(5)) == u32(%d) ? 0 | 1", 5+row))},
		{name: "field_after_field", want: depthBuilds, source: repeat(200, func(i int) string { return fmt.Sprintf("R%d: type = { f: R%d }\n", i, i+1) }) +
			"R200: type = { f: u32 }\n\nf: (r: R0): u32 {" + padded + "  r" + strings.Repeat(".f", 201) + "\n}\n\nmain: (): i32 {\n  r200: R200 = R200 { f: u32(7) }\n" +
			repeat(200, func(i int) string { return fmt.Sprintf("  r%d: R%d = R%d { f: r%d }\n", 199-i, 199-i, 199-i, 200-i) }) +
			"  f(r0) == u32(7) ? 0 | 1\n}\n"},

		// 5,000 arms: as a chain of conditional operators, or of `else if`,
		// that many ended the C compiler, and 2,000 did not.
		{name: "match_of_many_arms_as_an_operand", want: depthBuilds, source: "pick: (x: u32): u32 {\n  y: u32 = x ?\n" +
			repeat(arms, func(i int) string { return fmt.Sprintf("    | %d => u32(%d)\n", i, i+1) }) +
			"    | _ => u32(0)\n  y + u32(1)\n}\n" +
			mainOf(fmt.Sprintf("pick(u32(%d)) == u32(%d) && pick(u32(%d)) == u32(1) && pick(u32(0)) == u32(2) ? 0 | 1", arms-1, arms+1, arms))},
		// An arm that changes what the match inspects: the arms after it do
		// not run, however the arms are emitted.
		{name: "match_of_many_arms_selects_one", want: depthBuilds, source: "main: (): i32 {\n  x: u32 = u32(5)\n  hits: u32 = u32(0)\n  x ?\n" +
			repeat(arms, func(i int) string { return fmt.Sprintf("    | %d => { x = u32(%d); hits = hits + u32(1) }\n", i, i+1) }) +
			"    | _ => { hits = hits + u32(100) }\n  x == u32(6) && hits == u32(1) ? 0 | 1\n}\n"},
		{name: "match_of_many_variants", want: depthBuilds, source: "T: type =\n" + repeat(row, func(i int) string { return fmt.Sprintf("  | V%d\n", i) }) +
			"\npick: (t: T): u32 {\n  y: u32 = u32(0)\n  t ?\n" + repeat(row, func(i int) string { return fmt.Sprintf("    | .V%d => { y = u32(%d) }\n", i, i+1) }) +
			"  y + u32(1)\n}\n" +
			mainOf(fmt.Sprintf("pick(.V%d) == u32(%d) && pick(.V0) == u32(2) ? 0 | 1", row-1, row+1))},

		{name: "while_condition", want: depthBuilds, source: "f: (x: u32): u32 {\n  n: u32 = u32(0)\n  while x" + strings.Repeat(" + n", 300) + " < u32(905) {\n    n = n + u32(1)\n  }\n  n\n}\n" +
			mainOf("f(u32(5)) == u32(3) ? 0 | 1")},
		{name: "store_at_a_deep_index_of_a_deep_value", want: depthBuilds, source: "f: (out: [*]u32, x: u32, y: u32): () {" + padded +
			"  out[x" + strings.Repeat(" - y", 300) + "] = x" + strings.Repeat(" + y", 300) + "\n}\n" +
			mainOf("cell: [4]u32 = [u32(0), u32(0), u32(0), u32(0)]", "f(span(&cell), u32(302), u32(1))", "cell[2] == u32(602) && cell[0] == u32(0) ? 0 | 1")},
		{name: "deep_arm_of_a_conditional_operand", want: depthBuilds, source: "f: (x: u32, z: u32): u32 {" + padded +
			"  u32(1) + (z == u32(0) ? u32(7) | x" + strings.Repeat(" / z", 300) + ")\n}\n" +
			mainOf("f(u32(9), u32(0)) == u32(8) && f(u32(9), u32(1)) == u32(10) ? 0 | 1")},
	}
	// A function whose call ends the process: what runs before it and what
	// does not is the status the process ends with.
	quit := "c_exit: (code: c.Int): () = c.extern(\"exit\")\n\nquit: (v: u32): u32 {\n  c_exit(c.Int(i32(42)))\n  v\n}\n\n"
	half := strings.Repeat(" + x", row/2)
	cases = append(cases,
		depthCase{name: "an_exit_before_a_trap", want: 42, source: quit +
			"f: (x: u32, z: u32): u32 {" + padded + "  x" + half + " + quit(x)" + half + " + x / z" + half + "\n}\n" +
			mainOf("f(u32(6), u32(0)) == u32(0) ? 0 | 1")},
		depthCase{name: "a_trap_before_an_exit", want: depthTraps, source: quit +
			"f: (x: u32, z: u32): u32 {" + padded + "  x" + half + " + x / z" + half + " + quit(x)" + half + "\n}\n" +
			mainOf("f(u32(6), u32(0)) == u32(0) ? 0 | 1")},
		// The trap is deep in the left operand and the exit is the right
		// operand of the last operator; and the two the other way round.
		depthCase{name: "a_deep_trap_before_an_exit", want: depthTraps, source: quit +
			"f: (x: u32, z: u32): u32 {" + padded + "  (x / z" + strings.Repeat(" + x", row) + ") + quit(x)\n}\n" +
			mainOf("f(u32(6), u32(0)) == u32(0) ? 0 | 1")},
		depthCase{name: "an_exit_before_a_deep_trap", want: 42, source: quit +
			"f: (x: u32, z: u32): u32 {" + padded + "  quit(x) + (x" + strings.Repeat(" + x", row) + " + x / z)\n}\n" +
			mainOf("f(u32(6), u32(0)) == u32(0) ? 0 | 1")},
	)

	// Nested to the parser's limit.
	nest := func(open, inner, close string, n int) string {
		return strings.Repeat(open, n) + inner + strings.Repeat(close, n)
	}
	conditionals := repeat(limit, func(i int) string { return fmt.Sprintf("x == u32(%d) ? u32(%d) | ", i, i+1) }) + "u32(0)"
	cases = append(cases,
		depthCase{name: "nested_conditional_in_return_position", nested: true, want: depthBuilds, source: "pick: (x: u32): u32 {" + padded + "  " + conditionals + "\n}\n" +
			mainOf(fmt.Sprintf("pick(u32(%d)) == u32(%d) && pick(u32(%d)) == u32(0) ? 0 | 1", limit-1, limit, limit))},
		depthCase{name: "nested_conditional_as_an_operand", want: depthBuilds, source: "pick: (x: u32): u32 {" + padded + "  y: u32 = " + conditionals + "\n  y + u32(1)\n}\n" +
			mainOf(fmt.Sprintf("pick(u32(%d)) == u32(%d) && pick(u32(%d)) == u32(1) ? 0 | 1", limit-1, limit+1, limit))},
		depthCase{name: "nested_calls", nested: true, want: depthBuilds, source: "inc: (v: u32): u32 {\n  r: u32 = v\n  i: u32 = u32(0)\n  while i < u32(1) {\n    r = r + u32(1)\n    i = i + u32(1)\n  }\n  r\n}\n\n" +
			"f: (x: u32): u32 {" + padded + "  " + nest("inc(", "x", ")", limit) + "\n}\n" +
			mainOf(fmt.Sprintf("f(u32(5)) == u32(%d) ? 0 | 1", 5+limit))},
		depthCase{name: "nested_indexes", nested: true, want: depthBuilds, source: "f: (v: []u32): u32 {" + padded + "  " + nest("v[", "u32(0)", "]", limit) + "\n}\n" +
			mainOf("a: [4]u32 = [u32(1), u32(2), u32(3), u32(0)]", fmt.Sprintf("f(view(&a)) == u32(%d) ? 0 | 1", []int{1, 2, 3, 0}[(limit-1)%4]))},
		depthCase{name: "nested_indexes_of_an_owned_array", nested: true, want: depthBuilds, source: "f: (x: u32): u32 {\n  a: [4]u32 = [u32(1), u32(2), u32(3), x]\n  " + nest("a[", "u32(0)", "]", limit) + "\n}\n" +
			mainOf(fmt.Sprintf("f(u32(0)) == u32(%d) ? 0 | 1", []int{1, 2, 3, 0}[(limit-1)%4]))},
		depthCase{name: "nested_negations", nested: true, want: depthBuilds, source: "f: (b: Bool): Bool {" + padded + "  " + strings.Repeat("!", limit) + "b\n}\n" +
			mainOf("f(true) && !f(false) ? 0 | 1")},
		depthCase{name: "nested_minus", nested: true, want: depthBuilds, source: "f: (x: i32): i32 {" + padded + "  " + strings.Repeat("- ", limit) + "x\n}\n" +
			mainOf("f(i32(5)) == i32(5) ? 0 | 1")},
		depthCase{name: "nested_complements_of_u8", nested: true, want: depthBuilds, source: "f: (x: u8): u8 {" + padded + "  " + strings.Repeat("^", limit+1) + "x\n}\n" +
			mainOf("f(u8(5)) == u8(250) ? 0 | 1")},
		depthCase{name: "nested_conversions", nested: true, want: depthBuilds, source: "f: (x: u32): u32 {" + padded + "  " + nest("u32(", "x", ")", limit) + "\n}\n" +
			mainOf("f(u32(5)) == u32(5) ? 0 | 1")},
		// A parenthesis and the operand it holds are two levels.
		depthCase{name: "nested_parentheses_around_sums", nested: true, want: depthBuilds, source: "f: (x: u32, y: u32): u32 {" + padded + "  " + nest("(y + ", "x", ")", limit/2) + "\n}\n" +
			mainOf(fmt.Sprintf("f(u32(5), u32(3)) == u32(%d) ? 0 | 1", 5+3*(limit/2)))},
		depthCase{name: "nested_right_operands_of_and", nested: true, want: depthBuilds, source: "f: (a: Bool, x: u32, z: u32): Bool {" + padded + "  " + nest("(a && ", "x / z == u32(1)", ")", limit/2) + "\n}\n" +
			mainOf("!f(false, u32(5), u32(0)) && f(true, u32(5), u32(5)) ? 0 | 1")},
	)
	return cases
}

// emittedBracketDepth is the deepest any function body of the C text nests
// its parentheses, subscripts and braces, and the function that does.
func emittedBracketDepth(c string) (deepest int, where string) {
	depth, name := 0, ""
	for _, line := range strings.Split(c, "\n") {
		if depth == 0 && strings.HasSuffix(line, ") {") {
			name = line
		}
		for i := 0; i < len(line); i++ {
			switch line[i] {
			case '(', '[', '{':
				depth++
				if depth > deepest {
					deepest, where = depth, name
				}
			case ')', ']', '}':
				depth--
			case '"', '\'':
				// A literal's brackets are not brackets.
				quote := line[i]
				for i++; i < len(line) && line[i] != quote; i++ {
					if line[i] == '\\' {
						i++
					}
				}
			}
		}
	}
	return deepest, where
}

func TestEmittedDepthBuildsAndRuns(t *testing.T) {
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler")
	}
	// Four programs at a time, whatever -parallel says: each is a compile
	// of a few thousand lines and a run of the C compiler.
	slots := make(chan struct{}, 4)
	for _, test := range depthCases() {
		t.Run(test.name, func(t *testing.T) {
			t.Parallel()
			slots <- struct{}{}
			defer func() { <-slots }()
			generated, err := compiler.New().WithSource(test.name+".oak", test.source).EmitC().Get()
			if err != nil {
				t.Fatalf("Oak compilation: %v", err)
			}
			if strings.Contains(generated, "OAK_UNSUPPORTED") {
				t.Fatal("the emitted C holds a marker of something the backend does not lower")
			}
			deepest, where := emittedBracketDepth(generated)
			if !test.nested && deepest > maxEmittedBrackets {
				t.Errorf("the emitted C nests %d brackets, more than %d, in %s", deepest, maxEmittedBrackets, where)
			}
			dir := t.TempDir()
			input, binary := filepath.Join(dir, "program.c"), filepath.Join(dir, "program")
			if err := os.WriteFile(input, []byte(generated), 0o600); err != nil {
				t.Fatal(err)
			}
			// The flags of `oak build` at its defaults (cbuild.go): a line
			// from the C compiler, a warning that its stack is nearly
			// exhausted for one, fails the build of a valid program.
			args := append(toolchain.SemanticFlags(), "-Wno-parentheses-equality", "-O1", input, "-o", binary, "-lm")
			compileCtx, cancelCompile := context.WithTimeout(context.Background(), 5*time.Minute)
			output, err := exec.CommandContext(compileCtx, cc, args...).CombinedOutput()
			cancelCompile()
			if err != nil || len(output) != 0 {
				text := string(output)
				if len(text) > 2000 {
					text = text[:2000] + "..."
				}
				t.Fatalf("C compilation (%d brackets deep in %s): %v\n%s", deepest, where, err, text)
			}
			ctx, cancel := context.WithTimeout(context.Background(), time.Minute)
			defer cancel()
			err = exec.CommandContext(ctx, binary).Run()
			if ctx.Err() != nil {
				t.Fatal("the program did not end")
			}
			var exit *exec.ExitError
			status, trapped := 0, false
			if errors.As(err, &exit) {
				status = exit.ExitCode()
				if state, ok := exit.Sys().(syscall.WaitStatus); ok && state.Signaled() {
					trapped = state.Signal() == syscall.SIGTRAP || state.Signal() == syscall.SIGILL
					status = -int(state.Signal())
				}
			} else if err != nil {
				t.Fatalf("run: %v", err)
			}
			switch {
			case test.want == depthTraps && !trapped:
				t.Fatalf("want Oak's trap, got status %d", status)
			case test.want != depthTraps && status != test.want:
				t.Fatalf("want exit %d, got status %d (a signal is negative)", test.want, status)
			}
		})
	}
}

// TestEarlyReturnsAreEmittedFlat holds the shape itself: a run of guard
// clauses is a run of `if` statements at one depth, with no `else`, and a
// function that returns nothing gives each its `return;`.
func TestEarlyReturnsAreEmittedFlat(t *testing.T) {
	body := func(c, name string) string {
		_, definition, found := strings.Cut(c, " "+name+"( u32 x")
		if _, definition, found = strings.Cut(definition, " "+name+"( u32 x"); !found {
			t.Fatalf("no definition of %s after its prototype", name)
		}
		definition, _, _ = strings.Cut(definition, "\n}\n")
		return definition
	}
	emit := func(source string) string {
		generated, err := compiler.New().WithSource("flat.oak", source).EmitC().Get()
		if err != nil {
			t.Fatalf("Oak compilation: %v", err)
		}
		return generated
	}
	valued := emit("pick: (x: u32): u32 {\n" +
		repeat(40, func(i int) string { return fmt.Sprintf("  x == u32(%d) ? { return u32(%d) }\n", i, i+1) }) +
		"  u32(0)\n}\n" + mainOf("pick(u32(3)) == u32(4) ? 0 | 1"))
	function := body(valued, "oak_pick")
	if deepest, _ := emittedBracketDepth(function); deepest > 6 {
		t.Errorf("40 guard clauses nest %d brackets:\n%s", deepest, function)
	}
	if strings.Contains(function, "else") {
		t.Errorf("a guard clause has an else:\n%s", function)
	}
	if got := strings.Count(function, "return "); got != 41 {
		t.Errorf("want 41 returns, got %d:\n%s", got, function)
	}

	unit := emit("put: (x: u32, out: [*]u32): () {\n" +
		repeat(40, func(i int) string { return fmt.Sprintf("  x == u32(%d) ? { out[0] = u32(%d); return }\n", i, i+1) }) +
		"  out[0] = u32(0)\n}\n" + mainOf("cell: [1]u32 = [u32(7)]", "put(u32(3), span(&cell))", "cell[0] == u32(4) ? 0 | 1"))
	function = body(unit, "oak_put")
	if strings.Contains(function, "else") {
		t.Errorf("a guard clause of a unit function has an else:\n%s", function)
	}
	if got := strings.Count(function, "return;"); got != 40 {
		t.Errorf("want a return for each of 40 guard clauses, got %d:\n%s", got, function)
	}

	// The return in the second branch: the first goes on, and stands after
	// an `if` on the negation.
	second := emit("pick: (x: u32): u32 {\n" +
		repeat(40, func(i int) string { return fmt.Sprintf("  x != u32(%d) ? { } | { return u32(%d) }\n", i, i+1) }) +
		"  u32(0)\n}\n" + mainOf("pick(u32(3)) == u32(4) ? 0 | 1"))
	function = body(second, "oak_pick")
	if deepest, _ := emittedBracketDepth(function); deepest > 7 {
		t.Errorf("40 guard clauses that return in the second branch nest %d brackets:\n%s", deepest, function)
	}
	// The last of them has nothing but the function's value after it:
	// neither branch goes on, and the first stands inside the `if`.
	if strings.Contains(function, "else") || strings.Count(function, "if ( !( x != ") != 39 || strings.Count(function, "if ( x != ") != 1 {
		t.Errorf("want 39 tests of a negation, one plain test and no else:\n%s", function)
	}
}

// TestShallowExpressionsHoldNoTemporary holds the other side: an expression
// that is not deep is emitted as it was, with no temporary.
func TestShallowExpressionsHoldNoTemporary(t *testing.T) {
	source := chainOf("u32", "+", 100) + mainOf("f(u32(5), u32(3)) == u32(305) ? 0 | 1")
	generated, err := compiler.New().WithSource("shallow.oak", source).EmitC().Get()
	if err != nil {
		t.Fatalf("Oak compilation: %v", err)
	}
	if strings.Contains(generated, "oak__seq_") {
		t.Error("a sum of 100 terms was given a temporary")
	}
}

// TestNestedConditionalIsEmittedFlat holds the shape of a conditional in
// the false arm of a conditional: one `else if` chain, not an `if` inside
// the braces of an `else` for every level. At 500 levels the nested form
// is past the bracket limit of a clang configured with 256.
func TestNestedConditionalIsEmittedFlat(t *testing.T) {
	const levels = 500
	conditionals := repeat(levels, func(i int) string { return fmt.Sprintf("x == u32(%d) ? u32(%d) | ", i, i+1) }) + "u32(0)"
	source := "pick: (x: u32): u32 {\n  y: u32 = " + conditionals + "\n  y + u32(1)\n}\n"
	generated, err := compiler.New().WithSource("nested.oak", source).EmitC().Get()
	if err != nil {
		t.Fatalf("Oak compilation: %v", err)
	}
	if !strings.Contains(generated, "} else if (") {
		t.Fatalf("a right-nested conditional is not emitted as an else-if chain:\n%s", generated)
	}
	if deepest, where := emittedBracketDepth(generated); deepest > maxEmittedBrackets {
		t.Fatalf("the emitted C nests %d brackets, more than %d, in %s", deepest, maxEmittedBrackets, where)
	}
}
