package parser

import (
	"fmt"
	"reflect"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/scanner"
)

// Conditionals more than one arm of which goes on (return_paths.go;
// docs/spec/10-syntax.md sections 2e and 15). Each such arm needs the
// statements after the conditional, and a copy holds the conditionals after
// it, which copy in turn: n of them in a row were 2^n copies of the end of
// the body. The copies of a body are held to the size of the body, and a
// conditional past that is joined through the function's cell and flag.
// That is done where the cell is known to stand, in a function without a
// value and in one whose result is a scalar; every other function has its
// copies as before.

// forked is a function of n conditionals in a row, each with a guard
// clause in its first branch: both its paths go on.
func forked(signature, tail string, n int, line func(i int) string) string {
	var b strings.Builder
	b.WriteString(signature + " {\n")
	for i := 0; i < n; i++ {
		b.WriteString(line(i))
		b.WriteByte('\n')
	}
	b.WriteString(tail + "\n}\n")
	return b.String()
}

var forkedRows = []struct {
	name, signature, tail string
	line                  func(i int) string
	cell                  bool // the function has a value to save
}{
	{"a guard for an optional field", "f: (has: u32, x: u32): u32", "  u32(0)",
		func(i int) string {
			return fmt.Sprintf("  has > u32(%d) ? { x == u32(%d) ? { return u32(%d) } }", i, i, i+1)
		}, true},
	{"a guard in one branch and a statement in the other", "f: (a: u32, b: u32): u32", "  a",
		func(i int) string {
			return fmt.Sprintf("  a > u32(%d) ? { b == u32(%d) ? { return u32(%d) } } | { a = a + u32(1) }", i, i, i+1)
		}, true},
	{"a function without a value", "f: (has: u32, x: u32, out: [*]u32): ()", "  out[0] = u32(0)",
		func(i int) string {
			return fmt.Sprintf("  has > u32(%d) ? { x == u32(%d) ? { out[0] = u32(%d); return } }", i, i, i+1)
		}, false},
	{"a match of three arms, two of which go on", "f: (x: u32, y: u32): Bool", "  true",
		func(i int) string {
			return fmt.Sprintf("  x ? | %d => { y == u32(%d) ? { return false } } | %d => { return true } | _ => { }", 2*i, i, 2*i+1)
		}, true},
	{"a guard two conditionals down", "f: (a: u32, b: u32, c: u32): i64", "  i64(0)",
		func(i int) string {
			return fmt.Sprintf("  a > u32(%d) ? { b > u32(%d) ? { c == u32(%d) ? { return i64(%d) } } }", i, i, i, i+1)
		}, true},
}

// TestConditionalsOfTwoPathsCostTheBody: a body of n conditionals with two
// paths that go on is lowered to a tree that grows with it, and what its
// conditionals copy is at most the body over again. Copied without a
// bound, 16 of them took a second and 18 passed 4 GB; the 1,600 here are
// lowered at all only because they are joined.
func TestConditionalsOfTwoPathsCostTheBody(t *testing.T) {
	const small, large = 400, 1600
	for _, row := range forkedRows {
		t.Run(row.name, func(t *testing.T) {
			few := lowerCounted(t, forked(row.signature, row.tail, small, row.line))
			many := lowerCounted(t, forked(row.signature, row.tail, large, row.line))
			if strings.Contains(many.text, "return ") {
				t.Fatalf("the returns are not lowered:\n%.400s", many.text)
			}
			if !strings.Contains(many.text, "return__done") || strings.Contains(many.text, "return__value") != row.cell {
				t.Errorf("the conditionals are joined through the flag, and the cell where the function has a value:\n%.600s", many.text)
			}
			if 10*many.nodes > 45*few.nodes {
				t.Errorf("a tree of %d nodes for %d conditionals and of %d for %d: more than 4.5 times as large for four times the body",
					few.nodes, small, many.nodes, large)
			}
			if 10*many.copied > 45*few.copied {
				t.Errorf("%d nodes copied for %d conditionals and %d for %d: more than 4.5 times as many for four times the body",
					few.copied, small, many.copied, large)
			}
			// The bytes too: a list of the statements after a conditional,
			// made for each conditional, is no node and is the square of
			// the body all the same.
			if 10*many.allocated > 45*few.allocated {
				t.Errorf("%d bytes allocated for %d conditionals and %d for %d: more than 4.5 times as many for four times the body",
					few.allocated, small, many.allocated, large)
			}
			// The statements as written, copied once before they are
			// moved, and the copies for a second path, which are at most
			// the body again: the lowered tree holds both.
			if many.copied > 2*uint64(many.nodes) {
				t.Errorf("%d nodes copied for a tree of %d: more than the body twice", many.copied, many.nodes)
			}
		})
	}
}

// TestOneConditionalOfTwoPathsIsCopied: what a body's conditionals may
// copy is as much as the body holds, so a conditional or two with a short
// end are lowered as they were, with a copy of the end in each arm and no
// flag. That is what every function of the repository with such a
// conditional is: the most any of them copies is a quarter of its body.
func TestOneConditionalOfTwoPathsIsCopied(t *testing.T) {
	for _, source := range []string{
		"f: (c: Bool, x: u32): u32 {\n  c ? { x == u32(0) ? { return u32(1) } }\n  y: u32 = x + u32(1)\n  y * u32(2)\n}\n",
		"f: (c: Bool, x: u32): u32 {\n  y: u32 = x\n  c ? { x == u32(0) ? { return u32(1) } } | { y = y + u32(2) }\n  y * u32(2)\n}\n",
		"f: (c: Bool, x: u32, out: [*]u32): () {\n  out[0] = x\n  out[0] = out[0] + x\n  c ? { x == u32(0) ? { return } }\n  out[0] = u32(1)\n}\n",
	} {
		body, errs := parseFunctionBody(t, source)
		if len(errs) != 0 || body == nil {
			t.Fatalf("parse: %v\n%s", errs, source)
		}
		text := body.String()
		if hasReturn(t, body) || strings.Contains(text, "return__") {
			t.Errorf("one conditional with a short end is copied, without a flag:\n%s\n%s", source, text)
		}
	}
}

// TestConditionalsOfTwoPathsAreCopiedWhereTheCellMayNotStand: a function
// whose result is not a scalar is not joined, however many copies its
// conditionals make. Its result may have no zero value for the cell to be
// declared with, or borrow, and a value that borrows is not assigned to a
// binding that exists: joined, a function that builds would be refused.
// Six conditionals are 2^6 copies of the end, as they were.
func TestConditionalsOfTwoPathsAreCopiedWhereTheCellMayNotStand(t *testing.T) {
	line := func(i int) string {
		return fmt.Sprintf("  has > u32(%d) ? { x == u32(%d) ? { return .Some(u32(%d)) } }", i, i, i+1)
	}
	for _, signature := range []string{
		"f: (has: u32, x: u32): Opt",
		"f: (has: u32, x: u32): Result[u32, u32]",
		"f: (has: u32, x: u32): (u32) -> u32",
		"f: (has: u32, x: u32): []u8",
	} {
		work := lowerCounted(t, forked(signature, "  tail(has, x)", 6, line))
		if strings.Contains(work.text, "return__") {
			t.Errorf("%s: joined through a cell:\n%.400s", signature, work.text)
		}
		if ends := strings.Count(work.text, "tail(has, x)"); ends != 1<<6 {
			t.Errorf("%s: the end of the body stands in %d places, want %d", signature, ends, 1<<6)
		}
	}
	// A function literal with no result annotation has no type for a cell.
	literal := "g := fn(has: u32, x: u32) {\n" + strings.Repeat("  has > u32(0) ? { x == u32(0) ? { return u32(1) } }\n", 6) + "  tail(has, x)\n}\n"
	if work := lowerCounted(t, literal); strings.Contains(work.text, "return__") {
		t.Errorf("a literal without a result annotation is joined through a cell")
	}
}

// TestNoCopyIsTakenFromRoomForNone: what is left of a body's copies may be
// less than one node for each of the arms that need one. Then no copy
// fits, the conditional is joined, and nothing is taken from what is left:
// the count of a copy has a limit, and a limit of nothing is not no limit.
func TestNoCopyIsTakenFromRoomForNone(t *testing.T) {
	body, errs := parseFunctionBody(t, "f: (x: u32): u32 {\n  y: u32 = x + u32(1)\n  y * u32(2)\n}\n")
	if len(errs) != 0 || body == nil {
		t.Fatalf("parse: %v", errs)
	}
	for _, left := range []int{0, 1} {
		lr := &returnLowering{p: New(scanner.New("")), returnType: &ast.Identifier{Value: "u32"}, body: body, copies: &loweringCopies{counted: true, left: left}}
		if !lr.joins(body.Statements, 2) || !lr.copies.spent || lr.copies.left != left {
			t.Errorf("with room for %d nodes and two arms to copy for: joined %v, %d left", left, lr.copies.spent, lr.copies.left)
		}
	}
	// With room, the copies are taken from it, to the node.
	var whole nodeCount
	for _, stmt := range body.Statements {
		whole.count(reflect.ValueOf(stmt))
	}
	lr := &returnLowering{p: New(scanner.New("")), returnType: &ast.Identifier{Value: "u32"}, body: body, copies: &loweringCopies{counted: true, left: 2 * whole.nodes}}
	if lr.joins(body.Statements, 2) || lr.copies.left != 0 {
		t.Errorf("two copies of %d nodes with room for exactly that: joined %v, %d left", whole.nodes, lr.copies.spent, lr.copies.left)
	}
	if !lr.joins(body.Statements, 1) {
		t.Error("a third copy fits in no room")
	}
}

// TestJoinedConditionalsNestAsGuardClausesDo: a conditional that is joined
// is followed by the test of the flag, which takes what follows as a guard
// clause does: returnLevels nodes down for each. The limit on a row of
// early returns is therefore the limit on a row of joined conditionals,
// less the two at its start that are copied and stand in each other. The
// count is held at a low limit: one row more is refused, at the
// conditional that stands too deep.
func TestJoinedConditionalsNestAsGuardClausesDo(t *testing.T) {
	const chain = 64
	row := forkedRows[0]
	accepted := func(n int) bool {
		_, p := parseRuns(forked(row.signature, row.tail, n, row.line), MaxNestingDepth, returnLevels*chain)
		return len(p.Diagnostics()) == 0
	}
	longest := 0
	for n := 1; n <= 2*chain && accepted(n); n++ {
		longest = n
	}
	if longest < chain-4 || longest > chain {
		t.Errorf("the longest row of joined conditionals accepted under a limit of %d guard clauses is %d", chain, longest)
	}
	_, p := parseRuns(forked(row.signature, row.tail, 4*chain, row.line), MaxNestingDepth, returnLevels*chain)
	if diagnostics := p.Diagnostics(); len(diagnostics) != 1 || len(nestingLimits(diagnostics)) != 1 {
		t.Errorf("a row of %d joined conditionals under a limit of %d: want the limit and nothing else, got:%s", 4*chain, chain, firstDiagnostics(diagnostics))
	}
}
