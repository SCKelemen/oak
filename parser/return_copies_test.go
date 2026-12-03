package parser

import (
	"fmt"
	"reflect"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/internal/stats"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/scanner"
)

// What the lowering of early returns copies (docs/spec/10-syntax.md
// section 2e; return.go). A return puts the statements after it into the
// arm that did not return. Where one arm goes on, the statements are moved
// there, and nothing is copied for the return. The lowering handed them to
// the last arm whatever it held and gave every arm before it a copy, so a
// return that stood in the second branch, `c ? { } | { return e }`, copied
// the rest of the body and dropped the original: a body of n such returns
// copied n*n/2 statements, and 1,200 of them passed 4 GB.
//
// The tests count: the nodes the lowering copied, which the parser reports
// to the process's counters (internal/stats: return-copies), and the nodes
// of the tree it returns. A count for a body four times as long is held
// under four and a half times the count for the body, which a copy for
// each return fails by a factor of four.

// returnRow is one way a body holds n returns one after another.
type returnRow struct {
	name string
	// head stands before the function, line builds the i-th statement of
	// its body and tail its last one.
	head, tail string
	line       func(i int) string
}

var returnRows = []returnRow{
	{name: "guard clauses", tail: "  u32(0)",
		line: func(i int) string { return fmt.Sprintf("  x == u32(%d) ? { return u32(%d) }", i, i+1) }},
	{name: "guard clauses that return in the second branch", tail: "  u32(0)",
		line: func(i int) string { return fmt.Sprintf("  x != u32(%d) ? { } | { return u32(%d) }", i, i+1) }},
	{name: "guard clauses with a statement in the branch that goes on", tail: "  x",
		line: func(i int) string {
			return fmt.Sprintf("  x != u32(%d) ? { x = x + u32(1) } | { return u32(%d) }", i, i+1)
		}},
	{name: "returns from the first arm of a match", tail: "  x",
		line: func(i int) string {
			return fmt.Sprintf("  get(u32(%d), x) ? .None => { return u32(%d) } | .Some(k) => { x = x + k }", i, i+1)
		}},
	{name: "returns from the second arm of a match", tail: "  x",
		line: func(i int) string {
			return fmt.Sprintf("  get(u32(%d), x) ? .Some(k) => { x = x + k } | .None => { return u32(%d) }", i, i+1)
		}},
	{name: "returns from the first two of three arms", tail: "  x",
		line: func(i int) string {
			return fmt.Sprintf("  x ? | %d => { return u32(1) } | %d => { return u32(2) } | _ => { x = x + u32(1) }", 2*i, 2*i+1)
		}},
	{name: "returns from the last two of three arms", tail: "  x",
		line: func(i int) string {
			return fmt.Sprintf("  x ? | %d => { x = x + u32(1) } | %d => { return u32(2) } | _ => { return u32(3) }", 2*i, 2*i+1)
		}},
	{name: "returns from every path of the arms after the first", tail: "  x",
		line: func(i int) string {
			return fmt.Sprintf("  x ? | %d => { x = x + u32(1) } | _ => { x > u32(%d) ? { return u32(2) } | { return u32(3) } }", i, i)
		}},
	{name: "guard clauses in bare blocks", tail: "  u32(0)",
		line: func(i int) string { return fmt.Sprintf("  { x == u32(%d) ? { return u32(%d) } }", i, i+1) }},
	{name: "returns with a bare expression in the arm that goes on", tail: "  u32(0)",
		line: func(i int) string { return fmt.Sprintf("  x == u32(%d) ? note(x) | { return u32(%d) }", i, i+1) }},
}

// source is the function of a row with n returns.
func (row returnRow) source(n int) string {
	var b strings.Builder
	b.WriteString(row.head)
	b.WriteString("f: (x: u32): u32 {\n")
	for i := 0; i < n; i++ {
		b.WriteString(row.line(i))
		b.WriteByte('\n')
	}
	b.WriteString(row.tail)
	b.WriteString("\n}\n")
	return b.String()
}

// loweredWork is what lowering the returns of one source cost and made.
type loweredWork struct {
	copied    uint64 // nodes the lowering copied
	allocated uint64 // bytes the parser allocated
	nodes     int    // nodes of the tree the parser returned
	text      string // the lowered body, as the tree prints it
}

// lowerCounted parses a source and returns what its lowering copied. The
// parser's limits are out of the way, so a count is the lowering's own.
func lowerCounted(t *testing.T, input string) loweredWork {
	t.Helper()
	before := stats.ReturnCopies.Load()
	var start, end runtime.MemStats
	runtime.ReadMemStats(&start)
	p := New(layout.New(scanner.New(input)))
	program := p.ParseProgram()
	runtime.ReadMemStats(&end)
	if diagnostics := p.Diagnostics(); len(diagnostics) != 0 {
		t.Fatalf("the source raises:%s", firstDiagnostics(diagnostics))
	}
	work := loweredWork{copied: stats.ReturnCopies.Load() - before, allocated: end.TotalAlloc - start.TotalAlloc, nodes: countNodes(program)}
	switch last := program.Statements[len(program.Statements)-1].(type) {
	case *ast.FunctionStatement:
		work.text = last.Body.String()
	case *ast.VariableDeclaration:
		work.text = last.Value.String()
	}
	return work
}

// countNodes is the number of nodes of a tree: the values it reaches
// through a pointer, which is what the lowering's copies are counted in.
func countNodes(root ast.Node) int {
	var c cloner
	c.value(reflect.ValueOf(root))
	return c.nodes
}

// TestReturnsCopyNoMoreThanTheBody: a body of n returns in a row, each of
// which leaves one path that goes on, copies each statement once at most
// (the rest of the body the source wrote, before it is moved), whichever
// arm holds the return, and its tree grows with it.
func TestReturnsCopyNoMoreThanTheBody(t *testing.T) {
	const small, large = 200, 800
	for _, row := range returnRows {
		t.Run(row.name, func(t *testing.T) {
			few, many := lowerCounted(t, row.source(small)), lowerCounted(t, row.source(large))
			if strings.Contains(many.text, "return ") {
				t.Fatalf("the returns are not lowered:\n%.400s", many.text)
			}
			if few.copied == 0 || few.nodes == 0 {
				t.Fatalf("nothing counted for %d returns: %d nodes copied, a tree of %d", small, few.copied, few.nodes)
			}
			if 10*many.copied > 45*few.copied {
				t.Errorf("%d nodes copied for %d returns and %d for %d: more than 4.5 times as many for four times the body",
					few.copied, small, many.copied, large)
			}
			if 10*many.nodes > 45*few.nodes {
				t.Errorf("a tree of %d nodes for %d returns and of %d for %d: more than 4.5 times as large for four times the body",
					few.nodes, small, many.nodes, large)
			}
			if 10*many.allocated > 45*few.allocated {
				t.Errorf("%d bytes allocated for %d returns and %d for %d: more than 4.5 times as many for four times the body",
					few.allocated, small, many.allocated, large)
			}
			// One copy of the body at most: the statements after the
			// first return, copied before they are moved. The count is of
			// the statements as written, and the tree is the lowered one,
			// which holds a node or two fewer for each return.
			if many.copied > 2*uint64(many.nodes) {
				t.Errorf("%d nodes copied for a tree of %d: the body is copied more than once", many.copied, many.nodes)
			}
		})
	}
}
