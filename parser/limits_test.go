package parser

import (
	"fmt"
	"reflect"
	"runtime/debug"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/fuzzseed"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// The parser's limits (docs/spec/10-syntax.md section 15; limits.go). The
// tests hold five things:
//
//   - every way a source nests reaches the limit, is told so once
//     (OAK-P1008), and stops the parser, on a stack a fraction of the one a
//     process has (TestNestingLimit);
//   - the limit is where the constant says, and a source at it parses
//     (TestNestingAtTheLimit);
//   - what stands in a row is not nesting, a line of operators as little as
//     the statements after an early return, and has a limit of its own
//     (TestWhatStandsInARowIsNotNesting, TestRunLimit,
//     TestRunsAreHeldToTheirLimit and the two tests after it);
//   - the tree the parser returns is no deeper than the limits allow,
//     whatever the source (TestTreeDepthIsBounded, and FuzzParse);
//   - a file of nothing but errors is told about MaxSyntaxErrors of them
//     (TestSyntaxErrorLimit).

// stackBound is the stack the parser is held to in the tests of nesting:
// 16 MiB, one thirty-second of what a goroutine's stack can grow to. The
// parser's deepest production takes about a kilobyte for a level of
// nesting.
const stackBound = 16 << 20

// treeBound is the deepest tree the parser returns for a source in which
// nothing stands in a long row: treeLevels nodes for each level of nesting,
// under the node of the program.
const treeBound = treeLevels*MaxNestingDepth + 1

// runTreeBound is the deepest tree the parser returns for any source: what
// stands in a row makes the tree returnLevels times MaxReturnChain nodes
// deeper at most, and what stands at the end of a run of early returns
// nests as deep as anything may.
const runTreeBound = returnLevels*MaxReturnChain + treeLevels*MaxNestingDepth + treeBound

// inMain puts statements into a function body.
func inMain(body string) string {
	return "main: (): i32 {\n" + body + "\n  0\n}\n"
}

func repeat(unit string, n int) string { return strings.Repeat(unit, n) }

// A nesting is one way a source puts a construct inside itself, n times.
// The ones marked whole are well-formed at every n: the only diagnostic
// they can raise is the limit. The others are the hostile inputs of the
// review, which are cut short or malformed, and raise syntax errors of
// their own on the way.
type nesting struct {
	name  string
	whole bool
	build func(n int) string
}

var nestings = []nesting{
	// One production inside itself.
	{"parentheses", true, func(n int) string { return inMain("  x: u32 = " + repeat("(", n) + "1" + repeat(")", n)) }},
	{"blocks", true, func(n int) string { return inMain("  " + repeat("{", n) + " " + repeat("}", n)) }},
	{"unsafe blocks", true, func(n int) string { return inMain("  " + repeat("unsafe { ", n) + repeat("}", n)) }},
	{"order blocks", true, func(n int) string { return inMain("  " + repeat("order tree { ", n) + repeat("}", n)) }},
	{"loops", true, func(n int) string { return inMain("  " + repeat("while c { ", n) + repeat("}", n)) }},
	{"modules", true, func(n int) string { return repeat("module m { ", n) + repeat("}", n) + "\n" }},
	{"negations", true, func(n int) string { return inMain("  x: i32 = " + repeat("-", n) + "1") }},
	{"complements", true, func(n int) string { return inMain("  x: Bool = " + repeat("!", n) + "true") }},
	{"address-of", true, func(n int) string { return inMain("  x := " + repeat("& ", n) + "y") }},
	{"bitwise complements", true, func(n int) string { return inMain("  x := " + repeat("^", n) + "y") }},
	{"propagations", true, func(n int) string { return inMain("  x := " + repeat("try ", n) + "f()") }},
	{"array literals", true, func(n int) string { return inMain("  x := " + repeat("[", n) + "1" + repeat("]", n)) }},
	{"record literals", true, func(n int) string { return inMain("  x := " + repeat("{a: ", n) + "1" + repeat("}", n)) }},
	{"typed record literals", true, func(n int) string { return inMain("  x := " + repeat("P { a: ", n) + "1" + repeat(" }", n)) }},
	{"call arguments", true, func(n int) string { return inMain("  x := " + repeat("f(", n) + "1" + repeat(")", n)) }},
	{"indexes", true, func(n int) string { return inMain("  x := " + repeat("a[", n) + "1" + repeat("]", n)) }},
	{"slice bounds", true, func(n int) string { return inMain("  x := " + repeat("a[1:", n) + "1" + repeat("]", n)) }},
	{"variant payloads", true, func(n int) string { return inMain("  x := " + repeat(".Some(", n) + "1" + repeat(")", n)) }},
	{"type arguments of a call", true, func(n int) string { return inMain("  x := " + repeat("f[", n) + "u8" + repeat("]", n) + "()") }},
	{"conditionals in the first branch", true, func(n int) string { return inMain("  x := " + repeat("a ? (", n) + "1" + repeat(") | 1", n)) }},
	{"conditionals in the second branch", true, func(n int) string { return inMain("  x := " + repeat("a ? 1 | ", n) + "1") }},
	{"conditionals with block branches", true, func(n int) string { return inMain("  " + repeat("a ? { ", n) + repeat("}", n)) }},
	{"matches in an arm", true, func(n int) string { return inMain("  x := " + repeat("v ? | 1 => ", n) + "0") }},
	{"braced matches", true, func(n int) string { return inMain("  x := " + repeat("v ? { | _ => ", n) + "1" + repeat(" }", n)) }},
	{"function literals", true, func(n int) string { return inMain("  x := " + repeat("fn() { y := ", n) + "0" + repeat(" }", n)) }},
	{"quantifiers", true, func(n int) string {
		return inMain("  x := " + repeat("forall (i: u8) { ", n) + "true" + repeat(" }", n))
	}},
	{"variant patterns", true, func(n int) string {
		return inMain("  x := v ? | " + repeat(".Some(", n) + "y" + repeat(")", n) + " => 1 | _ => 2")
	}},
	{"slice types", true, func(n int) string { return "x: " + repeat("[]", n) + "u8\n" }},
	{"array types", true, func(n int) string { return "x: " + repeat("[2]", n) + "u8\n" }},
	{"typed array literals", true, func(n int) string { return inMain("  x := " + repeat("[1]", n) + "u8{}") }},
	{"generic types", true, func(n int) string { return "x: " + repeat("Option[", n) + "u8" + repeat("]", n) + "\n" }},
	{"function type parameters", true, func(n int) string { return "x: " + repeat("(", n) + "u8" + repeat(") -> u8", n) + "\n" }},
	{"function type results", true, func(n int) string { return "x: " + repeat("(u8) -> ", n) + "u8\n" }},
	{"record types", true, func(n int) string { return "T: type = " + repeat("{ a: ", n) + "u8" + repeat(" }", n) + "\n" }},
	{"struct types", true, func(n int) string { return "x: " + repeat("struct { a: ", n) + "u8" + repeat(" }", n) + "\n" }},
	{"variant payload types", true, func(n int) string { return "T: type = A: " + repeat("(", n) + "u8" + repeat(")", n) + "\n" }},
	{"pub markers", true, func(n int) string { return repeat("pub ", n) + "x: u32 = 1\n" }},
	{"operator markers", true, func(n int) string {
		return repeat("operator(+) ", n) + "add: (a: i32, b: i32): i32 = a\n"
	}},

	// The inputs of the review: cut short, or malformed at every level.
	{"open parentheses", false, func(n int) string { return repeat("(", n) }},
	{"open brackets", false, func(n int) string { return repeat("[", n) }},
	{"open braces", false, func(n int) string { return repeat("{", n) }},
	{"open function literals", false, func(n int) string { return "x := " + repeat("fn(", n) + "\n" }},
	{"function literals as arguments", false, func(n int) string { return "x := " + repeat("fn(", n) + repeat(")", n) + "\n" }},
	{"open annotations", false, func(n int) string { return repeat("a: (", n) + "\n" }},
	{"open struct types", false, func(n int) string { return "x: " + repeat("struct { a: ", n) + "\n" }},
	{"open conditionals", false, func(n int) string { return inMain("  x := " + repeat("a ? ", n) + "1") }},
	{"conditionals with a third branch", false, func(n int) string { return inMain("  x := " + repeat("a ? ", n) + "1" + repeat(" | 1", n)) }},
	{"nested defers", false, func(n int) string { return inMain("  " + repeat("defer ", n) + "f()") }},
}

// parseLimited parses input with the limits given, through the layout
// normalizer or over the raw tokens.
func parseLimited(input string, normalize bool, maxDepth, maxErrors int) (*ast.Program, *Parser) {
	var src token.Source = scanner.New(input)
	if normalize {
		src = layout.New(src)
	}
	p := New(src)
	p.maxDepth, p.maxErrors = maxDepth, maxErrors
	return p.ParseProgram(), p
}

// treeHeight is the number of nodes on the longest path of a tree, and
// whether that is more than bound.
func treeHeight(root ast.Node, bound int) (height int, over bool) {
	measure := treeMeasure{limit: bound, seen: map[uintptr]int{}}
	height = measure.height(reflect.ValueOf(root), 0)
	return height, measure.passed
}

// nestingLimits returns the diagnostics that report the nesting limit.
func nestingLimits(diagnostics []*diagnostic.Diagnostic) []*diagnostic.Diagnostic {
	var found []*diagnostic.Diagnostic
	for _, d := range diagnostics {
		if d.Code == CodeNestingLimit {
			found = append(found, d)
		}
	}
	return found
}

// withStack runs f on a stack no larger than stackBound. A Go stack
// overflow cannot be recovered, so a parser that recurses without a bound
// ends the test binary here, with the production that overflowed on top of
// the trace.
func withStack(f func()) {
	previous := debug.SetMaxStack(stackBound)
	defer debug.SetMaxStack(previous)
	f()
}

// TestNestingLimit nests each construct ten times as deep as the limit. The
// parser reports the limit once, at a token of the source, reports nothing
// after it, and returns a tree that is whole and no deeper than the bound.
// The inputs of the review, which raise errors of their own before they
// are deep, are held to the limits together.
func TestNestingLimit(t *testing.T) {
	const units = 10 * MaxNestingDepth
	for _, nesting := range nestings {
		t.Run(nesting.name, func(t *testing.T) {
			input := nesting.build(units)
			lines := strings.Count(input, "\n")
			for _, normalize := range []bool{true, false} {
				var (
					program *ast.Program
					p       *Parser
				)
				withStack(func() { program, p = parseInput(input, normalize) })
				label := fmt.Sprintf("layout=%v", normalize)
				diagnostics := p.Diagnostics()
				limits := nestingLimits(diagnostics)
				if nesting.whole {
					if len(diagnostics) != 1 || len(limits) != 1 {
						t.Errorf("%s: want the nesting limit and nothing else, got %d diagnostic(s):%s", label, len(diagnostics), firstDiagnostics(diagnostics))
						continue
					}
				} else if len(limits) > 1 || len(diagnostics) > MaxSyntaxErrors {
					t.Errorf("%s: want at most one nesting limit and %d errors, got %d and %d:%s", label, MaxSyntaxErrors, len(limits), len(diagnostics), firstDiagnostics(diagnostics))
					continue
				}
				for _, d := range limits {
					start := d.Range.Start
					if !d.HasPosition() || start.Line < 0 || start.Line > lines {
						t.Errorf("%s: the limit is reported at %d:%d, outside a source of %d lines", label, start.Line+1, start.Character+1, lines+1)
					}
					if !strings.Contains(d.Message, fmt.Sprint(MaxNestingDepth)) {
						t.Errorf("%s: the message does not give the limit: %s", label, d.Message)
					}
				}
				if program == nil {
					t.Fatalf("%s: no program", label)
				}
				if height, over := treeHeight(program, treeBound); over {
					t.Errorf("%s: the tree is deeper than %d nodes", label, treeBound)
				} else if printed := treePrints(program); printed != nil {
					t.Errorf("%s: String() on a tree %d nodes deep panics: %v", label, height, printed)
				}
			}
		})
	}
}

func firstDiagnostics(diagnostics []*diagnostic.Diagnostic) string {
	var out strings.Builder
	for i, d := range diagnostics {
		if i == 4 {
			fmt.Fprintf(&out, "\n  ... and %d more", len(diagnostics)-i)
			break
		}
		text := d.PlainText()
		if len(text) > 200 {
			text = text[:200] + "..."
		}
		out.WriteString("\n  " + text)
	}
	return out.String()
}

// TestNestingAtTheLimit finds, for each well-formed nesting, the deepest
// source the parser accepts: that source raises nothing, one unit more
// raises the limit and nothing else, and the count is where the constant
// puts it. A unit is between one level (a parenthesis, an operator, a
// marker) and four (a braced match in an arm of a braced match).
func TestNestingAtTheLimit(t *testing.T) {
	for _, nesting := range nestings {
		if !nesting.whole {
			continue
		}
		t.Run(nesting.name, func(t *testing.T) {
			accepted := func(n int) bool {
				_, p := parseInput(nesting.build(n), true)
				return len(nestingLimits(p.Diagnostics())) == 0
			}
			// The deepest accepted count, by bisection: acceptance is
			// monotone in the count.
			low, high := 0, MaxNestingDepth+1
			if accepted(high) {
				t.Fatalf("%d units are accepted: the limit is not reached", high)
			}
			for low+1 < high {
				if middle := (low + high) / 2; accepted(middle) {
					low = middle
				} else {
					high = middle
				}
			}
			if low < MaxNestingDepth/(treeLevels+1) || low > MaxNestingDepth {
				t.Errorf("the deepest accepted source has %d units; the limit is %d levels", low, MaxNestingDepth)
			}
			for _, normalize := range []bool{true, false} {
				program, p := parseInput(nesting.build(low), normalize)
				if len(p.Diagnostics()) != 0 {
					t.Errorf("layout=%v: %d units, the deepest accepted, raise:%s", normalize, low, firstDiagnostics(p.Diagnostics()))
				}
				if missing := missingChildren(program); len(missing) != 0 {
					t.Errorf("layout=%v: %d units parse to an incomplete tree: %s", normalize, low, strings.Join(missing, "; "))
				}
				if _, over := treeHeight(program, treeBound); over {
					t.Errorf("layout=%v: %d units parse to a tree deeper than %d nodes", normalize, low, treeBound)
				}
				_, p = parseInput(nesting.build(low+1), normalize)
				if diagnostics := p.Diagnostics(); len(diagnostics) != 1 || len(nestingLimits(diagnostics)) != 1 {
					t.Errorf("layout=%v: %d units, one more than accepted, want the limit and nothing else, got:%s", normalize, low+1, firstDiagnostics(diagnostics))
				}
			}
		})
	}
}

// A run is what a source writes in a row and the tree holds one inside
// another: the operators of a line, which the parser reads in a loop, and
// the statements after an early return, which the lowering puts into the
// branch that did not return (return.go). None of it is nesting the source
// wrote. nodes is what one more term of the run puts on a path of the tree.
type run struct {
	name  string
	nodes int
	build func(n int) string
}

// guardClauses is a function of n guard clauses one after another.
func guardClauses(n int) string {
	return "f: (c: Bool): i32 {\n" + repeat("  c ? { return 1 } | {}\n", n) + "  0\n}\n"
}

// sum is a line of n additions.
func sum(n int) string { return inMain("  x := " + repeat("1 + ", n) + "1") }

// lines are the runs the parser builds as it reads: each operator, call,
// access and argument holds what stands on its left.
var lines = []run{
	{"sums", 1, sum},
	{"logical chains", 1, func(n int) string { return inMain("  x := " + repeat("a && ", n) + "a") }},
	{"comparisons", 1, func(n int) string { return inMain("  x := " + repeat("a == ", n) + "a") }},
	{"field accesses", 1, func(n int) string { return inMain("  x := a" + repeat(".a", n)) }},
	{"calls of calls", 1, func(n int) string { return inMain("  x := f" + repeat("()", n)) }},
	{"indexes of indexes", 1, func(n int) string { return inMain("  x := a" + repeat("[0]", n)) }},
	{"pipelines", 1, func(n int) string { return inMain("  x := a" + repeat(" |> f", n)) }},
	{"matches of matches", 1, func(n int) string { return inMain("  x := a" + repeat(" ? { | _ => 1 }", n)) }},
	{"type arguments in a call", 1, func(n int) string { return inMain("  x := f[" + repeat("u8, ", n) + "u8]()") }},
	{"type arguments in a type", 1, func(n int) string { return "x: T[" + repeat("u8, ", n) + "u8]\n" }},
	{"intersections", 1, func(n int) string { return "x: " + repeat("A & ", n) + "A\n" }},
	{"constraints", 1, func(n int) string { return "f[T: " + repeat("A & ", n) + "A]: (x: T): T = x\n" }},
}

// returnChains are the runs the lowering of early returns builds.
var returnChains = []run{
	{"guard clauses", returnLevels, guardClauses},
	{"guard clauses of one branch", returnLevels, func(n int) string {
		return "f: (c: Bool): i32 {\n" + repeat("  c ? { return 1 }\n", n) + "  0\n}\n"
	}},
	// A return inside a loop leaves a guard clause behind the loop.
	{"returns out of loops", returnLevels, func(n int) string {
		return "f: (c: Bool): i32 {\n" + repeat("  while c { return 1 }\n", n) + "  0\n}\n"
	}},
	{"returns in the operands of a call", returnLevels, func(n int) string {
		return "f: (c: Bool): i32 {\n  g(" + repeat("c ? { return 1 } | { 2 }, ", n) + "0)\n}\n"
	}},
	{"returns in the elements of an array", returnLevels, func(n int) string {
		return "f: (c: Bool): i32 {\n  x := [" + repeat("c ? { return 1 } | { g() }, ", n) + "g()]\n  0\n}\n"
	}},
}

// runs are both kinds.
var runs = append(append([]run{}, lines...), returnChains...)

// runStack is the stack the parser is held to where it reads a run as long
// as the limit allows: 128 MiB, a quarter of what a goroutine's stack can
// grow to. The lowering of early returns descends once for each return of
// a chain and takes about two kilobytes for it; a line of operators costs
// the parser no stack.
const runStack = 128 << 20

func withRunStack(f func()) {
	previous := debug.SetMaxStack(runStack)
	defer debug.SetMaxStack(previous)
	f()
}

// parseRuns parses input with the limit on nesting set to levels and the
// two limits on what stands in a row to nodes of the tree: that many
// operators, and as many early returns as put what follows them that deep.
func parseRuns(input string, levels, nodes int) (*ast.Program, *Parser) {
	p := New(layout.New(scanner.New(input)))
	p.maxDepth, p.maxRun, p.maxReturnChain = levels, nodes, nodes/returnLevels
	return p.ParseProgram(), p
}

// nestingLevels is the number of levels a source nests: the smallest
// nesting limit it parses under.
func nestingLevels(t *testing.T, source string) int {
	t.Helper()
	nests := func(limit int) bool {
		_, p := parseLimited(source, true, limit, MaxSyntaxErrors)
		return len(nestingLimits(p.Diagnostics())) == 0
	}
	low, high := 0, MaxNestingDepth
	if !nests(high) {
		t.Fatalf("the source does not parse under the nesting limit")
	}
	for low+1 < high {
		if middle := (low + high) / 2; nests(middle) {
			high = middle
		} else {
			low = middle
		}
	}
	return high
}

// What stands in a row is not nested: the terms of a line of operators,
// the statements of a function, the operands of a call and the elements of
// a list are flat in the source, however deep a tree the grammar or the
// lowering of early returns makes of them. A run ten times as long as the
// nesting limit is deep raises nothing, parses to a whole tree, and nests
// exactly as many levels as a run of ten.
func TestWhatStandsInARowIsNotNesting(t *testing.T) {
	const units = 10 * MaxNestingDepth
	for _, run := range runs {
		t.Run(run.name, func(t *testing.T) {
			input := run.build(units)
			for _, normalize := range []bool{true, false} {
				var (
					program *ast.Program
					p       *Parser
				)
				withRunStack(func() { program, p = parseInput(input, normalize) })
				if diagnostics := p.Diagnostics(); len(diagnostics) != 0 {
					t.Fatalf("layout=%v: a run of %d raises:%s", normalize, units, firstDiagnostics(diagnostics))
				}
				if missing := missingChildren(program); len(missing) != 0 {
					t.Errorf("layout=%v: a run of %d parses to an incomplete tree: %s", normalize, units, strings.Join(missing, "; "))
				}
				// Each term of the run puts what it holds as many nodes
				// down as the run says, and no more.
				height, _ := treeHeight(program, runTreeBound)
				if height < run.nodes*units || height > run.nodes*units+treeLevels*8 {
					t.Errorf("layout=%v: a run of %d parses to a tree %d nodes deep, want %d for each", normalize, units, height, run.nodes)
				}
			}
			// A run of ten nests a handful of levels, and the long run
			// parses under a nesting limit of exactly as many.
			levels := nestingLevels(t, run.build(10))
			if levels > 8 {
				t.Errorf("a run of 10 nests %d levels", levels)
			}
			if _, p := parseLimited(input, true, levels, MaxSyntaxErrors); len(p.Diagnostics()) != 0 {
				t.Errorf("a run of 10 nests %d levels and a run of %d nests more: the length of a run is not nesting:%s", levels, units, firstDiagnostics(p.Diagnostics()))
			}
			if _, p := parseLimited(input, true, levels-1, MaxSyntaxErrors); len(nestingLimits(p.Diagnostics())) != 1 {
				t.Errorf("a run of %d parses under a nesting limit of %d, one level fewer than a run of 10 nests", units, levels-1)
			}
		})
	}
}

// TestRunLimit: what stands in a row has limits of its own, because every
// pass behind the parser descends the tree it makes by recursion. A line
// of MaxOperatorChain operators raises nothing and one more is one error
// at the operator; MaxReturnChain guard clauses one after another raise
// nothing, and one more is refused at the first clause that stands too
// deep, the same one however many follow it, with the body of the function
// emptied: no pass is handed the tree the lowering would have made of it.
func TestRunLimit(t *testing.T) {
	var (
		program *ast.Program
		p       *Parser
	)
	withRunStack(func() { program, p = parseInput(sum(MaxOperatorChain), true) })
	if diagnostics := p.Diagnostics(); len(diagnostics) != 0 {
		t.Fatalf("a line of %d operators raises:%s", MaxOperatorChain, firstDiagnostics(diagnostics))
	}
	if height, over := treeHeight(program, runTreeBound); over || height < MaxOperatorChain {
		t.Errorf("a line of %d operators parses to a tree %d nodes deep (deeper than %d: %v)", MaxOperatorChain, height, runTreeBound, over)
	}
	for _, n := range []int{MaxOperatorChain + 1, 2 * MaxOperatorChain} {
		withRunStack(func() { program, p = parseInput(sum(n), true) })
		diagnostics := p.Diagnostics()
		if len(diagnostics) != 1 || len(nestingLimits(diagnostics)) != 1 {
			t.Fatalf("a line of %d operators: want the limit and nothing else, got:%s", n, firstDiagnostics(diagnostics))
		}
		// The line is line 2: `  x := `, then a term of four characters
		// for each operator, which stands third in it.
		start := diagnostics[0].Range.Start
		if want := 7 + 4*MaxOperatorChain + 2; start.Line != 1 || start.Character != want {
			t.Errorf("a line of %d operators: the limit is reported at %d:%d, want 2:%d", n, start.Line+1, start.Character+1, want+1)
		}
		if message := diagnostics[0].Message; !strings.Contains(message, "follow one another") || !strings.Contains(message, fmt.Sprint(MaxOperatorChain)) {
			t.Errorf("a line of %d operators: the message does not say what stands in a row, or how much may: %s", n, message)
		}
		if _, over := treeHeight(program, runTreeBound); over {
			t.Errorf("a line of %d operators parses to a tree deeper than %d nodes", n, runTreeBound)
		}
	}

	withRunStack(func() { program, p = parseInput(guardClauses(MaxReturnChain), true) })
	if diagnostics := p.Diagnostics(); len(diagnostics) != 0 {
		t.Fatalf("%d guard clauses raise:%s", MaxReturnChain, firstDiagnostics(diagnostics))
	}
	if height, over := treeHeight(program, runTreeBound); over || height < returnLevels*MaxReturnChain {
		t.Errorf("%d guard clauses parse to a tree %d nodes deep (deeper than %d: %v), want %d for each", MaxReturnChain, height, runTreeBound, over, returnLevels)
	}
	for _, n := range []int{MaxReturnChain + 1, MaxReturnChain + 2, 2 * MaxReturnChain} {
		withRunStack(func() { program, p = parseInput(guardClauses(n), true) })
		diagnostics := p.Diagnostics()
		if len(diagnostics) != 1 || len(nestingLimits(diagnostics)) != 1 {
			t.Fatalf("%d guard clauses: want the limit and nothing else, got:%s", n, firstDiagnostics(diagnostics))
		}
		// Clause k is on line k+1, and the first that stands too deep is
		// the one after the last the limit allows.
		if line := diagnostics[0].Range.Start.Line + 1; line != MaxReturnChain+2 {
			t.Errorf("%d guard clauses: the limit is reported on line %d, want line %d", n, line, MaxReturnChain+2)
		}
		if message := diagnostics[0].Message; !strings.Contains(message, "early returns") || !strings.Contains(message, fmt.Sprint(MaxReturnChain)) {
			t.Errorf("%d guard clauses: the message does not say what nests, or how far it may: %s", n, message)
		}
		function, isFunction := program.Statements[0].(*ast.FunctionStatement)
		if !isFunction {
			t.Fatalf("%d guard clauses: the tree holds %T", n, program.Statements[0])
		}
		if body, isBlock := function.Body.(*ast.BlockExpression); !isBlock || len(body.Block.Statements) != 0 {
			t.Errorf("%d guard clauses: the body of the function is not emptied: %T", n, function.Body)
		}
	}
}

// TestRunsAreHeldToTheirLimit holds every kind of run to the limit, with
// the limit set low so that the counts are small: each has a longest run
// that raises nothing, one term more raises the limit once and nothing
// else, and no tree is deeper than the run and the nesting together allow.
func TestRunsAreHeldToTheirLimit(t *testing.T) {
	const nodes = 320
	bound := nodes + treeLevels*MaxNestingDepth + treeBound
	for _, run := range runs {
		t.Run(run.name, func(t *testing.T) {
			accepted := func(n int) bool {
				_, p := parseRuns(run.build(n), MaxNestingDepth, nodes)
				return len(p.Diagnostics()) == 0
			}
			low, high := 0, 2*nodes
			if accepted(high) {
				t.Fatalf("a run of %d is accepted under a limit of %d nodes", high, nodes)
			}
			for low+1 < high {
				if middle := (low + high) / 2; accepted(middle) {
					low = middle
				} else {
					high = middle
				}
			}
			// A line holds one term for each node of the limit, give or
			// take the first argument of a list of type arguments, which
			// is not one of the run, and the call the list stands in,
			// which is. A guard clause is returnLevels nodes. The
			// operands of a call and the elements of an array are counted
			// where the lowering first puts them, eight nodes down, three
			// of which it splices away when it is done.
			most, least := nodes/run.nodes, nodes/run.nodes
			if run.nodes == 1 {
				most, least = most+1, least-2
			} else {
				least = nodes / 8
			}
			if low < least || low > most {
				t.Errorf("the longest run accepted under a limit of %d nodes is %d, want between %d and %d", nodes, low, least, most)
			}
			for _, n := range []int{low + 1, 10 * nodes, 100 * nodes} {
				program, p := parseRuns(run.build(n), MaxNestingDepth, nodes)
				diagnostics := p.Diagnostics()
				if len(diagnostics) != 1 || len(nestingLimits(diagnostics)) != 1 {
					t.Fatalf("a run of %d under a limit of %d nodes: want the limit and nothing else, got:%s", n, nodes, firstDiagnostics(diagnostics))
				}
				if height, over := treeHeight(program, bound); over {
					t.Errorf("a run of %d under a limit of %d nodes parses to a tree deeper than %d nodes", n, nodes, bound)
				} else if printed := treePrints(program); printed != nil {
					t.Errorf("a run of %d: String() on a tree %d nodes deep panics: %v", n, height, printed)
				}
			}
		})
	}
}

// The limit on early returns is on the tree of a whole function, with the
// functions in it, a literal or a function declared inside the body: one
// at the end of a chain of returns stands as deep as the chain, and its
// own returns chain below that. Each body here is within the limit by
// itself; the tree of all of them is held to it when the outermost is
// measured (return_depth.go).
func TestReturnChainsOfNestedFunctionsAreMeasuredTogether(t *testing.T) {
	const chain = 64
	nodes := returnLevels * chain
	bound := nodes + treeLevels*MaxNestingDepth + treeBound
	for _, inner := range []struct{ name, open string }{
		{"function literals", "  g := fn(c: Bool): i32 {\n"},
		{"functions declared inside a body", "  g: (c: Bool): i32 {\n"},
	} {
		t.Run(inner.name, func(t *testing.T) {
			nested := func(functions int) string {
				var source strings.Builder
				source.WriteString("f: (c: Bool): i32 {\n" + repeat("  c ? { return 1 } | {}\n", chain))
				for i := 0; i < functions; i++ {
					source.WriteString(inner.open + repeat("  c ? { return 1 } | {}\n", chain))
				}
				source.WriteString(repeat("  0\n}\n", functions+1))
				return source.String()
			}
			// The chain of one body is as many nodes as the limit, and the
			// measure allows a body that and treeLevels nodes for each
			// level of nesting.
			fits := treeLevels * MaxNestingDepth / nodes
			if _, p := parseRuns(nested(fits-1), MaxNestingDepth, nodes); len(p.Diagnostics()) != 0 {
				t.Fatalf("%d functions, each at the end of a chain of %d returns, raise:%s", fits-1, chain, firstDiagnostics(p.Diagnostics()))
			}
			for _, functions := range []int{fits + 2, 4 * fits} {
				program, p := parseRuns(nested(functions), MaxNestingDepth, nodes)
				diagnostics := p.Diagnostics()
				if len(diagnostics) != 1 || len(nestingLimits(diagnostics)) != 1 || !strings.Contains(diagnostics[0].Message, "early returns") {
					t.Fatalf("%d functions: want the limit and nothing else, got:%s", functions, firstDiagnostics(diagnostics))
				}
				if _, over := treeHeight(program, bound); over {
					t.Errorf("%d functions parse to a tree deeper than %d nodes", functions, bound)
				}
			}
		})
	}
}

// The two kinds of run are counted in two places, a line of operators as
// the parser reads it and a chain of returns as it is lowered, and one may
// stand on the other: a function literal that returns early is an operand
// like any other. Where it is the first term of a long line the line's
// operators are all above it, and the tree is as deep as the two together,
// each within the limit by itself. The file is held to the limit as a
// whole (holdRunsTogether). Where the literal is the last term of the line
// only one operator is above it, and the file is within the limit.
func TestRunsOfBothKindsAreHeldTogether(t *testing.T) {
	const (
		levels = 32
		nodes  = 400
		chain  = 70  // guard clauses: 350 nodes
		line   = 390 // operators
	)
	bound := nodes + 2*treeLevels*levels + 1
	literal := "(fn(c: Bool): i32 {\n" + repeat("  c ? { return 1 } | {}\n", chain) + "  0\n})"
	under := inMain("  x := " + literal + repeat(" + 1", line))
	beside := inMain("  x := 1" + repeat(" + 1", line-1) + " + " + literal)

	program, p := parseRuns(beside, levels, nodes)
	if diagnostics := p.Diagnostics(); len(diagnostics) != 0 {
		t.Fatalf("a chain of %d returns beside a line of %d operators raises:%s", chain, line, firstDiagnostics(diagnostics))
	}
	if height, over := treeHeight(program, bound); over || height < line {
		t.Errorf("a chain of %d returns beside a line of %d operators parses to a tree %d nodes deep (deeper than %d: %v)", chain, line, height, bound, over)
	}

	program, p = parseRuns(under, levels, nodes)
	diagnostics := p.Diagnostics()
	if len(diagnostics) != 1 || len(nestingLimits(diagnostics)) != 1 {
		t.Fatalf("a chain of %d returns under a line of %d operators: want the limit and nothing else, got:%s", chain, line, firstDiagnostics(diagnostics))
	}
	if height, over := treeHeight(program, bound); over || height < line {
		t.Errorf("a chain of %d returns under a line of %d operators is left as a tree %d nodes deep (deeper than %d: %v)", chain, line, height, bound, over)
	}
}

// A string literal split over any number of lines is one literal
// (docs/spec/10-syntax.md section 2a): the parser folds each `+` as it
// reads it, so the pieces nest nothing and no count of them is the limit.
func TestJoinedStringLiteralsNestNothing(t *testing.T) {
	const pieces = 20 * MaxNestingDepth
	input := inMain("  x: string = " + repeat("\"a\" +\n    ", pieces) + "\"a\"")
	program, p := parseInput(input, true)
	if diagnostics := p.Diagnostics(); len(diagnostics) != 0 {
		t.Fatalf("%d joined literals raise:%s", pieces+1, firstDiagnostics(diagnostics))
	}
	if height, _ := treeHeight(program, treeBound); height > 8 {
		t.Fatalf("%d joined literals parse to a tree %d nodes deep, want one literal", pieces+1, height)
	}
}

// TestTreeDepthIsBounded holds the parser to the bound it gives the passes
// behind it, on every Oak file of the repository. A file that nests n
// levels and whose longest run is c nodes parses to a tree of at most
// treeLevels times n and c nodes under its root, and where a function of
// it returns early the statements at the end of its returns may nest as
// deep again. n and c are found as the smallest limits the file parses
// under. The files that stand at a limit or past it are the cases about
// the limits (regressions/cases/post-review/d30-*); every other file is
// far below.
func TestTreeDepthIsBounded(t *testing.T) {
	deepest, deepestHeight, longestRun, aboutTheLimit := 0, 0, 0, 0
	for index, source := range fuzzseed.Sources(t, 1<<20) {
		nests := func(limit int) bool {
			_, p := parseRuns(source, limit, MaxOperatorChain)
			return len(nestingLimits(p.Diagnostics())) == 0
		}
		runs := func(nodes int) bool {
			_, p := parseRuns(source, MaxNestingDepth, nodes)
			return len(nestingLimits(p.Diagnostics())) == 0
		}
		if !nests(MaxNestingDepth) {
			// Past a limit: the tree is what the parser had read.
			program, _ := parseInput(source, true)
			if _, over := treeHeight(program, runTreeBound); over {
				t.Errorf("source %d is past a limit and parses to a tree deeper than %d nodes", index, runTreeBound)
			}
			aboutTheLimit++
			continue
		}
		limit := 8
		for limit < MaxNestingDepth && !nests(limit) {
			limit = min(2*limit, MaxNestingDepth)
		}
		for low := limit / 2; low+1 < limit; {
			if middle := (low + limit) / 2; nests(middle) {
				limit = middle
			} else {
				low = middle
			}
		}
		if limit == 8 {
			for limit > 1 && nests(limit-1) {
				limit--
			}
		}
		nodes := 0
		if !runs(0) {
			low := 0
			for nodes = 1; !runs(nodes); nodes *= 2 {
				low = nodes
			}
			for low+1 < nodes {
				if middle := (low + nodes) / 2; runs(middle) {
					nodes = middle
				} else {
					low = middle
				}
			}
		}
		program, p := parseRuns(source, limit, nodes)
		if len(nestingLimits(p.Diagnostics())) != 0 {
			t.Errorf("source %d nests %d levels and its longest run is %d nodes, and it does not parse under the two together:%s", index, limit, nodes, firstDiagnostics(p.Diagnostics()))
			continue
		}
		height, _ := treeHeight(program, 1<<30)
		allowed := treeLevels*limit + nodes
		if p.loweredHeights != nil {
			allowed += treeLevels * limit
		}
		if height-1 > allowed {
			t.Errorf("source %d nests %d levels, its longest run is %d nodes, and it parses to a tree %d nodes deep, more than %d", index, limit, nodes, height-1, allowed)
		}
		longestRun = max(longestRun, nodes)
		if limit == MaxNestingDepth {
			aboutTheLimit++
		} else if limit > deepest {
			deepest, deepestHeight = limit, height-1
		}
	}
	// How far the limits stand above what the repository's own sources
	// need: the numbers they were chosen against.
	t.Logf("the deepest source of the repository nests %d levels, in a tree %d nodes deep; the longest run in one is %d nodes; %d sources are cases at the nesting limit or past it", deepest, deepestHeight, longestRun, aboutTheLimit)
}
