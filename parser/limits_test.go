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
// tests hold four things:
//
//   - every way a source nests reaches the limit, is told so once
//     (OAK-P1008), and stops the parser, on a stack a fraction of the one a
//     process has (TestNestingLimit);
//   - the limit is where the constant says, and a source at it parses
//     (TestNestingAtTheLimit);
//   - the tree the parser returns is no deeper than the limit allows,
//     whatever the source (TestTreeDepthIsBounded, and FuzzParse);
//   - a file of nothing but errors is told about MaxSyntaxErrors of them
//     (TestSyntaxErrorLimit).

// stackBound is the stack the parser is held to in these tests: 16 MiB,
// one sixty-fourth of what a goroutine may have. The parser's deepest
// production takes about a kilobyte for a level of nesting.
const stackBound = 16 << 20

// treeBound is the deepest tree the parser returns: treeLevels nodes for
// each level of nesting, under the node of the program.
const treeBound = treeLevels*MaxNestingDepth + 1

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

	// A chain: each link holds the chain before it, and the parser builds
	// it in a loop.
	{"sums", true, func(n int) string { return inMain("  x := " + repeat("1 + ", n) + "1") }},
	{"logical chains", true, func(n int) string { return inMain("  x := " + repeat("a && ", n) + "a") }},
	{"comparisons", true, func(n int) string { return inMain("  x := " + repeat("a == ", n) + "a") }},
	{"field accesses", true, func(n int) string { return inMain("  x := a" + repeat(".a", n)) }},
	{"calls of calls", true, func(n int) string { return inMain("  x := f" + repeat("()", n)) }},
	{"indexes of indexes", true, func(n int) string { return inMain("  x := a" + repeat("[0]", n)) }},
	{"pipelines", true, func(n int) string { return inMain("  x := a" + repeat(" |> f", n)) }},
	{"matches of matches", true, func(n int) string { return inMain("  x := a" + repeat(" ? { | _ => 1 }", n)) }},
	{"type arguments in a call", true, func(n int) string { return inMain("  x := f[" + repeat("u8, ", n) + "u8]()") }},
	{"type arguments in a type", true, func(n int) string { return "x: T[" + repeat("u8, ", n) + "u8]\n" }},
	{"intersections", true, func(n int) string { return "x: " + repeat("A & ", n) + "A\n" }},
	{"constraints", true, func(n int) string { return "f[T: " + repeat("A & ", n) + "A]: (x: T): T = x\n" }},

	// A tree the lowering of early returns makes of a flat list
	// (parser/return.go): each return nests what follows it.
	{"early returns", true, func(n int) string {
		return "f: (c: Bool): i32 {\n" + repeat("  c ? { return 1 } | {}\n", n) + "  0\n}\n"
	}},
	{"returns in the operands of a call", true, func(n int) string {
		return "f: (c: Bool): i32 {\n  g(" + repeat("c ? { return 1 } | { 2 }, ", n) + "0)\n}\n"
	}},
	{"returns in the elements of an array", true, func(n int) string {
		return "f: (c: Bool): i32 {\n  x := [" + repeat("c ? { return 1 } | { g() }, ", n) + "g()]\n  0\n}\n"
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
// are deep, are held to the two limits together.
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
// marker) and treeLevels (a guard clause, which the lowering turns into
// four nodes and a statement).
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
// behind it, on every Oak file of the repository: a file that nests n
// levels parses to a tree of at most treeLevels times n nodes under its
// root. n is found as the smallest limit the file parses under.
func TestTreeDepthIsBounded(t *testing.T) {
	deepest, deepestHeight := 0, 0
	for index, source := range fuzzseed.Sources(t, 1<<20) {
		nests := func(limit int) bool {
			_, p := parseLimited(source, true, limit, MaxSyntaxErrors)
			return len(nestingLimits(p.Diagnostics())) == 0
		}
		limit := 8
		for !nests(limit) {
			if limit *= 2; limit > MaxNestingDepth {
				t.Fatalf("source %d does not parse under the limit of %d levels", index, MaxNestingDepth)
			}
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
		program, _ := parseLimited(source, true, limit, MaxSyntaxErrors)
		height, _ := treeHeight(program, 1<<30)
		if height-1 > treeLevels*limit {
			t.Errorf("source %d nests %d levels and parses to a tree %d nodes deep, more than %d for a level", index, limit, height-1, treeLevels)
		}
		if limit > deepest {
			deepest, deepestHeight = limit, height-1
		}
	}
	// The limit stands well above what the repository's own sources need.
	t.Logf("the deepest source of the repository nests %d levels, in a tree %d nodes deep", deepest, deepestHeight)
	if deepest*4 > MaxNestingDepth {
		t.Errorf("a source of the repository nests %d levels: the limit of %d leaves it less than four times that", deepest, MaxNestingDepth)
	}
}
