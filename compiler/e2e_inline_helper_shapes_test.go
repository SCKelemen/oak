package compiler

import (
	"fmt"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// The source inliner (compiler/inline.go; docs/spec/90-backend.md section
// 9, "Inlining as a source transformation") runs on every program a
// code-emitting stage compiles, so it meets every shape a helper's body
// and a call site can take, not only the accessor shapes it was written
// for. The v1 review found it panicking on one of them
// (docs/notes/v1-review-2026-11/diagnostics.md finding 2): an expression
// body that calls a unit helper whose body ends in an assignment.
//
// The tests in this file hold the pass to the class. Each shape is either
// handled, and the inlined program then computes what the interpreter
// computes from the program as written, or the call stays a call. `oak
// vet` judges the program as written and `oak build` the inlined one as
// well, so each test also asks both for their verdict and requires the
// same one.

// shapeModel is the checked program: as written, which is what `oak vet`
// and the interpreter see, or after the source inliner, which is what the
// code-emitting stages hand the backends. A panic in the pipeline fails
// the test that asked instead of ending the package's test binary.
func shapeModel(t *testing.T, source string, inlined bool) (model *SemanticModel, err error) {
	t.Helper()
	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("the compiler panicked (source inliner: %t): %v\n%s", inlined, r, source)
		}
	}()
	comp := New().WithSource("shape.oak", source)
	comp.options.InlineHelpers = inlined
	return comp.Check().Get()
}

// interpretModel calls main() in the interpreter over a checked tree.
func interpretModel(t *testing.T, model *SemanticModel) int64 {
	t.Helper()
	env := object.NewEnvironment()
	env.SetArithmeticWidths(model.TypeChecker.ArithmeticType)
	if e, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		t.Fatalf("interpreter error evaluating program: %s", e.Message)
	}
	result := evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env)
	if e, isErr := result.(*object.Error); isErr {
		t.Fatalf("interpreter error in main(): %s", e.Message)
	}
	integer, ok := result.(*object.Integer)
	if !ok {
		t.Fatalf("main() returned %s", result.Inspect())
	}
	return integer.Value
}

// inlinedCalls counts the calls to callee that the inliner expanded, from
// the decisions the pass reports (source.inline.leaf.v1).
func inlinedCalls(model *SemanticModel, callee string) int {
	total := 0
	for _, remark := range model.Optimizations.Remarks {
		if remark.Transform != OptimizationInlineLeaf {
			continue
		}
		var name string
		var count int
		if _, err := fmt.Sscanf(remark.Message, "inlined %s %d time(s)", &name, &count); err == nil && name == callee {
			total += count
		}
	}
	return total
}

// agreesOnEveryTree checks one valid program four ways: the checker
// accepts it as written and inlined, and the interpreter computes want
// from both trees. It returns the inlined model.
func agreesOnEveryTree(t *testing.T, source string, want int64) *SemanticModel {
	t.Helper()
	written, err := shapeModel(t, source, false)
	if err != nil {
		t.Fatalf("the program as written is rejected: %v\n%s", err, source)
	}
	if got := interpretModel(t, written); got != want {
		t.Fatalf("interpreter = %d, want %d\n%s", got, want, source)
	}
	inlined, err := shapeModel(t, source, true)
	if err != nil {
		t.Fatalf("oak vet accepts the program and the inlined tree is rejected: %v\n%s", err, source)
	}
	if got := interpretModel(t, inlined); got != want {
		t.Fatalf("the inlined tree computes %d, the program as written %d\n%s", got, want, source)
	}
	return inlined
}

// runsOnTheCLane builds the program with the C backend and requires want
// as its exit status.
func runsOnTheCLane(t *testing.T, source string, want int64) {
	t.Helper()
	_, code, abnormal := buildAndRunFrom(t, "shape", New().WithSource("shape.oak", source))
	if abnormal || int64(code) != want {
		t.Fatalf("C exit = %d, abnormal %t, want %d\n%s", code, abnormal, want, source)
	}
}

// unitHelperBody is one shape the body of a unit helper takes. Every
// helper is `bump`, takes `n: i32` and works on the package variable
// `total`.
type unitHelperBody struct {
	name   string
	source string
	// at3 and at0 are what one call adds to total for n = 3 and n = 0.
	at3, at0 int64
	// call marks a body the pass does not splice: every call stays a call.
	call bool
	// lanes runs the body at every site through the C backend as well.
	lanes bool
}

var unitHelperBodies = []unitHelperBody{
	// The review's reproduction (probes2/ice_valid_unit2.oak).
	{name: "assignment", at3: 3, lanes: true, source: `
bump: (n: i32): () {
  total = total + n
}
`},
	// The review's other reproduction (probes2/ice_valid_unit.oak).
	{name: "declaration", source: `
bump: (n: i32): () {
  doubled: i32 = n + n
}
`},
	{name: "element_write", source: `
table: [2]i32 = [2]i32{ 0, 0 }

bump: (n: i32): () {
  table[1] = table[1] + n
}
`},
	{name: "compound_statement", at3: 3, source: `
bump: (n: i32): () {
  {
    total = total + n
  }
}
`},
	// Sibling blocks reuse a name (docs/spec/10-syntax.md section 4c).
	{name: "sibling_blocks", at3: 3, source: `
bump: (n: i32): () {
  {
    step: i32 = n
    total = total + step
  }
  {
    step: i32 = 0
    total = total + step
  }
}
`},
	{name: "unsafe_block", at3: 3, source: `
bump: (n: i32): () {
  unsafe {
    total = total + n
  }
}
`},
	{name: "two_statements", at3: 3, source: `
other: i32 = 0

bump: (n: i32): () {
  total = total + n
  other = other + 1
}
`},
	// A loop is never forced inline (discipline.InlineHelperShape).
	{name: "while", at3: 3, call: true, source: `
bump: (n: i32): () {
  i: i32 = 0
  while i < n {
    total = total + 1
    i = i + 1
  }
}
`},
	{name: "match_statement", at3: 3, at0: -1, source: `
bump: (n: i32): () {
  n > 0 ? { total = total + n } | { total = total - 1 }
}
`},
	{name: "one_armed_match", at3: 3, source: `
bump: (n: i32): () {
  n > 0 ? { total = total + n }
}
`},
	{name: "match_then_assignment", at3: 3, source: `
bump: (n: i32): () {
  n > 0 ? assert(total >= 0) | assert(n == 0)
  total = total + n
}
`},
	// The parser moves a deferred statement to the end of its block
	// (docs/spec/10-syntax.md section 4b); such a body is not spliced.
	{name: "defer", at3: 4, at0: 1, call: true, source: `
bump: (n: i32): () {
  defer total = total + 1
  total = total + n
}
`},
	// The parser lowers an early return to a match that holds the rest of
	// the block (docs/spec/10-syntax.md section 2e).
	{name: "early_return", at3: 3, source: `
bump: (n: i32): () {
  n == 0 ? { return }
  total = total + n
}
`},
	{name: "two_early_returns", at3: 4, at0: 1, source: `
bump: (n: i32): () {
  total = total + 1
  n == 0 ? { return }
  total = total + n
  n == 3 ? { return }
  total = total + 100
}
`},
	// A trailing discard is a statement, never the block's value
	// (docs/spec/10-syntax.md section 2b).
	{name: "discard", at3: 3, source: `
side: (n: i32): i32 {
  total = total + n
  total
}

bump: (n: i32): () {
  _ = side(n)
}
`},
	{name: "trailing_call", at3: 3, source: `
bump: (n: i32): () {
  total = total + n
  assert(total >= 0)
}
`},
	{name: "expression_body", source: `
bump: (n: i32): () = assert(n >= 0)
`},
	{name: "no_result_annotation", at3: 3, source: `
bump: (n: i32) {
  total = total + n
}
`},
	{name: "assigned_parameter", at3: 3, source: `
bump: (n: i32): () {
  n = n + 1
  total = total + n - 1
}
`},
}

// unitHelperSite is one place a call to `bump` stands as a statement.
type unitHelperSite struct {
	name string
	// functions are the declarations main needs besides bump.
	functions string
	// statements are main's, before its result.
	statements string
	// calls are the arguments bump is called with, as the program runs.
	calls []int64
	// call marks a site the pass does not rewrite: the call stays a call.
	call bool
	// lanes runs every body at the site through the C backend as well.
	lanes bool
}

var unitHelperSites = []unitHelperSite{
	{name: "statement", calls: []int64{3, 0}, statements: `
  bump(3)
  bump(0)
`},
	{name: "variable_argument", calls: []int64{3, 0}, statements: `
  k: i32 = 3
  bump(k)
  k = 0
  bump(k)
`},
	// The site of the review's panic: the call is the whole body, so the
	// helper's statements become the body.
	{name: "expression_body", calls: []int64{3, 0}, lanes: true, functions: `
caller: (n: i32): () = bump(n)
`, statements: `
  caller(3)
  caller(0)
`},
	{name: "expression_body_without_annotation", calls: []int64{3}, functions: `
caller: (n: i32) = bump(n)
`, statements: `
  caller(3)
`},
	{name: "expression_body_chain", calls: []int64{3, 0}, functions: `
middle: (n: i32): () = bump(n)
outer: (n: i32): () = middle(n)
`, statements: `
  outer(3)
  outer(0)
`},
	{name: "expression_body_match", calls: []int64{3, 0}, functions: `
pick: (first: Bool): () = first ? bump(3) | bump(0)
`, statements: `
  pick(true)
  pick(false)
`},
	{name: "match_arm", calls: []int64{3}, statements: `
  first: Bool = total == 0
  first ? bump(3) | bump(0)
`},
	{name: "match_arm_block", calls: []int64{3, 0}, statements: `
  first: Bool = total == 0
  first ? {
    bump(3)
    bump(0)
  } | {
    bump(0)
  }
`},
	{name: "loop_body", calls: []int64{3, 3}, statements: `
  i: i32 = 0
  while i < 2 {
    bump(3)
    i = i + 1
  }
`},
	{name: "unsafe_block", calls: []int64{3}, statements: `
  unsafe {
    bump(3)
  }
`},
	{name: "bare_block", calls: []int64{3}, statements: `
  {
    bump(3)
  }
`},
	{name: "end_of_unit_function", calls: []int64{3, 3}, functions: `
twice: (n: i32): () {
  bump(n)
  bump(n)
}
`, statements: `
  twice(3)
`},
	{name: "before_a_result", calls: []int64{3}, functions: `
bumped: (n: i32): i32 {
  bump(n)
  total
}
`, statements: `
  now: i32 = bumped(3)
  assert(now == total)
`},
	{name: "after_an_early_return", calls: []int64{3}, functions: `
guarded: (n: i32): () {
  n < 0 ? { return }
  bump(n)
}
`, statements: `
  guarded(3)
  guarded(0 - 1)
`},
	// A block that holds a deferred statement is left as written.
	{name: "deferred", calls: []int64{3}, call: true, functions: `
later: (n: i32): () {
  defer bump(n)
  total = total + 0
}
`, statements: `
  later(3)
`},
}

func unitHelperProgram(body unitHelperBody, site unitHelperSite) (source string, want int64) {
	want = 20
	for _, n := range site.calls {
		if n == 0 {
			want += body.at0
		} else {
			want += body.at3
		}
	}
	return "total: i32 = 0\n" + body.source + site.functions + "\nmain: (): i32 {" + site.statements + "  total + 20\n}\n", want
}

// Every body a unit helper can have, called from every place a call
// stands as a statement. The helper's statements take the statement's
// place, whatever the last of them is; a body with a loop or a deferred
// statement, and a call under a deferred statement, stay calls.
func TestInlineUnitHelperShapes(t *testing.T) {
	for _, body := range unitHelperBodies {
		for _, site := range unitHelperSites {
			t.Run(body.name+"/"+site.name, func(t *testing.T) {
				source, want := unitHelperProgram(body, site)
				inlined := agreesOnEveryTree(t, source, want)
				if spliced := inlinedCalls(inlined, "bump") > 0; spliced == (body.call || site.call) {
					t.Fatalf("bump inlined: %t, want %t\n%s", spliced, !spliced, source)
				}
				if body.lanes || site.lanes {
					runsOnTheCLane(t, source, want)
				}
			})
		}
	}
}

// Whole programs on the lanes: the interpreter over both trees and the C
// backend for each, the native backend for four. The first two are the
// review's reproductions as it wrote them; the rest are what a matrix of
// `bump` does not reach: a helper that writes through a span parameter,
// one that takes a record, one that writes a field, one that calls unit
// helpers, calls in the arms of a match over a sum type, and Bool helpers
// used as conditions.
func TestInlineHelperPrograms(t *testing.T) {
	for _, test := range []struct {
		name, source string
		want         int64
		// native builds the program with the native backend as well.
		native bool
	}{
		{name: "review_assignment", native: true, source: `total: i32 = 0

bump: (n: i32): () = {
  total = total + n
}

caller: (n: i32): () = bump(n)

main: (): i32 = {
  caller(3)
  total - 3
}
`},
		{name: "review_declaration", native: true, source: `helper: (n: i32): () = {
  doubled: i32 = n + n
}

caller: (): () = helper(2)

main: (): i32 = {
  caller()
  0
}
`},
		{name: "span_write", native: true, source: `
poke: (s: [*]i32, v: i32): () {
  s[0] = v
}

caller: (s: [*]i32, v: i32): () = poke(s, v)

main: (): i32 {
  cells: [2]i32 = [2]i32{ 0, 0 }
  caller(span(&cells), 7)
  cells[0] - 7
}
`},
		{name: "span_write_in_arms", source: `
poke: (s: [*]i32, v: i32): () {
  s[0] = v
  s[1] = v + 1
}

fill: (s: [*]i32, first: Bool): () = first ? poke(s, 9) | poke(s, 11)

main: (): i32 {
  cells: [2]i32 = [2]i32{ 0, 0 }
  poke(span(&cells), 7)
  seven: i32 = cells[0] + cells[1]
  fill(span(&cells), seven == 15)
  cells[0] + cells[1] + seven - 34
}
`},
		{name: "record_argument", source: `
Pair: type = struct { a: i32, b: i32 }

state: Pair = Pair { a: 0, b: 0 }

set: (p: Pair): () {
  state = p
}

caller: (p: Pair): () = set(p)

main: (): i32 {
  p: Pair = Pair { a: 3, b: 4 }
  caller(p)
  state.a + state.b - 7
}
`},
		{name: "field_write", source: `
Pair: type = struct { a: i32, b: i32 }

state: Pair = Pair { a: 0, b: 0 }

set_a: (v: i32): () {
  state.a = v
}

caller: (v: i32): () = set_a(v)

main: (): i32 {
  caller(3)
  state.a - 3
}
`},
		{name: "nested_unit_calls", source: `
total: i32 = 0

inner: (n: i32): () {
  total = total + n
}

outer: (n: i32): () {
  inner(n)
  inner(n + 1)
}

top: (n: i32): () = outer(n)

main: (): i32 {
  top(3)
  total - 7
}
`},
		// The arms of a match over a sum type, as a unit function's whole
		// body and as a statement.
		{name: "variant_match_arms", source: `
total: i32 = 0

Maybe: type = Some: i32 | None

bump: (n: i32): () {
  total = total + n
}

apply: (m: Maybe): () = m ?
  | .Some(v) => bump(v)
  | .None => bump(100)

main: (): i32 {
  apply(Maybe.Some(3))
  m: Maybe = Maybe.None
  m ?
    | .Some(v) => bump(v)
    | .None => bump(4)
  total - 7
}
`},
		// positive(3): total 1, x 1. guarded(3): total 11, x 3. guarded(0)
		// returns early: x 19. The loop's condition runs once: total 12.
		// positive(0) is false, so guarded(1) runs: total 23, x 119.
		{name: "conditions", want: 42, native: true, source: `
total: i32 = 0

positive: (n: i32): Bool {
  total = total + 1
  n > 0
}

guarded: (n: i32): Bool {
  n == 0 ? { return false }
  total = total + 10
  n > 0
}

main: (): i32 {
  x: i32 = 0
  positive(3) ? { x = x + 1 }
  guarded(3) ? { x = x + 2 } | { x = x + 4 }
  guarded(0) ? { x = x + 8 } | { x = x + 16 }
  while positive(x - 19) && x < 30 {
    x = x + 5
  }
  positive(0) || guarded(1) ? { x = x + 100 }
  total + x - 100
}
`},
	} {
		t.Run(test.name, func(t *testing.T) {
			agreesOnEveryTree(t, test.source, test.want)
			runsOnTheCLane(t, test.source, test.want)
			if !test.native {
				return
			}
			t.Run("native", func(t *testing.T) {
				requireArm64Host(t)
				comp := New().WithSource("shape.oak", test.source).WithNativeBodies().WithNativeAsm()
				if _, code, abnormal := buildAndRunFrom(t, "shape_native", comp); abnormal || int64(code) != test.want {
					t.Fatalf("native exit = %d, abnormal %t, want %d", code, abnormal, test.want)
				}
			})
		})
	}
}

// A helper whose body ends in a statement has no tail expression to put
// where its call was, so its call is replaced only where nothing reads
// the call. As an initializer, an assignment's value or an argument the
// call stays a call and nothing is spliced in front of it; the pass used
// to splice the body in every round and keep the call as well. A unit
// helper that does end in an expression still gives that expression to a
// stored slot, unless it holds a block.
//
// Neither backend emits a local of type `()` yet, so the interpreter is
// the judge of these trees.
func TestInlineUnitHelperWhereItsValueIsRead(t *testing.T) {
	const helpers = `total: i32 = 0

bump: (n: i32): () {
  total = total + n
}

checked: (n: i32): () {
  total = total + n
  assert(total > 0)
}

branching: (n: i32): () {
  n > 0 ? { total = total + n } | { total = total - 1 }
}

rest: (): () {
  total = total + 0
}

take: (nothing: (), n: i32): i32 {
  n + 1
}
`
	for _, test := range []struct {
		name, statements string
		want             int64
		// inlined names the helpers whose calls are expanded.
		inlined []string
	}{
		{name: "initializer", want: 23, statements: `
  nothing: () = bump(3)
`},
		{name: "assignment", want: 23, statements: `
  nothing: () = rest()
  nothing = bump(3)
`},
		{name: "argument", want: 28, statements: `
  five: i32 = take(bump(3), 4)
  total = total + five
`},
		{name: "initializer_with_tail", want: 23, inlined: []string{"checked"}, statements: `
  nothing: () = checked(3)
`},
		{name: "initializer_with_block_in_tail", want: 23, statements: `
  nothing: () = branching(3)
`},
	} {
		t.Run(test.name, func(t *testing.T) {
			source := helpers + "\nmain: (): i32 {" + test.statements + "  total + 20\n}\n"
			inlined := agreesOnEveryTree(t, source, test.want)
			expanded := map[string]bool{}
			for _, name := range test.inlined {
				expanded[name] = true
			}
			for _, name := range []string{"bump", "checked", "branching", "rest", "take"} {
				if got := inlinedCalls(inlined, name) > 0; got != expanded[name] {
					t.Errorf("%s inlined: %t, want %t", name, got, expanded[name])
				}
			}
		})
	}
}

// valueHelperBody is one shape the body of a helper with a result takes.
// Every helper is `get`, takes `n: i32`, returns an i32 and works on the
// package variable `total`.
type valueHelperBody struct {
	name   string
	source string
	// lanes runs the body at every site through the C backend as well.
	lanes bool
}

var valueHelperBodies = []valueHelperBody{
	{name: "expression", source: `
get: (n: i32): i32 = n + 1
`},
	{name: "statements", source: `
get: (n: i32): i32 {
  total = total + n + 1
  total
}
`},
	{name: "locals", source: `
get: (n: i32): i32 {
  doubled: i32 = n + n
  doubled = doubled + 1
  total = total + doubled
  doubled
}
`},
	// The lowered return leaves a match with block arms as the tail
	// (docs/spec/10-syntax.md section 2e), which only a statement holds.
	{name: "early_return", lanes: true, source: `
get: (n: i32): i32 {
  n == 0 ? { return 100 }
  total = total + n
  n + 1
}
`},
	{name: "two_early_returns", source: `
get: (n: i32): i32 {
  total = total + 1
  n == 0 ? { return 100 }
  total = total + n
  n == 3 ? { return total }
  n + 1
}
`},
	{name: "match_with_block_arms", source: `
get: (n: i32): i32 {
  n > 0 ? {
    total = total + n
    n
  } | {
    total = total + 7
    0 - 1
  }
}
`},
	{name: "match_of_expressions", source: `
get: (n: i32): i32 = n > 0 ? n + 1 | 0
`},
	{name: "compound_statement", source: `
get: (n: i32): i32 {
  {
    total = total + n
  }
  n + 1
}
`},
	{name: "unsafe_block", source: `
get: (n: i32): i32 {
  unsafe {
    total = total + n
  }
  n + 1
}
`},
	{name: "match_statement", source: `
get: (n: i32): i32 {
  n > 0 ? { total = total + n } | { total = total + 9 }
  n + 1
}
`},
	{name: "discard", source: `
get: (n: i32): i32 {
  _ = n + 1
  total = total + 1
  n + 2
}
`},
	{name: "assigned_parameter", source: `
get: (n: i32): i32 {
  n = n + 1
  total = total + n
  n
}
`},
	{name: "defer", source: `
get: (n: i32): i32 {
  defer total = total + 1
  n + total
}
`},
	{name: "while", source: `
get: (n: i32): i32 {
  i: i32 = 0
  while i < n {
    total = total + 1
    i = i + 1
  }
  i
}
`},
}

// valueHelperSite is one place a call to `get` stands.
type valueHelperSite struct {
	name string
	// functions are the declarations main needs besides get.
	functions string
	// statements are main's, before its result.
	statements string
	// result is the i32 expression main's result is computed from.
	result string
	// lanes runs every body at the site through the C backend as well.
	lanes bool
}

var valueHelperSites = []valueHelperSite{
	{name: "statement", lanes: true, result: "total", statements: `
  get(3)
  get(0)
`},
	{name: "discard", result: "total", statements: `
  _ = get(3)
  _ = get(0)
`},
	{name: "initializer", result: "total + x * 3 + y", statements: `
  x: i32 = get(3)
  y: i32 = get(0)
`},
	{name: "assignment", result: "total + x * 3", statements: `
  x: i32 = 0
  x = get(3)
  x = x + get(0)
`},
	{name: "operand", result: "total + x * 3", statements: `
  x: i32 = get(3) + get(0) * 2
`},
	{name: "argument", result: "total + x * 3", functions: `
pass: (v: i32, w: i32): i32 = v * 2 + w
`, statements: `
  x: i32 = pass(get(3), get(0))
`},
	{name: "argument_of_a_call_that_stays", result: "total + x * 3", functions: `
pass: (v: i32, w: i32): i32 {
  i: i32 = 0
  while i < 1 { i = i + 1 }
  v * 2 + w + total
}
`, statements: `
  x: i32 = pass(get(3), get(0))
`},
	{name: "argument_of_a_builtin", result: "total", statements: `
  assert(get(3) != 77)
`},
	{name: "condition", result: "total + x", statements: `
  x: i32 = 0
  get(3) > 2 ? { x = 5 } | { x = 9 }
  get(0) > 2 ? { x = x + 20 } | { x = x + 40 }
`},
	{name: "condition_of_a_value", result: "total + x + y", statements: `
  x: i32 = get(3) > 2 ? 5 | 9
  y: i32 = get(0) > 2 ? 20 | 40
`},
	{name: "loop_condition", result: "total + i * 7", statements: `
  i: i32 = 0
  while get(i) < 3 && i < 4 {
    i = i + 1
  }
`},
	{name: "short_circuit_operand", result: "total + x * 11", statements: `
  never: Bool = total > 1000
  x: i32 = 0
  never && get(3) > 0 ? { x = 1 }
  !never && get(3) > 0 ? { x = x + 2 }
  never || get(0) > 50 ? { x = x + 4 }
`},
	{name: "element_store", result: "total + cells[1] * 3 + cells[2]", statements: `
  cells: [4]i32 = [4]i32{ 0, 0, 0, 0 }
  k: u32 = 1
  cells[k] = get(3)
  cells[2] = get(0)
`},
	{name: "element_store_of_a_global", result: "total + table[1] * 3 + table[2]", functions: `
table: [4]i32 = [4]i32{ 0, 0, 0, 0 }
`, statements: `
  table[1] = get(3)
  table[2] = get(0)
`},
	{name: "result", result: "total + x * 3 + y", functions: `
wrap: (n: i32): i32 {
  get(n)
}
`, statements: `
  x: i32 = wrap(3)
  y: i32 = wrap(0)
`},
	{name: "expression_body", result: "total + x * 3 + y", functions: `
wrap: (n: i32): i32 = get(n)
`, statements: `
  x: i32 = wrap(3)
  y: i32 = wrap(0)
`},
	{name: "match_arm", result: "total", statements: `
  first: Bool = total == 0
  first ? get(3) | get(0)
  !first ? { get(3) } | { get(0) }
`},
	{name: "match_arm_of_a_result", result: "total + x * 3 + y", functions: `
wrap: (first: Bool): i32 = first ? get(3) | get(0)
`, statements: `
  x: i32 = wrap(true)
  y: i32 = wrap(false)
`},
	{name: "returned_early", result: "total + x * 3 + y", functions: `
wrap: (n: i32): i32 {
  n > 1 ? { return get(n) }
  get(n) + 50
}
`, statements: `
  x: i32 = wrap(3)
  y: i32 = wrap(0)
`},
}

// A helper with a result, in every shape its body takes, called as a
// statement, a discard, an initializer, an assignment, an operand, an
// argument, a condition, a stored element and a result. Where the pass expands the call
// and where it leaves it differ from pair to pair (a tail that holds a
// block is only put where a statement can hold it); what every pair owes
// is the value the interpreter computes from the program as written.
func TestInlineValueHelperShapes(t *testing.T) {
	for _, body := range valueHelperBodies {
		for _, site := range valueHelperSites {
			t.Run(body.name+"/"+site.name, func(t *testing.T) {
				source := "total: i32 = 0\n" + body.source + site.functions + "\nmain: (): i32 {" + site.statements + "  (" + site.result + " + 1000) % 100\n}\n"
				written, err := shapeModel(t, source, false)
				if err != nil {
					t.Fatalf("the program as written is rejected: %v\n%s", err, source)
				}
				want := interpretModel(t, written)
				agreesOnEveryTree(t, source, want)
				if body.lanes || site.lanes {
					runsOnTheCLane(t, source, want)
				}
			})
		}
	}
}

// A wrong program is wrong in the way it was written: a build reports the
// errors `oak vet` reports, text and positions. The original calls are
// checked before any expansion is accepted (compiler/inline_validation.go),
// and these are the shapes of this file that once got past the pass
// instead. A discarded call to a unit helper (`_ = bump(3)`, an error:
// docs/spec/85-discipline.md section 6) was replaced by the helper's
// statements, so `oak build` accepted what `oak vet` rejects. A helper
// that declares a result and ends in a statement was spliced into its
// callers, which then lacked a result too (the review's
// probes/c06_missing_result.oak, a panic at the time).
func TestInlineKeepsTheCheckersVerdict(t *testing.T) {
	const unit = `total: i32 = 0

bump: (n: i32): () {
  total = total + n
}
`
	const missing = `total: i32 = 0

twice: (n: i32): i32 = {
  total = total + n + n
}
`
	for _, test := range []struct {
		name, source string
	}{
		{"discarded_unit_helper", unit + `
main: (): i32 {
  _ = bump(3)
  total
}
`},
		{"discarded_unit_helper_in_an_arm", unit + `
main: (): i32 {
  first: Bool = total == 0
  _ = first ? bump(3) | bump(0)
  total
}
`},
		{"missing_result_as_the_body", missing + `
main: (): i32 = twice(2)
`},
		{"missing_result_as_an_initializer", missing + `
main: (): i32 {
  four: i32 = twice(2)
  four
}
`},
		{"missing_result_as_an_operand", missing + `
main: (): i32 {
  five: i32 = twice(2) + 1
  five
}
`},
		{"missing_result_as_a_statement", missing + `
main: (): i32 {
  twice(2)
  total
}
`},
		{"missing_result_discarded", missing + `
main: (): i32 {
  _ = twice(2)
  total
}
`},
	} {
		t.Run(test.name, func(t *testing.T) {
			_, written := shapeModel(t, test.source, false)
			if written == nil {
				t.Fatalf("the program is wrong and the checker accepts it\n%s", test.source)
			}
			_, inlined := shapeModel(t, test.source, true)
			if inlined == nil {
				t.Fatalf("oak vet rejects the program and the inlined tree is accepted; oak vet reports:\n%v", written)
			}
			if written.Error() != inlined.Error() {
				t.Fatalf("oak vet reports:\n%v\nthe inlined tree reports:\n%v", written, inlined)
			}
		})
	}
}

// A branch statement's alternative is a block or another branch
// (ast.IfStatement), and both keep what the pass hoists inside
// themselves. The lowering builds that node after this pass, so no
// program reaches the case today, and the pass is held to the tree it is
// given all the same: an alternative of any other kind has no place in
// front of it for a helper's statements, so its call stays a call.
// Rewriting the call and losing the statements would run the helper's
// tail without its body.
func TestInlineBranchAlternative(t *testing.T) {
	const source = `total: i32 = 0

side: (n: i32): i32 {
  total = total + n
  total
}

main: (): i32 {
  side(3)
  total
}
`
	for _, test := range []struct {
		name string
		// alternative wraps the call statement as a branch's alternative.
		alternative func(call ast.Statement) ast.Statement
		inlined     bool
	}{
		{"block", func(call ast.Statement) ast.Statement {
			return &ast.BlockStatement{Statements: []ast.Statement{call}}
		}, true},
		{"chained_branch", func(call ast.Statement) ast.Statement {
			return &ast.IfStatement{Condition: &ast.Boolean{Value: true}, Consequence: &ast.BlockStatement{Statements: []ast.Statement{call}}}
		}, true},
		{"expression_statement", func(call ast.Statement) ast.Statement { return call }, false},
	} {
		t.Run(test.name, func(t *testing.T) {
			p := parser.New(layout.New(scanner.New(source)))
			program := p.ParseProgram()
			if errors := p.Errors(); len(errors) != 0 {
				t.Fatalf("parse: %v", errors)
			}
			var statements []ast.Statement
			for _, statement := range program.Statements {
				if fn, isFn := statement.(*ast.FunctionStatement); isFn && fn.Name.Value == "main" {
					statements = fn.Body.(*ast.BlockExpression).Block.Statements
				}
			}
			call, isCall := statements[0].(*ast.ExpressionStatement)
			if !isCall {
				t.Fatalf("main's first statement is %T", statements[0])
			}
			statements[0] = &ast.IfStatement{
				Condition:   &ast.Boolean{Value: false},
				Consequence: &ast.BlockStatement{},
				Alternative: test.alternative(call),
			}
			// Every call is taken as a checked call of the helper.
			allow := func(*ast.InvocationExpression, string) bool { return true }
			decisions := inlineHelpers(program, nil, allow)
			_, stays := call.Expression.(*ast.InvocationExpression)
			if stays == test.inlined || (len(decisions) != 0) != test.inlined {
				t.Fatalf("the call stays: %t, decisions %v; want inlined: %t", stays, decisions, test.inlined)
			}
		})
	}
}
