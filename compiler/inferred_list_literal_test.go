package compiler

import (
	"fmt"
	"strings"
	"testing"
)

// listLiteralKind is a list literal by what its elements are.
type listLiteralKind struct {
	name string
	// decls are the top-level declarations the literal needs, and pre the
	// statements before the binding.
	decls, pre string
	// literal has count elements. holds is an Oak condition on an element
	// that is true of the last one, and of matches elements in all.
	literal string
	count   int
	holds   func(element string) string
	matches int
	// element is the element type as a parameter spells it. Without one
	// the program passes no slice of the binding on.
	element string
	// constant: the literal is a constant initializer, so it is bound at
	// the top level too. pure: evaluating it twice gives the same elements.
	constant, pure bool
}

const (
	listLiteralSum = `Opt: type =
  | Some: u8
  | None

is42: (o: Opt): Bool = o ? | .Some(n) => n == u8(42) | .None => false

`
	listLiteralGenericSum = `Opt[T]: type =
  | Some: T
  | None

is42: (o: Opt[u8]): Bool = o ? | .Some(n) => n == u8(42) | .None => false

`
	listLiteralEnum = `Color: type = Red | Green | Blue

is_blue: (c: Color): Bool = c ? | .Blue => true | .Red => false | .Green => false

`
	listLiteralCounter = `count: u8 = 0

next: (): u8 {
  count = count + 1
  count
}

`
)

// listLiteralKinds are the literals the checker types without a context:
// `[]T` with T the common type of the elements (checkArrayLiteral).
var listLiteralKinds = []listLiteralKind{
	{name: "scalars", literal: "[u8(1), u8(2), u8(42)]", count: 3, element: "u8", constant: true, pure: true,
		holds: func(e string) string { return e + " == u8(42)" }},
	{name: "one element", literal: "[u8(42)]", count: 1, element: "u8", constant: true, pure: true,
		holds: func(e string) string { return e + " == u8(42)" }},
	// The brace form of an owned array gave the view's pointer the first
	// element. A constant zero is a null pointer to the C compiler, so
	// these built: the view was empty, `len` was 0 and an index trapped.
	{name: "zero first", literal: "[u8(0), u8(0), u8(42)]", count: 3, element: "u8", constant: true, pure: true,
		holds: func(e string) string { return e + " == u8(42)" }},
	{name: "one zero", literal: "[u8(0)]", count: 1, element: "u8", constant: true, pure: true,
		holds: func(e string) string { return e + " == u8(0)" }},
	{name: "false first", literal: "[false, false, true]", count: 3, element: "Bool", constant: true, pure: true,
		holds: func(e string) string { return e }},
	// An integer literal with no context is an `int`
	// (docs/spec/25-type-inference.md section 3a).
	{name: "integer literals", literal: "[1, 2, 42]", count: 3, element: "int", constant: true, pure: true,
		holds: func(e string) string { return e + " == 42" }},
	{name: "64-bit integers", literal: "[i64(1), i64(-5000000000), i64(42)]", count: 3, element: "i64", constant: true, pure: true,
		holds: func(e string) string { return e + " == i64(42)" }},
	{name: "unsigned 64-bit integers", literal: "[u64(1), u64(18446744073709551615), u64(42)]", count: 3, element: "u64", constant: true, pure: true,
		holds: func(e string) string { return e + " == u64(42)" }},
	{name: "float literals", literal: "[1.5, 2.5, 42.5]", count: 3, element: "f64", constant: true, pure: true,
		holds: func(e string) string { return e + " == 42.5" }},
	{name: "f32", literal: "[f32(1.5), f32(2.5), f32(42.5)]", count: 3, element: "f32", constant: true, pure: true,
		holds: func(e string) string { return e + " == f32(42.5)" }},
	// Elements of two widths take the wider one.
	{name: "common unsigned type", literal: "[u8(1), u16(300), u8(42)]", count: 3, element: "u16", constant: true, pure: true,
		holds: func(e string) string { return e + " == u16(42)" }},
	{name: "common signed type", literal: "[i8(-1), i16(-300), i8(42)]", count: 3, element: "i16", constant: true, pure: true,
		holds: func(e string) string { return e + " == i16(42)" }},
	{name: "literal beside a typed element", literal: "[i8(1), 2, 42]", count: 3, element: "i8", constant: true, pure: true,
		holds: func(e string) string { return e + " == i8(42)" }},
	{name: "alias", literal: "[byte(1), byte(2), byte(42)]", count: 3, element: "byte", constant: true, pure: true,
		holds: func(e string) string { return e + " == byte(42)" }},
	// No slice is passed on: the native lane refuses a function that
	// indexes a view of a refined type, with or without a literal
	// ("indexed access must move by whole elements").
	{name: "refinement", decls: "Slot: type = u16 where value < u16(64)\n\n", literal: "[Slot(1), Slot(2), Slot(42)]", count: 3, pure: true,
		holds: func(e string) string { return e + " == u16(42)" }},
	{name: "c library type", literal: "[c.Int(1), c.Int(2), c.Int(42)]", count: 3, element: "c.Int", pure: true,
		holds: func(e string) string { return e + " == c.Int(42)" }},
	{name: "records", decls: "P: type = struct { a: u8, b: u16 }\n\n", literal: "[P { a: 1, b: 2 }, P { a: 3, b: 4 }, P { a: 40, b: 2 }]",
		count: 3, element: "P", constant: true, pure: true,
		holds: func(e string) string { return e + ".a == u8(40) && " + e + ".b == u16(2)" }},
	{name: "enumeration", decls: listLiteralEnum, literal: "[Color.Red, Color.Green, Color.Blue]", count: 3, element: "Color", pure: true,
		holds: func(e string) string { return "is_blue(" + e + ")" }},
	{name: "sum values", decls: listLiteralSum, literal: "[Opt.None, Opt.Some(7), Opt.Some(42)]", count: 3, element: "Opt", pure: true,
		holds: func(e string) string { return "is42(" + e + ")" }},
	{name: "instances of a generic sum", decls: listLiteralGenericSum, pre: "  x: Opt[u8] = .None\n  y: Opt[u8] = .Some(42)\n",
		literal: "[x, x, y]", count: 3, element: "Opt[u8]", pure: true,
		holds: func(e string) string { return "is42(" + e + ")" }},
	{name: "arrays", literal: "[[2]u8{1, 2}, [2]u8{3, 4}, [2]u8{40, 2}]", count: 3, element: "[2]u8", constant: true, pure: true,
		holds: func(e string) string { return e + "[0] == u8(40) && " + e + "[1] == u8(2)" }},
	{name: "variables", pre: "  x: u8 = 40\n  y: u8 = 2\n", literal: "[x, y, x + y]", count: 3, element: "u8", pure: true,
		holds: func(e string) string { return e + " == u8(42)" }},
	// The elements are evaluated once each, in order.
	{name: "calls", decls: listLiteralCounter, literal: "[next(), next(), next()]", count: 3, element: "u8",
		holds: func(e string) string { return e + " == u8(3)" }},
}

// listLiteralChecks renders the conditions of a program as its result: one
// bit for each condition that holds, so a failing lane says which use of
// the binding went wrong. It returns the result to expect.
func listLiteralChecks(conditions []string) (statements string, want int) {
	var out strings.Builder
	out.WriteString("  passed: u32 = 0\n")
	for i, condition := range conditions {
		fmt.Fprintf(&out, "  passed = passed + ((%s) ? u32(%d) | u32(0))\n", condition, 1<<i)
		want |= 1 << i
	}
	out.WriteString("  i32_bits_u32(passed)\n")
	return out.String(), want
}

// listLiteralIteration walks name by index, counting its elements and those
// kind.holds is true of.
func listLiteralIteration(kind listLiteralKind, name string) string {
	return fmt.Sprintf(`  seen: u32 = 0
  hits: u32 = 0
  i: u32 = 0
  while i < len(%[1]s) {
    seen = seen + 1
    hits = hits + ((%[2]s) ? u32(1) | u32(0))
    i = i + 1
  }
`, name, kind.holds(name+"[i]"))
}

// localListLiteral binds the literal of kind in a function body and then
// indexes, measures, copies, slices and iterates the binding and passes a
// slice of it to a view parameter. A literal without effects is bound a
// second time beside the first, and again in a loop.
func localListLiteral(kind listLiteralKind) inferredBindingCase {
	last := kind.count - 1
	matches := kind.matches
	if matches == 0 {
		matches = 1
	}
	low := 0
	if kind.count > 1 {
		low = 1
	}
	var src strings.Builder
	src.WriteString(kind.decls)
	if kind.element != "" {
		// The callee reads the element it is asked about through its own
		// parameter.
		fmt.Fprintf(&src, "at_end: (xs: []%s): Bool = %s\n\n", kind.element, kind.holds("xs[len(xs) - 1]"))
	}
	src.WriteString("main: (): i32 {\n" + kind.pre)
	fmt.Fprintf(&src, "  a := %s\n  b := a\n  s := a[%d:%d]\n", kind.literal, low, kind.count)
	src.WriteString(listLiteralIteration(kind, "a"))
	conditions := []string{
		fmt.Sprintf("len(a) == %d && %s", kind.count, kind.holds(fmt.Sprintf("a[%d]", last))),
		fmt.Sprintf("len(b) == %d && %s", kind.count, kind.holds(fmt.Sprintf("b[%d]", last))),
		fmt.Sprintf("len(s) == %d && %s", kind.count-low, kind.holds(fmt.Sprintf("s[%d]", last-low))),
		fmt.Sprintf("seen == %d && hits == %d", kind.count, matches),
	}
	if kind.element != "" {
		conditions = append(conditions, fmt.Sprintf("at_end(a[0:%d])", kind.count))
	}
	if kind.pure {
		fmt.Fprintf(&src, `  twin := %[1]s
  rounds: u32 = 0
  round: u32 = 0
  while round < 3 {
    again := %[1]s
    rounds = rounds + ((%[2]s) ? u32(1) | u32(0))
    round = round + 1
  }
`, kind.literal, kind.holds(fmt.Sprintf("again[%d]", last)))
		conditions = append(conditions,
			fmt.Sprintf("len(twin) == %d && %s && %s", kind.count, kind.holds(fmt.Sprintf("twin[%d]", last)), kind.holds(fmt.Sprintf("a[%d]", last))),
			"rounds == 3")
	}
	checks, want := listLiteralChecks(conditions)
	src.WriteString(checks + "}\n")
	return inferredBindingCase{name: kind.name, src: src.String(), want: want}
}

// topLevelListLiteral binds the literal of kind at the top level, where
// the unnamed array is static storage, and indexes, measures and iterates
// the binding.
func topLevelListLiteral(kind listLiteralKind) inferredBindingCase {
	last := kind.count - 1
	matches := kind.matches
	if matches == 0 {
		matches = 1
	}
	var src strings.Builder
	src.WriteString(kind.decls)
	fmt.Fprintf(&src, "TABLE := %s\n\nmain: (): i32 {\n", kind.literal)
	src.WriteString(listLiteralIteration(kind, "TABLE"))
	checks, want := listLiteralChecks([]string{
		kind.holds(fmt.Sprintf("TABLE[%d]", last)),
		fmt.Sprintf("len(TABLE) == %d", kind.count),
		fmt.Sprintf("seen == %d && hits == %d", kind.count, matches),
	})
	src.WriteString(checks + "}\n")
	return inferredBindingCase{name: kind.name, src: src.String(), want: want}
}

// standingListLiteral measures and indexes the literal of kind where it
// stands, without a binding.
func standingListLiteral(kind listLiteralKind) inferredBindingCase {
	var src strings.Builder
	src.WriteString(kind.decls + "main: (): i32 {\n" + kind.pre)
	checks, want := listLiteralChecks([]string{
		fmt.Sprintf("len(%s) == %d", kind.literal, kind.count),
		kind.holds(fmt.Sprintf("%s[%d]", kind.literal, kind.count-1)),
	})
	src.WriteString(checks + "}\n")
	return inferredBindingCase{name: kind.name, src: src.String(), want: want}
}

// A list literal that no context types is a view of its own storage: the
// checker gives it the type `[]T`, T the common type of its elements, and
// the borrow checker has a binding of it borrow an unnamed array that lives
// as long as the name does. The C lane declared the binding as that view
// and initialized it with the brace form of an owned array,
// `oak_view_u8 a = { { 1, 2, 3 } }`: the C compiler refused the program,
// and where the first element was a constant zero it accepted an empty
// view. `oak vet` accepted every one of these programs, and `oak prove` and
// the REPL ran them (docs/spec/90-backend.md section 6a).
//
// Whether such a literal should be a view at all is not settled
// (docs/spec/10-syntax.md section 2c). These programs hold the lanes to
// what the checker decides today and to one another.
func TestInferredListLiteralBindings(t *testing.T) {
	t.Run("local", func(t *testing.T) {
		cases := make([]inferredBindingCase, 0, len(listLiteralKinds))
		for _, kind := range listLiteralKinds {
			cases = append(cases, localListLiteral(kind))
		}
		runInferredBindings(t, cases)
	})
	t.Run("top level", func(t *testing.T) {
		var cases []inferredBindingCase
		for _, kind := range listLiteralKinds {
			if kind.constant {
				cases = append(cases, topLevelListLiteral(kind))
			}
		}
		runInferredBindings(t, cases)
	})
	// `len([a, b])` and `[a, b][i]` were an unknown container to the C
	// backend, typed or not.
	t.Run("where it stands", func(t *testing.T) {
		var cases []inferredBindingCase
		for _, kind := range listLiteralKinds {
			if kind.pure {
				cases = append(cases, standingListLiteral(kind))
			}
		}
		// Each element is evaluated once, in order, measured or indexed.
		cases = append(cases, inferredBindingCase{name: "calls", want: 42, src: listLiteralCounter + `main: (): i32 {
  n := len([next(), next(), next()])
  x := [next(), next(), next()][1]
  n == 3 && x == u8(5) && count == u8(6) ? 42 | 1
}`},
			// A bare literal or a string as an element is a borrow, which
			// the borrow checker lets no binding hold (OAK-B0109). The
			// literal that stands alone has no binding.
			inferredBindingCase{name: "bare literals as elements", want: 42, src: `main: (): i32 = i32([[u8(1), u8(2)], [u8(3), u8(42)]][1][1])`},
			inferredBindingCase{name: "strings as elements", want: 42, src: `main: (): i32 = i32_bits_u32(len(["a", "bc", "def"][2])) + 39`})
		runInferredBindings(t, cases)
	})
}

// What the checker refuses of such a binding today, for every command: its
// type is a view that is neither the declared view `[]T` nor an owned
// array, so it is not passed or returned as either; it is read-only; and
// its storage is the binding's, so a literal without one name to own it is
// refused. None of this is settled (docs/spec/10-syntax.md section 2c): the
// programs pin what holds, so that a change to it is made on purpose.
func TestInferredListLiteralBindingRefusals(t *testing.T) {
	const view = "last: (xs: []u8): u8 = xs[len(xs) - 1]\n\n"
	const array = "third: (xs: [3]u8): u8 = xs[2]\n\n"
	runInferredBindings(t, []inferredBindingCase{
		{name: "passed to a view parameter", refused: "OAK-T1101", src: view + `main: (): i32 {
  a := [u8(1), u8(2), u8(42)]
  i32(last(a))
}`},
		{name: "passed to an array parameter", refused: "OAK-T1101", src: array + `main: (): i32 {
  a := [u8(1), u8(2), u8(42)]
  i32(third(a))
}`},
		{name: "returned as a view", refused: "OAK-T1101", src: `make: (): []u8 {
  a := [u8(1), u8(2), u8(42)]
  a
}

main: (): i32 {
  v := make()
  i32(v[2])
}`},
		{name: "returned as an array", refused: "OAK-T1101", src: `make: (): [3]u8 {
  a := [u8(1), u8(2), u8(42)]
  a
}

main: (): i32 {
  v := make()
  i32(v[2])
}`},
		{name: "element assigned", refused: "cannot write through a read-only view []u8", src: `main: (): i32 {
  a := [u8(1), u8(2), u8(3)]
  a[2] = u8(42)
  i32(a[2])
}`},
		{name: "assigned whole", refused: "OAK-B0101", src: `main: (): i32 {
  a := [u8(1), u8(2), u8(3)]
  a = [u8(4), u8(5), u8(42)]
  i32(a[2])
}`},
		{name: "value of a conditional", refused: "OAK-B0109", src: `pick: (flag: Bool): i32 {
  a := flag ? [u8(1), u8(2), u8(42)] | [u8(3), u8(4), u8(5)]
  i32(a[2])
}

main: (): i32 = pick(true)`},
		{name: "literal of bare literals", refused: "OAK-B0109", src: `main: (): i32 {
  g := [[u8(1), u8(2)], [u8(3), u8(42)]]
  i32(g[1][1])
}`},
		{name: "literal of strings", refused: "OAK-B0109", src: `main: (): i32 {
  ss := ["a", "bc", "def"]
  i32_bits_u32(len(ss[2])) + 39
}`},
		{name: "empty literal", refused: "empty array literal [] requires type annotation", src: `main: (): i32 {
  a := []
  42
}`},
	})
}

// A literal in a context is the typed literal of that context
// (docs/spec/10-syntax.md section 2c). Where the checker could not spell
// the element type, it left the literal bare and the C backend emitted the
// brace form: for a view, and in the middle of an expression. At the top
// level a view or a span of a literal was emitted as an owned array
// whatever its elements.
func TestListLiteralsInAContextKeepTheirShape(t *testing.T) {
	const generic = `Opt[T]: type =
  | Some: T
  | None

is42: (o: Opt[u8]): Bool = o ? | .Some(n) => n == u8(42) | .None => false

`
	runInferredBindings(t, []inferredBindingCase{
		{name: "view of instances of a generic sum", want: 42, src: generic + `main: (): i32 {
  x: Opt[u8] = .None
  y: Opt[u8] = .Some(42)
  os: []Opt[u8] = [x, y]
  is42(os[1]) && len(os) == 2 ? 42 | 1
}`},
		{name: "view argument", want: 42, src: generic + `second: (os: []Opt[u8]): Opt[u8] = os[1]

main: (): i32 {
  x: Opt[u8] = .None
  y: Opt[u8] = .Some(42)
  is42(second([x, y])) ? 42 | 1
}`},
		{name: "array argument", want: 42, src: generic + `second: (os: [2]Opt[u8]): Opt[u8] = os[1]

main: (): i32 {
  x: Opt[u8] = .None
  y: Opt[u8] = .Some(42)
  is42(second([x, y])) ? 42 | 1
}`},
		{name: "array result", want: 42, src: generic + `pair: (x: Opt[u8], y: Opt[u8]): [2]Opt[u8] = [x, y]

main: (): i32 {
  x: Opt[u8] = .None
  y: Opt[u8] = .Some(42)
  os := pair(x, y)
  is42(os[1]) ? 42 | 1
}`},
		{name: "view of a c library type", want: 42, src: `main: (): i32 {
  cs: []c.Int = [c.Int(40), c.Int(2)]
  i32(cs[0]) + i32(cs[1])
}`},
		{name: "top-level view", want: 42, src: `TABLE: []u8 = [0, 2, 42]

main: (): i32 = len(TABLE) == 3 ? i32(TABLE[2]) | 1`},
		{name: "top-level view of one zero", want: 42, src: `ZERO: []u8 = [0]

main: (): i32 = len(ZERO) == 1 ? i32(ZERO[0]) + 42 | 1`},
		{name: "top-level typed view", want: 42, src: `TABLE := []u8{0, 2, 42}

main: (): i32 = len(TABLE) == 3 ? i32(TABLE[2]) | 1`},
		{name: "top-level span", want: 42, src: `BUF: [*]u8 = [1, 2, 3]

main: (): i32 {
  BUF[2] = 42
  len(BUF) == 3 ? i32(BUF[2]) | 1
}`},
		{name: "top-level view of no elements", want: 42, src: `EMPTY: []u8 = []

main: (): i32 = i32_bits_u32(len(EMPTY)) + 42`},
		// A typed literal measured or indexed where it stands.
		{name: "typed view where it stands", want: 42, src: `main: (): i32 = len([]u8{1, 2, 3}) == 3 ? i32([]u8{1, 2, 42}[2]) | 1`},
		{name: "typed array where it stands", want: 42, src: `pick: (i: u32): u8 = [3]u8{1, 2, 42}[i]

main: (): i32 = len([3]u8{1, 2, 3}) == 3 ? i32(pick(2)) | 1`},
	})
}
