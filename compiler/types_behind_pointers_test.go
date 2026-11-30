package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A record or a sum may name a type it does not store: a view, a span and
// a Buffer hold a pointer to their element, and a function type names its
// operands. The named type may be declared before the type that names it,
// after it, or be that type (docs/spec/40-records.md section 13a,
// docs/spec/90-backend.md section 6b).
//
// The C backend emitted the container, struct and accessors together,
// where the first type needed it. For an element declared later, for any
// sum (every record is emitted before every sum) and for the type itself
// that was ahead of the element's definition, and the C compiler stopped
// on `unknown type name 'oak_In'`; a function type over such a type gave
// `type name requires a specifier or qualifier`. A function type in a
// payload was the member `void Apply;`. And the checker kept the name of a
// record that names itself as a name: `field f expects fn(R) -> u8 (R is a
// type name with no declaration)`.
//
// The tables below are the sweep: what is named (a record, a sum, an
// instance of a generic record, an instance of a generic sum), how (the
// five forms), and where it is declared. Every cell that is a program is
// built and run; a cell another rule refuses says which.

// pointee is a type that another type names behind a pointer.
type pointee struct {
	name        string
	declaration string
	typ         string
	// two declares es: [2]typ holding 40 and 2.
	two string
	// read is the u8 the element expression holds.
	read func(element string) string
	// get is get: (e: typ): u8 and build is build: (x: u8): typ.
	get, build string
}

var pointees = []pointee{
	{
		name:        "record",
		declaration: "In: type = struct { a: u8 }",
		typ:         "In",
		two:         "  es: [2]In\n  es[0].a = 40\n  es[1].a = 2\n",
		read:        func(element string) string { return element + ".a" },
		get:         "get: (e: In): u8 = e.a",
		build:       "build: (x: u8): In = In { a: x }",
	},
	{
		name:        "sum",
		declaration: "In: type =\n  | Full: u8\n  | Empty",
		typ:         "In",
		two:         "  es: [2]In = [.Full(u8(40)), .Full(u8(2))]\n",
		read:        func(element string) string { return "get(" + element + ")" },
		get:         "get: (e: In): u8 = e ?\n  | .Full(v) => v\n  | .Empty => u8(0)",
		build:       "build: (x: u8): In = .Full(x)",
	},
	{
		name:        "generic record",
		declaration: "Cell[T]: type = struct { a: T }",
		typ:         "Cell[u8]",
		two:         "  es: [2]Cell[u8]\n  es[0].a = 40\n  es[1].a = 2\n",
		read:        func(element string) string { return element + ".a" },
		get:         "get: (e: Cell[u8]): u8 = e.a",
		build:       "build: (x: u8): Cell[u8] = Cell { a: x }",
	},
	{
		name:        "generic sum",
		declaration: "Opt[T]: type =\n  | Full: T\n  | Empty",
		typ:         "Opt[u8]",
		two:         "  es: [2]Opt[u8] = [.Full(u8(40)), .Full(u8(2))]\n",
		read:        func(element string) string { return "get(" + element + ")" },
		get:         "get: (e: Opt[u8]): u8 = e ?\n  | .Full(v) => v\n  | .Empty => u8(0)",
		build:       "build: (x: u8): Opt[u8] = .Full(x)",
	},
}

// pointerForms are the ways a type is named without being stored.
var pointerForms = []string{"view", "span", "buffer", "function parameter", "function result"}

// A Buffer's element is a boundary type (docs/spec/92-ffi.md section
// 2.5.1), which an instance of a generic sum is not, and neither is a type
// that holds a Buffer of itself: those cells are refused by that rule, as
// they were.
const notABoundaryType = "the element type must be a boundary type"

const bufferBindings = `malloc: (n: c.Size): c.Ptr = c.extern("malloc")

free: (p: c.Ptr): () = c.extern("free")`

// recordNaming is a program in which the record H names p in the given
// form, and whether it runs on the compiled lanes only. Its main builds
// an H over two elements or one function and returns 42 through it.
func recordNaming(p pointee, form string) (holder string, helpers []string, body string, compiledOnly bool) {
	helpers = []string{p.get}
	switch form {
	case "view", "span":
		field, borrow := "[]"+p.typ, "view"
		if form == "span" {
			field, borrow = "[*]"+p.typ, "span"
		}
		holder = fmt.Sprintf("H: type = struct { rows: %s, n: u32 }", field)
		body = p.two + fmt.Sprintf("  h: H = H { rows: %s(&es), n: 2 }\n  i32(%s) + i32(%s)\n", borrow, p.read("h.rows[0]"), p.read("h.rows[1]"))
	case "buffer":
		holder = fmt.Sprintf("H: type = struct { rows: Buffer[%s], n: u32 }", p.typ)
		helpers = append(helpers, bufferBindings, p.build,
			fmt.Sprintf("put: (s: [*]%s, e: %s): () {\n  s[0] = e\n  s[1] = e\n}", p.typ, p.typ),
			fmt.Sprintf("total: (v: []%s): i32 = i32(%s) + i32(%s)", p.typ, p.read("v[0]"), p.read("v[1]")))
		body = fmt.Sprintf(`  p: c.Ptr = malloc(c.Size(u32(64)))
  result: i32 = 0
  unsafe {
    b: Buffer[%s] = c.own[%s](p, u32(2))
    put(span(&b), build(u8(21)))
    h: H = H { rows: b, n: 2 }
    result = total(view(&h.rows))
    free(c.disown(h.rows))
  }
  result
`, p.typ, p.typ)
		compiledOnly = true
	case "function parameter":
		holder = fmt.Sprintf("H: type = struct { f: (%s) -> u8, n: u32 }", p.typ)
		helpers = append(helpers, p.build)
		body = fmt.Sprintf("  h: H = H { f: get, n: 1 }\n  step: (%s) -> u8 = h.f\n  i32(step(build(u8(42))))\n", p.typ)
	case "function result":
		holder = fmt.Sprintf("H: type = struct { f: (u8) -> %s, n: u32 }", p.typ)
		helpers = append(helpers, p.build)
		body = fmt.Sprintf("  h: H = H { f: build, n: 1 }\n  step: (u8) -> %s = h.f\n  i32(%s)\n", p.typ, p.read("step(u8(42))"))
	}
	return holder, helpers, body, compiledOnly
}

// sumNaming is the same for a sum H whose payload names p. A sum that
// holds a view, a span or a Buffer has no value a program may build or
// pass (docs/spec/50-borrowing.md section 8b admits records), so those
// programs ask for its layout, which the emitted C asserts; a
// function-typed payload is built, matched and called.
func sumNaming(p pointee, form string) (holder string, helpers []string, body string, compiledOnly bool) {
	helpers = []string{p.get, p.build}
	switch form {
	case "view", "span", "buffer":
		payload := map[string]string{"view": "[]" + p.typ, "span": "[*]" + p.typ, "buffer": "Buffer[" + p.typ + "]"}[form]
		holder = fmt.Sprintf("H: type =\n  | Rows: %s\n  | None", payload)
		body = "  size_of[H]() == u32(24) ? 42 | 1\n"
		compiledOnly = true
	case "function parameter":
		holder = fmt.Sprintf("H: type =\n  | F: (%s) -> u8\n  | None", p.typ)
		helpers = append(helpers, fmt.Sprintf("run: (h: H, e: %s): u8 = h ?\n  | .F(f) => f(e)\n  | .None => u8(0)", p.typ))
		body = "  h: H = .F(get)\n  i32(run(h, build(u8(42))))\n"
	case "function result":
		holder = fmt.Sprintf("H: type =\n  | F: (u8) -> %s\n  | None", p.typ)
		helpers = append(helpers, fmt.Sprintf("run: (h: H, x: u8): u8 = h ?\n  | .F(f) => %s\n  | .None => u8(0)", p.read("f(x)")))
		body = "  h: H = .F(build)\n  i32(run(h, u8(42)))\n"
	}
	return holder, helpers, body, compiledOnly
}

// sweepNaming builds and runs, for every pointee, form and order of the
// two declarations, the program naming gives.
func sweepNaming(t *testing.T, prefix string, naming func(pointee, string) (string, []string, string, bool)) {
	for _, p := range pointees {
		for _, form := range pointerForms {
			for _, position := range []string{"before", "after"} {
				holder, helpers, body, compiledOnly := naming(p, form)
				declarations := []string{p.declaration, holder}
				if position == "after" {
					declarations = []string{holder, p.declaration}
				}
				source := strings.Join(append(declarations, helpers...), "\n\n") + "\n\nmain: (): i32 {\n" + body + "}\n"
				t.Run(p.name+"/"+form+"/"+position, func(t *testing.T) {
					name := prefix + "_" + strings.NewReplacer(" ", "_", "/", "_").Replace(p.name+"_"+form+"_"+position)
					if p.name == "generic sum" && form == "buffer" {
						requireRefusal(t, name, source, notABoundaryType)
						return
					}
					checkOnEveryLane(t, name, func() Compilation { return New().WithSource(name+".oak", source) }, 42, compiledOnly)
				})
			}
		}
	}
}

// requireRefusal pins a cell of the sweep that is no program: the front
// end refuses it by a rule that is not about where the type is declared.
func requireRefusal(t *testing.T, name, source, want string) {
	t.Helper()
	_, err := New().WithSource(name+".oak", source).Check().Get()
	if err == nil || !strings.Contains(err.Error(), want) {
		t.Fatalf("want the refusal %q, got %v", want, err)
	}
}

func TestRecordNamesATypeBehindAPointer(t *testing.T) {
	sweepNaming(t, "record_names", recordNaming)
}

func TestSumNamesATypeBehindAPointer(t *testing.T) {
	sweepNaming(t, "sum_names", sumNaming)
}

// A type that names itself. A record with a view or a span of itself has
// no value a program may build today (its elements would be records that
// hold a view, in an array: docs/spec/50-borrowing.md section 8b), and
// neither has a sum, so those programs ask for the layout; the function
// forms are built and called.
func TestTypeNamesItselfBehindAPointer(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		compiledOnly bool
		refused      string
	}{
		{name: "record/view", compiledOnly: true, source: `
R: type = struct { rows: []R, n: u32 }

main: (): i32 = size_of[R]() == u32(24) && offset_of[R](n) == u32(16) ? 42 | 1
`},
		{name: "record/span", compiledOnly: true, source: `
R: type = struct { rows: [*]R, n: u32 }

main: (): i32 = size_of[R]() == u32(24) && offset_of[R](n) == u32(16) ? 42 | 1
`},
		{name: "record/buffer", refused: notABoundaryType, source: `
R: type = struct { rows: Buffer[R], n: u32 }

main: (): i32 = 42
`},
		{name: "record/function parameter", source: `
R: type = struct { f: (R) -> u8, n: u8 }

get: (r: R): u8 = r.n

main: (): i32 {
  r: R = R { f: get, n: 42 }
  step: (R) -> u8 = r.f
  i32(step(r))
}
`},
		{name: "record/function result", source: `
R: type = struct { f: (u8) -> R, n: u8 }

build: (x: u8): R = R { f: build, n: x }

main: (): i32 {
  r: R = build(u8(1))
  step: (u8) -> R = r.f
  next: R = step(u8(42))
  i32(next.n)
}
`},
		{name: "generic record/view", compiledOnly: true, source: `
G[T]: type = struct { rows: []G[T], a: T }

main: (): i32 = size_of[G[u16]]() == u32(24) && offset_of[G[u16]](a) == u32(16) ? 42 | 1
`},
		{name: "generic record/span", compiledOnly: true, source: `
G[T]: type = struct { rows: [*]G[T], a: T }

main: (): i32 = size_of[G[u16]]() == u32(24) && offset_of[G[u16]](a) == u32(16) ? 42 | 1
`},
		{name: "generic record/buffer", refused: notABoundaryType, source: `
G[T]: type = struct { rows: Buffer[G[T]], a: T }

main: (): i32 = size_of[G[u16]]() == u32(24) ? 42 | 1
`},
		{name: "generic record/function parameter", source: `
G[T]: type = struct { f: (G[T]) -> T, a: T }

get: (g: G[u8]): u8 = g.a

main: (): i32 {
  g: G[u8] = G { f: get, a: 42 }
  step: (G[u8]) -> u8 = g.f
  i32(step(g))
}
`},
		{name: "generic record/function result", source: `
G[T]: type = struct { f: (T) -> G[T], a: T }

build: (x: u8): G[u8] = G { f: build, a: x }

main: (): i32 {
  g: G[u8] = build(u8(1))
  step: (u8) -> G[u8] = g.f
  next: G[u8] = step(u8(42))
  i32(next.a)
}
`},
		{name: "sum/view", compiledOnly: true, source: `
S: type =
  | Rows: []S
  | Leaf: u8

main: (): i32 = size_of[S]() == u32(24) ? 42 | 1
`},
		{name: "sum/span", compiledOnly: true, source: `
S: type =
  | Rows: [*]S
  | Leaf: u8

main: (): i32 = size_of[S]() == u32(24) ? 42 | 1
`},
		{name: "sum/buffer", refused: notABoundaryType, source: `
S: type =
  | Rows: Buffer[S]
  | Leaf: u8

main: (): i32 = 42
`},
		{name: "sum/function parameter", source: `
S: type =
  | F: (S) -> u8
  | Leaf: u8

get: (s: S): u8 = s ?
  | .F(g) => u8(1)
  | .Leaf(x) => x

run: (s: S, arg: S): u8 = s ?
  | .F(g) => g(arg)
  | .Leaf(x) => x

main: (): i32 {
  a: S = .F(get)
  b: S = .Leaf(u8(42))
  i32(run(a, b))
}
`},
		{name: "sum/function result", source: `
S: type =
  | F: (u8) -> S
  | Leaf: u8

leaf: (x: u8): S = .Leaf(x)

get: (s: S): u8 = s ?
  | .F(g) => u8(1)
  | .Leaf(x) => x

run: (s: S): u8 = s ?
  | .F(g) => get(g(u8(42)))
  | .Leaf(x) => x

main: (): i32 {
  a: S = .F(leaf)
  i32(run(a))
}
`},
		{name: "generic sum/view", compiledOnly: true, source: `
T[A]: type =
  | Rows: []T[A]
  | Leaf: A

main: (): i32 = size_of[T[u16]]() == u32(24) ? 42 | 1
`},
		{name: "generic sum/span", compiledOnly: true, source: `
T[A]: type =
  | Rows: [*]T[A]
  | Leaf: A

main: (): i32 = size_of[T[u16]]() == u32(24) ? 42 | 1
`},
		{name: "generic sum/buffer", refused: notABoundaryType, source: `
T[A]: type =
  | Rows: Buffer[T[A]]
  | Leaf: A

main: (): i32 = size_of[T[u16]]() == u32(24) ? 42 | 1
`},
		{name: "generic sum/function parameter", source: `
T[A]: type =
  | F: (T[A]) -> A
  | Leaf: A

get: (t: T[u8]): u8 = t ?
  | .F(g) => u8(1)
  | .Leaf(x) => x

run: (t: T[u8], arg: T[u8]): u8 = t ?
  | .F(g) => g(arg)
  | .Leaf(x) => x

main: (): i32 {
  a: T[u8] = .F(get)
  b: T[u8] = .Leaf(u8(42))
  i32(run(a, b))
}
`},
		{name: "generic sum/function result", source: `
T[A]: type =
  | F: (A) -> T[A]
  | Leaf: A

leaf: (x: u8): T[u8] = .Leaf(x)

get: (t: T[u8]): u8 = t ?
  | .F(g) => u8(1)
  | .Leaf(x) => x

run: (t: T[u8]): u8 = t ?
  | .F(g) => get(g(u8(42)))
  | .Leaf(x) => x

main: (): i32 {
  a: T[u8] = .F(leaf)
  i32(run(a))
}
`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			name := "names_itself_" + strings.NewReplacer(" ", "_", "/", "_").Replace(tc.name)
			source := strings.TrimSpace(tc.source) + "\n"
			if tc.refused != "" {
				requireRefusal(t, name, source, tc.refused)
				return
			}
			checkOnEveryLane(t, name, func() Compilation { return New().WithSource(name+".oak", source) }, 42, tc.compiledOnly)
		})
	}
}

// The emitted C names a type ahead of its definition only where a type
// reaches it first, and defines it once: a program whose types are
// declared in use order has the C it had.
func TestForwardDeclarationOnlyWhereATypeIsReachedFirst(t *testing.T) {
	emit := func(source string) string {
		t.Helper()
		output, err := New().WithSource("order.oak", source).EmitC().Get()
		if err != nil {
			t.Fatal(err)
		}
		return output
	}
	const after = `
R: type = struct { rows: []In, n: u32 }
In: type = struct { a: u8 }

main: (): i32 = 0
`
	reached := emit(after)
	for _, want := range []string{
		"typedef struct oak_In oak_In;\n",
		"struct oak_In {\n",
		"static inline oak_In oak_view_index_oak_In(",
	} {
		if strings.Count(reached, want) != 1 {
			t.Errorf("want %q once in the C of a view of a later record, found %d", want, strings.Count(reached, want))
		}
	}
	if strings.Contains(reached, "typedef struct oak_In {") {
		t.Errorf("oak_In is defined under a second typedef")
	}
	// The order: the name, the view's struct, the element, its accessors.
	order := []string{"typedef struct oak_In oak_In;", "typedef struct oak_view_oak_In {", "typedef struct oak_R {", "struct oak_In {", "oak_view_index_oak_In("}
	last := -1
	for _, part := range order {
		at := strings.Index(reached, part)
		if at <= last {
			t.Errorf("%q is not after what precedes it in the order %q", part, order)
		}
		last = at
	}

	const before = `
In: type = struct { a: u8 }
R: type = struct { rows: []In, n: u32 }

main: (): i32 = 0
`
	ordered := emit(before)
	if strings.Contains(ordered, "typedef struct oak_In oak_In;") || !strings.Contains(ordered, "typedef struct oak_In {\n") {
		t.Errorf("a record declared before its view is named ahead of its definition")
	}
}

// The header of a program is written by the same emitters (docs/spec/
// 92-ffi.md section 2.6), so a C consumer gets the same order: it builds a
// Table over two rows and two marks with the header's own types and calls
// the exported functions through its views.
func TestHeaderNamesATypeAheadOfItsDefinition(t *testing.T) {
	src := `
Table: type = struct { rows: []Row, marks: []Mark, n: u32 }
Row: type = struct { a: u8 }
Mark: type = Full: u8 | Empty

pub rows_total: (rows: []Row): u32 = u32(rows[0].a) + u32(rows[1].a)
pub mark_value: (marks: []Mark, i: u32): u32 = marks[i] ? | .Full(v) => u32(v) | .Empty => u32(0)
probe: (): c.UInt = c.extern("probe_header")
main: (): i32 {
  assert(u32(probe()) == 42)
  42
}
`
	comp := New().WithSource("api.oak", src)
	header, err := comp.EmitHeader().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"typedef struct oak_Row oak_Row;",
		"typedef struct oak_Mark oak_Mark;",
		"struct oak_Row {",
		"struct oak_Mark {",
		"typedef struct oak_Table {",
	} {
		if strings.Count(header, want) != 1 {
			t.Fatalf("header has %q %d times, want once:\n%s", want, strings.Count(header, want), header)
		}
	}
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "api.h"), []byte(header), 0o644); err != nil {
		t.Fatal(err)
	}
	consumer := `
#include "api.h"
unsigned int probe_header(void) {
  oak_Row rows[2] = { { 30 }, { 5 } };
  oak_Mark marks[2];
  marks[0].tag = oak_Mark_tag_Empty;
  marks[1].tag = oak_Mark_tag_Full;
  marks[1].payload.Full = 7;
  oak_Table t = { { rows, 2 }, { marks, 2 }, 2 };
  if (oak_view_index_oak_Row(t.rows, 1).a != 5) { return 0u; }
  return oak_rows_total(t.rows) + oak_mark_value(t.marks, 0u) + oak_mark_value(t.marks, 1u);
}
`
	consumerPath := filepath.Join(dir, "consumer.c")
	if err := os.WriteFile(consumerPath, []byte(consumer), 0o644); err != nil {
		t.Fatal(err)
	}
	_, code, abnormal := buildAndRunFrom(t, "api", comp, "-I"+dir, consumerPath)
	if abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

// What a value that holds a borrow may do is the borrow checker's rule
// (docs/spec/50-borrowing.md section 8b), and it does not depend on the
// order of two declarations. A type that stores a record with a view holds
// that view. With the record declared first the storing type was checked
// before it, held a name where the record belongs, and counted as holding
// no borrow: it could be passed to a function, and the first program below
// returned a view of a local through it once the name resolved.
func TestStoredBorrowIsSeenInEitherDeclarationOrder(t *testing.T) {
	for _, tc := range []struct {
		name          string
		first, second string
		rest          string
	}{
		{
			name:   "a view escapes through a sum",
			first:  "Forest: type = struct { trees: []Tree, n: u32 }",
			second: "Tree: type = Leaf: u8 | Fork: Forest",
			rest: `
plant: (): Tree {
  local: [1]Tree = [.Leaf(u8(7))]
  f: Forest = Forest { trees: view(&local), n: 1 }
  .Fork(f)
}
main: (): i32 = 0`,
		},
		{
			name:   "a sum that stores the record is passed",
			first:  "Forest: type = struct { trees: []Tree, n: u32 }",
			second: "Tree: type = Leaf: u8 | Fork: Forest",
			rest: `
leaf: (t: Tree): u8 = t ? | .Leaf(v) => v | .Fork(f) => u8(0)
main: (): i32 {
  t: Tree = .Leaf(u8(42))
  i32(leaf(t))
}`,
		},
		{
			name:   "a record that stores the record is passed",
			first:  "Inner: type = struct { items: []Outer, n: u32 }",
			second: "Outer: type = struct { inner: Inner, v: u8 }",
			rest: `
take: (o: Outer): u8 = o.v
main: (): i32 = 0`,
		},
	} {
		for _, order := range []string{"record first", "record second"} {
			declarations := tc.first + "\n" + tc.second
			if order == "record second" {
				declarations = tc.second + "\n" + tc.first
			}
			t.Run(tc.name+"/"+order, func(t *testing.T) {
				_, err := New().WithSource("order.oak", declarations+"\n"+tc.rest+"\n").EmitC().Get()
				if err == nil || !strings.Contains(err.Error(), "OAK-B0109") {
					t.Fatalf("want OAK-B0109, got %v", err)
				}
			})
		}
	}
}
