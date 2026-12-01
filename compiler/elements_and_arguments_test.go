package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The kinds of type a program may hold as an element or give a generic
// type as an argument, against the containers that hold them
// (docs/spec/20-types.md section 11.2, docs/spec/30-adts-patterns.md
// section 1a, docs/spec/90-backend.md section 9).
//
// Three of the kinds have no name of their own: an owned array, a view and
// a function type. An instance of a generic type is identified by the
// names of its arguments, so an instance at one of them had no symbol. The
// C backend then had no type for `o: Opt[[4]u8]` and wrote `void o`, and a
// generic record refused the argument (`cannot instantiate Box with these
// arguments`). A function type had no spelling as an element either:
// `fs: [2](i32) -> i32 = [inc, dec]` was `typedef struct oak_arr_void_2 {
// void v[ 2 ]; }`, and a view, a span and what a variadic parameter
// collects the same.
//
// The table is every kind in every container, with the types declared
// before the code that uses them and after it. A cell that is a program is
// built and run on the interpreter and the C backend in both orders, and
// on the native backend in the first: the order of declarations is the C
// emitter's concern, and the native backend leaves most of these bodies to
// it. A cell that another rule refuses says which, on the compiled lanes
// and on a check that generates no code.

// elementKind is a type a container holds, with the way a program makes a
// value of it and reads a u8 back out.
type elementKind struct {
	name string
	// declaration is the type declaration the kind needs, if it has one,
	// and helpers are the functions held, other and read call.
	declaration string
	helpers     []string
	typ         string
	// setup is what main runs before it makes a value.
	setup string
	// held is a value that holds 42, and other a value that does not.
	held, other string
	// read is the u8 a value holds.
	read func(value string) string
	// boundary reports a boundary element type, which a Buffer may hold
	// (docs/spec/92-ffi.md section 2.5.1).
	boundary bool
}

var elementKinds = []elementKind{
	{
		name: "scalar", typ: "u8", boundary: true,
		held: "u8(42)", other: "u8(7)",
		read: func(value string) string { return value },
	},
	{
		name: "array", typ: "[2]u8",
		held: "[u8(42), u8(7)]", other: "[u8(7), u8(7)]",
		read: func(value string) string { return value + "[0]" },
	},
	{
		name: "record", typ: "R", boundary: true,
		declaration: "R: type = struct { a: u8, b: u8 }",
		held:        "R { a: u8(42), b: u8(7) }", other: "R { a: u8(7), b: u8(7) }",
		read: func(value string) string { return value + ".a" },
	},
	{
		name: "sum", typ: "S", boundary: true,
		declaration: "S: type =\n  | Full: u8\n  | Empty",
		helpers:     []string{"full: (s: S): u8 = s ?\n  | .Full(v) => v\n  | .Empty => u8(9)"},
		held:        "S.Full(u8(42))", other: "S.Empty",
		read: func(value string) string { return "full(" + value + ")" },
	},
	{
		name: "function", typ: "(u8) -> u8",
		helpers: []string{
			"keep: (x: u8): u8 = x",
			"drop: (x: u8): u8 = u8(7)",
			"call: (f: (u8) -> u8, x: u8): u8 = f(x)",
		},
		held: "keep", other: "drop",
		read: func(value string) string { return "call(" + value + ", u8(42))" },
	},
	{
		name: "view", typ: "[]u8",
		setup: "  back: [2]u8 = [u8(42), u8(7)]\n  rest: [1]u8 = [u8(7)]\n",
		held:  "view(&back)", other: "view(&rest)",
		read: func(value string) string { return value + "[0]" },
	},
	{
		name: "string", typ: "string",
		held: `"*"`, other: `"0"`,
		read: func(value string) string { return "str_bytes(" + value + ")[0]" },
	},
}

// elementContainer is a place that holds a value of a kind: the
// declarations it needs, the functions main calls, and the statements of
// main, which end in 42 read back through the container.
type elementContainer struct {
	name  string
	build func(k elementKind) (declarations, helpers []string, body string)
	// foreign reports a program that calls C, which the interpreter does
	// not run.
	foreign bool
}

const (
	boxTemplate = "Box[T]: type = struct { v: T, n: u8 }"
	optTemplate = "Opt[T]: type =\n  | Some: T\n  | None"
)

var elementContainers = []elementContainer{
	{name: "array", build: func(k elementKind) ([]string, []string, string) {
		return nil, nil, fmt.Sprintf("  xs: [2]%s = [%s, %s]\n  i32(%s)\n", k.typ, k.held, k.other, k.read("xs[0]"))
	}},
	{name: "view", build: func(k elementKind) ([]string, []string, string) {
		first := fmt.Sprintf("first: (v: []%s): u8 = %s", k.typ, k.read("v[0]"))
		return nil, []string{first}, fmt.Sprintf("  xs: [2]%s = [%s, %s]\n  i32(first(view(&xs)))\n", k.typ, k.held, k.other)
	}},
	{name: "span", build: func(k elementKind) ([]string, []string, string) {
		put := fmt.Sprintf("put: (s: [*]%s, e: %s): () {\n  s[1] = e\n}", k.typ, k.typ)
		return nil, []string{put}, fmt.Sprintf("  xs: [2]%s = [%s, %s]\n  put(span(&xs), %s)\n  i32(%s)\n", k.typ, k.other, k.other, k.held, k.read("xs[1]"))
	}},
	{name: "buffer", foreign: true, build: func(k elementKind) ([]string, []string, string) {
		// c.own names the element in a call's brackets, where the grammar
		// reads no array, view or function type; the annotation is where
		// the element rule speaks, so those kinds own bytes.
		owned := "u8"
		if k.boundary {
			owned = k.typ
		}
		helpers := []string{
			bufferBindings,
			fmt.Sprintf("put: (s: [*]%s, e: %s): () {\n  s[1] = e\n}", k.typ, k.typ),
			fmt.Sprintf("second: (v: []%s): u8 = %s", k.typ, k.read("v[1]")),
		}
		body := fmt.Sprintf(`  p: c.Ptr = malloc(c.Size(u32(64)))
  result: i32 = 0
  unsafe {
    b: Buffer[%s] = c.own[%s](p, u32(2))
    put(span(&b), %s)
    result = i32(second(view(&b)))
    free(c.disown(b))
  }
  result
`, k.typ, owned, k.held)
		return nil, helpers, body
	}},
	{name: "record field", build: func(k elementKind) ([]string, []string, string) {
		holder := fmt.Sprintf("H: type = struct { f: %s, n: u8 }", k.typ)
		return []string{holder}, nil, fmt.Sprintf("  h: H = H { f: %s, n: u8(1) }\n  got: %s = h.f\n  i32(%s)\n", k.held, k.typ, k.read("got"))
	}},
	{name: "sum payload", build: func(k elementKind) ([]string, []string, string) {
		holder := fmt.Sprintf("P: type =\n  | Has: %s\n  | No", k.typ)
		return []string{holder}, nil, fmt.Sprintf("  p: P = P.Has(%s)\n  p ?\n  | .Has(e) => i32(%s)\n  | .No => 1\n", k.held, k.read("e"))
	}},
	{name: "generic record", build: func(k elementKind) ([]string, []string, string) {
		return []string{boxTemplate}, nil, fmt.Sprintf("  b: Box[%s] = Box { v: %s, n: u8(1) }\n  got: %s = b.v\n  i32(%s)\n", k.typ, k.held, k.typ, k.read("got"))
	}},
	{name: "generic sum", build: func(k elementKind) ([]string, []string, string) {
		return []string{optTemplate}, nil, fmt.Sprintf("  o: Opt[%s] = .Some(%s)\n  o ?\n  | .Some(e) => i32(%s)\n  | .None => 1\n", k.typ, k.held, k.read("e"))
	}},
	// Nested once: an instance as the argument of another, and an array on
	// either side of an instance.
	{name: "generic record in generic sum", build: func(k elementKind) ([]string, []string, string) {
		return []string{optTemplate, boxTemplate}, nil, fmt.Sprintf("  o: Opt[Box[%s]] = .Some(Box { v: %s, n: u8(1) })\n  o ?\n  | .Some(b) => i32(%s)\n  | .None => 1\n", k.typ, k.held, k.read("b.v"))
	}},
	{name: "generic sum in generic record", build: func(k elementKind) ([]string, []string, string) {
		return []string{boxTemplate, optTemplate}, nil, fmt.Sprintf("  b: Box[Opt[%s]] = Box { v: .Some(%s), n: u8(1) }\n  b.v ?\n  | .Some(e) => i32(%s)\n  | .None => 1\n", k.typ, k.held, k.read("e"))
	}},
	{name: "array in generic sum", build: func(k elementKind) ([]string, []string, string) {
		return []string{optTemplate}, nil, fmt.Sprintf("  o: Opt[[2]%s] = .Some([%s, %s])\n  o ?\n  | .Some(es) => i32(%s)\n  | .None => 1\n", k.typ, k.other, k.held, k.read("es[1]"))
	}},
	{name: "generic sum in array", build: func(k elementKind) ([]string, []string, string) {
		return []string{optTemplate}, nil, fmt.Sprintf("  os: [2]Opt[%s] = [.None, .Some(%s)]\n  os[1] ?\n  | .Some(e) => i32(%s)\n  | .None => 1\n", k.typ, k.held, k.read("e"))
	}},
}

// elementRefusal is a cell that is no program: what a compilation that
// lowers for the code generator reports, and what a check that generates
// no code reports. Each is another rule's, and none depends on where a
// type is declared.
type elementRefusal struct{ compiled, checked string }

var (
	// The element of a Buffer is a boundary type (docs/spec/92-ffi.md
	// sections 2.5.1 and 2.8.1).
	refusedByTheBoundary = elementRefusal{notABoundaryType, notABoundaryType}
	// A program stores a view in a record that is a local built from a
	// literal, and in nothing else it builds (docs/spec/50-borrowing.md
	// section 8b); a sum holds one as the result of a function over a
	// region (TestViewArgumentOfAGenericSumThroughARegion). A string is a
	// view of its bytes.
	refusedByTheBorrowRule = elementRefusal{"OAK-B0109", "OAK-B0109"}
	// The layout model places no string in a record
	// (docs/spec/40-records.md section 6); the check that lays nothing out
	// reaches the borrow rule.
	refusedByTheLayout = elementRefusal{"OAK-R0305", "OAK-B0109"}
)

// elementRefusals lists the cells that are refused, by kind and container.
// Every other cell runs.
func elementRefusals(kind, container string) (elementRefusal, bool) {
	if container == "buffer" {
		switch kind {
		case "array", "function", "view", "string":
			return refusedByTheBoundary, true
		}
		return elementRefusal{}, false
	}
	switch kind {
	case "view":
		if container == "record field" || container == "generic record" {
			return elementRefusal{}, false
		}
		return refusedByTheBorrowRule, true
	case "string":
		switch container {
		case "record field", "generic record", "generic record in generic sum", "generic sum in generic record":
			return refusedByTheLayout, true
		}
		return refusedByTheBorrowRule, true
	}
	return elementRefusal{}, false
}

// elementProgram is the program of one cell in one order: with before,
// each type is declared ahead of what names it and the functions follow;
// with after, main comes first and each type follows what names it.
func elementProgram(k elementKind, c elementContainer, order string) (source string, declared bool) {
	declarations, helpers, body := c.build(k)
	helpers = append(append([]string(nil), k.helpers...), helpers...)
	main := "main: (): i32 {\n" + k.setup + body + "}"
	var parts []string
	if order == "before" {
		if k.declaration != "" {
			parts = append(parts, k.declaration)
		}
		parts = append(append(append(parts, declarations...), helpers...), main)
	} else {
		parts = append([]string{main}, helpers...)
		for i := len(declarations) - 1; i >= 0; i-- {
			parts = append(parts, declarations[i])
		}
		if k.declaration != "" {
			parts = append(parts, k.declaration)
		}
	}
	return strings.Join(parts, "\n\n") + "\n", k.declaration != "" || len(declarations) != 0
}

func TestElementAndArgumentKindsInEveryContainer(t *testing.T) {
	ran, refused := 0, 0
	for _, k := range elementKinds {
		for _, c := range elementContainers {
			for _, order := range []string{"before", "after"} {
				source, declared := elementProgram(k, c, order)
				if order == "after" && !declared {
					continue // nothing is declared: the program is the one above
				}
				refusal, isRefused := elementRefusals(k.name, c.name)
				if isRefused {
					refused++
				} else {
					ran++
				}
				t.Run(k.name+"/"+c.name+"/"+order, func(t *testing.T) {
					t.Parallel()
					name := "element_" + strings.NewReplacer(" ", "_").Replace(k.name+"_"+c.name+"_"+order)
					comp := func() Compilation { return New().WithSource(name+".oak", source) }
					if isRefused {
						if _, err := comp().EmitC().Get(); err == nil || !strings.Contains(err.Error(), refusal.compiled) {
							t.Errorf("a build: want the refusal %q, got %v\n%s", refusal.compiled, err, source)
						}
						if _, err := comp().Check().Get(); err == nil || !strings.Contains(err.Error(), refusal.checked) {
							t.Errorf("a check: want the refusal %q, got %v\n%s", refusal.checked, err, source)
						}
						return
					}
					if order == "before" {
						checkOnEveryLane(t, name, comp, 42, c.foreign)
						return
					}
					if !c.foreign {
						if got := interpretCheckedCompilation(t, comp()); got != 42 {
							t.Errorf("interpreted %d, want 42", got)
						}
					}
					if _, code, abnormal := buildAndRunFrom(t, name, comp()); abnormal || code != 42 {
						t.Errorf("compiled exit=(%d, abnormal=%v), want 42", code, abnormal)
					}
				})
			}
		}
	}
	// 84 cells: 60 are programs and 24 are refused. A cell with no type
	// declaration has one order.
	if ran != 110 || refused != 38 {
		t.Errorf("the table ran %d programs and pinned %d refusals, want 110 and 38", ran, refused)
	}
}

// runsOnEveryLane builds and runs each program on the interpreter, the C
// backend and the native backend, and requires 42.
func runsOnEveryLane(t *testing.T, prefix string, programs []struct{ name, source string }) {
	for _, program := range programs {
		t.Run(program.name, func(t *testing.T) {
			t.Parallel()
			name := prefix + "_" + strings.NewReplacer(" ", "_").Replace(program.name)
			source := strings.TrimSpace(program.source) + "\n"
			checkOnEveryLane(t, name, func() Compilation { return New().WithSource(name+".oak", source) }, 42, false)
		})
	}
}

const unnamedArgumentTemplates = `
Opt[T]: type =
  | Some: T
  | None

Box[T]: type = struct { v: T, n: u8 }
`

// An instance at an argument that has no name is a type like any other
// instance: a parameter, a result, a zero value, a global, the argument of
// another instance and of a generic function, the operand of try.
func TestInstanceAtAnUnnamedArgumentIsATypeLikeAnyOther(t *testing.T) {
	runsOnEveryLane(t, "unnamed_argument", []struct{ name, source string }{
		{"parameter and result", unnamedArgumentTemplates + `
wrap: (a: [2]u8): Opt[[2]u8] = .Some(a)

box: (a: [2]u8): Box[[2]u8] = Box { v: a, n: u8(1) }

first: (o: Opt[[2]u8]): u8 = o ?
  | .Some(a) => a[0]
  | .None => u8(0)

second: (b: Box[[2]u8]): u8 = b.v[1]

main: (): i32 {
  xs: [2]u8 = [u8(40), u8(2)]
  i32(first(wrap(xs))) + i32(second(box(xs)))
}
`},
		// Storage declared without an initializer holds the first variant
		// with a zero payload (docs/spec/30-adts-patterns.md section 2).
		{"zero value", unnamedArgumentTemplates + `
main: (): i32 {
  o: Opt[[2]u8]
  b: Box[[2]u8]
  b.v[1] = u8(42)
  o ?
  | .Some(a) => i32(a[0]) + i32(b.v[1])
  | .None => 1
}
`},
		{"global", unnamedArgumentTemplates + `
held: Box[[2]u8]

main: (): i32 {
  held.v[0] = u8(42)
  i32(held.v[0])
}
`},
		{"argument of another instance", unnamedArgumentTemplates + `
inner: (o: Opt[[2]u8]): u8 = o ?
  | .Some(a) => a[1]
  | .None => u8(0)

main: (): i32 {
  o: Opt[Opt[[2]u8]] = .Some(.Some([u8(7), u8(42)]))
  o ?
  | .Some(i) => i32(inner(i))
  | .None => 1
}
`},
		// keep[T] at Opt[[2]u8] is a specialization: the instance is a
		// named argument (docs/spec/20-types.md section 11.2).
		{"argument of a generic function", unnamedArgumentTemplates + `
keep[T]: (x: T): T = x

main: (): i32 {
  o: Opt[[2]u8] = .Some([u8(42), u8(7)])
  k: Opt[[2]u8] = keep(o)
  held: Box[[2]u8] = Box { v: [u8(1), u8(2)], n: u8(0) }
  b: Box[[2]u8] = keep(held)
  k ?
  | .Some(a) => i32(a[0]) + i32(b.n)
  | .None => 1
}
`},
		// The template applies another to its parameter: Wrap[[2]u8] holds
		// a Box[[2]u8], recorded with it.
		{"payload that applies a template", unnamedArgumentTemplates + `
Wrap[T]: type =
  | W: Box[T]
  | E

main: (): i32 {
  w: Wrap[[2]u8] = .W(Box { v: [u8(42), u8(7)], n: u8(1) })
  w ?
  | .W(b) => i32(b.v[0])
  | .E => 1
}
`},
		{"field that holds an array of the parameter", `
keep: (x: u8): u8 = x

drop: (x: u8): u8 = u8(7)

Many[T]: type = struct { vs: [2]T, n: u8 }

main: (): i32 {
  m: Many[(u8) -> u8] = Many { vs: [keep, drop], n: u8(1) }
  g: Many[[2]u8] = Many { vs: [[u8(1), u8(2)], [u8(3), u8(42)]], n: u8(1) }
  f: (u8) -> u8 = m.vs[0]
  i32(f(g.vs[1][1]))
}
`},
		{"const parameter beside it", `
Ring[T, N: u32]: type = struct { buffer: [N]T, count: u32 }

main: (): i32 {
  r: Ring[[2]u8, 4]
  r.buffer[3] = [u8(40), u8(2)]
  r.count = 1
  i32(r.buffer[3][0]) + i32(r.buffer[3][1])
}
`},
		{"operand of try", `
import(std)

Fault: type = Low | High

parse: (a: u8): Result[[2]u8, Fault] = a == u8(0) ? .Err(.Low) | .Ok([2]u8{ a, u8(7) })

swap: (a: u8): Result[[2]u8, Fault] {
  items: [2]u8 = try parse(a)
  .Ok([2]u8{ items[1], items[0] })
}

main: (): i32 = swap(u8(42)) ?
  | .Ok(items) => i32(items[1])
  | .Err(fault) => 1
`},
		// A declaration may be spelled like the argument's fragment, or
		// like the instance's customary symbol: each is its own type.
		{"beside a declaration of that spelling", `
Opt[T]: type =
  | Some: T
  | None

arr_u8_2: type = struct { v: u8 }

Opt_fn_u8_to_u8: type = struct { w: u8 }

keep: (x: u8): u8 = x

main: (): i32 {
  a: Opt[[2]u8] = .Some([u8(20), u8(1)])
  b: Opt[arr_u8_2] = .Some(arr_u8_2 { v: u8(20) })
  c: Opt[(u8) -> u8] = .Some(keep)
  d: Opt_fn_u8_to_u8 = Opt_fn_u8_to_u8 { w: u8(2) }
  p: i32 = a ? | .Some(xs) => i32(xs[0]) | .None => 0
  q: i32 = b ? | .Some(r) => i32(r.v) | .None => 0
  s: i32 = c ? | .Some(f) => i32(f(d.w)) | .None => 0
  p + q + s
}
`},
	})
}

// The body of a generic function holds an instance at an argument that
// has no name like any other type, over the function's own type
// parameter: its result, a parameter that binds the type parameter through
// the instance, a local, an array of function values
// (docs/spec/20-types.md section 11.2). The function is specialized at a
// named argument, and the instance its copy holds is Opt[[2]u8]. Each of
// these passed oak vet and stopped in the C compiler, and the record was
// refused.
func TestGenericBodyHoldsAnInstanceAtAnUnnamedArgument(t *testing.T) {
	runsOnEveryLane(t, "generic_body", []struct{ name, source string }{
		{"result", `
Opt[T]: type =
  | Some: T
  | None

pair[T]: (x: T): Opt[[2]T] = .Some([2]T{ x, x })

main: (): i32 {
  o: Opt[[2]u8] = pair(u8(42))
  o ? | .Some(xs) => i32(xs[1]) | .None => 1
}
`},
		{"parameter", `
Opt[T]: type =
  | Some: T
  | None

first[T]: (o: Opt[[2]T], d: T): T = o ? | .Some(xs) => xs[0] | .None => d

main: (): i32 {
  o: Opt[[2]u8] = .Some([2]u8{ u8(42), u8(1) })
  i32(first(o, u8(0)))
}
`},
		{"local of a record at a function type", `
Box[T]: type = struct { v: T, n: u8 }

keep: (x: u8): u8 = x

apply[T]: (f: (T) -> T, x: T): T {
  b: Box[(T) -> T] = Box { v: f, n: u8(1) }
  g: (T) -> T = b.v
  g(x)
}

main: (): i32 = i32(apply(keep, u8(42)))
`},
		{"array of function values", `
keep: (x: u8): u8 = x

drop: (x: u8): u8 = u8(0)

choose[T]: (f: (T) -> T, g: (T) -> T, x: T): T {
  fs: [2](T) -> T = [f, g]
  h: (T) -> T = fs[0]
  h(x)
}

main: (): i32 = i32(choose(keep, drop, u8(42)))
`},
		{"two specializations", `
Opt[T]: type =
  | Some: T
  | None

pair[T]: (x: T): Opt[[2]T] = .Some([2]T{ x, x })

low: (x: u8): u8 {
  o: Opt[[2]u8] = pair(x)
  o ? | .Some(xs) => xs[0] | .None => u8(0)
}

wide: (x: u16): u16 {
  o: Opt[[2]u16] = pair(x)
  o ? | .Some(xs) => xs[1] | .None => u16(0)
}

main: (): i32 = i32(low(u8(40))) + i32(wide(u16(2)))
`},
		{"view of the parameter through a region", `
Opt[T]: type =
  | Some: T
  | None

head[T, R]: (src: View[T, R]): Opt[View[T, R]] = len(src) > 0 ? .Some(src) | .None

main: (): i32 {
  xs: [2]u8 = [u8(42), u8(7)]
  o := head(view(&xs))
  o ? | .Some(v) => i32(v[0]) | .None => 1
}
`},
	})
}

// A view is stored in a generic sum the way the borrow rules let any sum
// hold one: as the result of a function over a region
// (docs/spec/50-borrowing.md section 8c). The instance is Opt at a view,
// which had no symbol, so each of these passed oak vet and stopped in the
// C compiler on OAK_UNRESOLVED_VARIANT.
func TestViewArgumentOfAGenericSumThroughARegion(t *testing.T) {
	runsOnEveryLane(t, "view_argument", []struct{ name, source string }{
		{"generic sum", `
Opt[T]: type =
  | Some: T
  | None

first[R]: (src: View[u8, R]): Opt[View[u8, R]] = len(src) == u32(0) ? { .None } | { .Some(subslice(src, u32(0), u32(1))) }

pick: (data: []u8): u8 {
  o: Opt[[]u8] = first(data)
  o ?
  | .Some(v) => v[0]
  | .None => u8(0)
}

main: (): i32 {
  data: [4]u8 = [4]u8{ 42, 2, 3, 4 }
  i32(pick(view(&data)))
}
`},
		{"generic record in generic sum", `
Opt[T]: type =
  | Some: T
  | None

Box[T]: type = struct { v: T, n: u8 }

hold[R]: (src: View[u8, R]): Opt[Box[View[u8, R]]] = .Some(Box { v: src, n: u8(1) })

main: (): i32 {
  data: [2]u8 = [u8(42), u8(7)]
  o: Opt[Box[[]u8]] = hold(view(&data))
  o ?
  | .Some(b) => i32(b.v[0])
  | .None => 1
}
`},
		{"returned through a match", `
Boxed[T]: type = Full: T | Empty

box[R]: (src: View[u8, R]): Boxed[View[u8, R]] = .Full(src)

choose: (src: []u8, flag: Bool): []u8 {
  a: Boxed[[]u8] = box(src)
  b: Boxed[[]u8] = box(src)
  flag ? { a ? | .Full(v) => v | .Empty => src } | { b ? | .Full(v) => v | .Empty => src }
}

main: (): i32 {
  data: [2]u8 = [u8(42), u8(7)]
  got: []u8 = choose(view(&data), true)
  i32(got[0])
}
`},
	})
}

// A generic record at a view is a record that holds a view, and the borrow
// checker holds it to what it holds any such record to
// (docs/spec/50-borrowing.md section 8b): it is a local built from a
// literal, it is not passed, returned or stored, and its owner is not
// written while it lives. The checker refused the application before
// (`cannot instantiate Box with these arguments`), so none of these was
// ever asked of an instance. The same holds of a generic sum at a view
// that goes through a generic function over no region: the function had
// no specialization there (OAK-T1007), and has one that the borrow rule
// refuses.
func TestGenericRecordAtAViewIsHeldToTheBorrowRules(t *testing.T) {
	const box = "Box[T]: type = struct { v: T, n: u8 }\n\n"
	const local = "  back: [2]u8 = [u8(42), u8(7)]\n  b: Box[[]u8] = Box { v: view(&back), n: u8(1) }\n"
	const through = `Opt[T]: type = Some: T | None

keep[T]: (x: T): T = x

first[R]: (src: View[u8, R]): Opt[View[u8, R]] = len(src) > 0 ? .Some(src) | .None

main: (): i32 {
  xs: [2]u8 = [u8(42), u8(7)]
  o := first(view(&xs))
  k := keep(o)
  k ? | .Some(v) => i32(v[0]) | .None => 1
}
`
	for _, tc := range []struct{ name, source, code string }{
		{"passed", box + "first: (b: Box[[]u8]): u8 = b.v[0]\n\nmain: (): i32 {\n" + local + "  i32(first(b))\n}\n", "OAK-B0109"},
		{"returned", box + "make: (): Box[[]u8] {\n" + local + "  b\n}\n\nmain: (): i32 {\n  b: Box[[]u8] = make()\n  i32(b.v[0])\n}\n", "OAK-B0109"},
		{"stored", box + "main: (): i32 {\n" + local + "  bs: [1]Box[[]u8] = [b]\n  i32(bs[0].v[0])\n}\n", "OAK-B0109"},
		{"owner written while it lives", box + "main: (): i32 {\n" + local + "  back[0] = u8(1)\n  i32(b.v[0])\n}\n", "OAK-B0103"},
		{"sum through a generic function over no region", through, "OAK-B0109"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			comp := func() Compilation { return New().WithSource("held.oak", tc.source) }
			if _, err := comp().EmitC().Get(); err == nil || !strings.Contains(err.Error(), tc.code) {
				t.Errorf("a build: want %s, got %v\n%s", tc.code, err, tc.source)
			}
			if _, err := comp().Check().Get(); err == nil || !strings.Contains(err.Error(), tc.code) {
				t.Errorf("a check: want %s, got %v\n%s", tc.code, err, tc.source)
			}
		})
	}
}

// An instance at an argument that has no name is laid out like a declared
// type, so the rules of the layout phase reach it: a record with a field
// the layout model does not place (docs/spec/40-records.md section 6) and
// a type over the size limit of the compiled lanes
// (docs/spec/90-backend.md section 6b). Each names the instance as the
// source writes it. Both are rules of a compilation that lowers: a check
// that generates no code accepts what it accepts of a declared type, and
// the interpreter runs the record it can build. Before, the record was
// refused as an application on every lane, and the sum passed oak vet and
// stopped in the C compiler.
func TestInstanceAtAnUnnamedArgumentIsHeldToTheLayoutRules(t *testing.T) {
	for _, program := range []struct {
		name, compiled, instance, checked string
		interpreted                       bool
		source                            string
	}{
		{"sum over the size limit", "OAK-R0306", "Opt[[1073741824][1073741824]u8]", "", false, `
Opt[T]: type =
  | Some: T
  | None

size: (o: Opt[[1073741824][1073741824]u8]): i32 = o ?
  | .Some(a) => 1
  | .None => 42

main: (): i32 {
  o: Opt[[1073741824][1073741824]u8] = .None
  size(o)
}
`},
		{"record at an array of no elements", "OAK-R0305", "Box[[0]u8]", "", true, `
Box[T]: type = struct { v: T, n: u8 }

main: (): i32 {
  b: Box[[0]u8]
  b.n = u8(42)
  i32(b.n)
}
`},
		{"record at an array of strings", "OAK-R0305", "Box[[2]string]", "OAK-B0109", false, `
Box[T]: type = struct { v: T, n: u8 }

main: (): i32 {
  b: Box[[2]string]
  b.n = u8(42)
  i32(b.n)
}
`},
	} {
		t.Run(program.name, func(t *testing.T) {
			t.Parallel()
			name := "layout_" + strings.NewReplacer(" ", "_").Replace(program.name)
			source := strings.TrimSpace(program.source) + "\n"
			comp := func() Compilation { return New().WithSource(name+".oak", source) }
			_, err := comp().EmitC().Get()
			if err == nil || !strings.Contains(err.Error(), program.compiled) || !strings.Contains(err.Error(), program.instance) {
				t.Errorf("a build: want the refusal %s naming %s, got %v", program.compiled, program.instance, err)
			}
			_, err = comp().Check().Get()
			switch {
			case program.checked == "" && err != nil:
				t.Errorf("a check that generates no code: %v", err)
			case program.checked != "" && (err == nil || !strings.Contains(err.Error(), program.checked)):
				t.Errorf("a check that generates no code: want the refusal %s, got %v", program.checked, err)
			}
			if program.interpreted {
				if got := interpretCheckedCompilation(t, comp()); got != 42 {
					t.Errorf("interpreted %d, want 42", got)
				}
			}
		})
	}
}

const functionElementHelpers = `
keep: (x: u8): u8 = x

drop: (x: u8): u8 = u8(7)
`

// A function value is an element wherever an element stands: what a
// variadic parameter collects, a slice, a literal that no annotation
// types, a store through a span, the result and the parameter of a
// function, an array of arrays, the payload of an instance.
func TestFunctionValueIsAnElementWhereverOneStands(t *testing.T) {
	runsOnEveryLane(t, "function_element", []struct{ name, source string }{
		{"variadic", functionElementHelpers + `
first: (x: u8, fs: ...(u8) -> u8): u8 {
  f: (u8) -> u8 = fs[0]
  f(x)
}

main: (): i32 = i32(first(u8(42), keep, drop))
`},
		{"slice", functionElementHelpers + `
head: (v: [](u8) -> u8, x: u8): u8 {
  f: (u8) -> u8 = v[0]
  f(x)
}

main: (): i32 {
  fs: [3](u8) -> u8 = [drop, keep, drop]
  i32(head(fs[1:3], u8(41))) + i32_bits_u32(len(fs[0:1]))
}
`},
		{"inferred literal", functionElementHelpers + `
main: (): i32 {
  gs := [keep, drop]
  hs: [2](u8) -> u8 = [drop, keep]
  i32(gs[0](u8(35))) + i32(hs[0](u8(0)))
}
`},
		{"literal where it stands", functionElementHelpers + `
second: (v: [](u8) -> u8, x: u8): u8 {
  f: (u8) -> u8 = v[1]
  f(x)
}

main: (): i32 = i32(second([drop, keep], u8(35))) + i32([drop, keep][0](u8(0)))
`},
		{"store through a span", functionElementHelpers + `
set: (s: [*](u8) -> u8, i: u32, f: (u8) -> u8): () {
  s[i] = f
}

main: (): i32 {
  fs: [2](u8) -> u8 = [drop, drop]
  set(span(&fs), u32(1), keep)
  fs[0] = fs[1]
  v: [](u8) -> u8 = view(&fs)
  g: (u8) -> u8 = v[0]
  i32(g(u8(42)))
}
`},
		{"result and parameter", functionElementHelpers + `
both: (): [2](u8) -> u8 = [keep, drop]

swap: (fs: [2](u8) -> u8): [2](u8) -> u8 = [fs[1], fs[0]]

main: (): i32 {
  fs: [2](u8) -> u8 = swap(swap(both()))
  gs := swap(both())
  i32(fs[0](u8(35))) + i32(gs[0](u8(0)))
}
`},
		{"array of arrays", functionElementHelpers + `
main: (): i32 {
  grid: [2][2](u8) -> u8 = [[drop, keep], [keep, drop]]
  row: [2](u8) -> u8 = grid[1]
  i32(grid[0][1](u8(35))) + i32(row[1](u8(0)))
}
`},
		{"payload of an instance", functionElementHelpers + `
Opt[T]: type =
  | Some: T
  | None

pick: (o: Opt[[2](u8) -> u8], i: u32): Opt[(u8) -> u8] = o ?
  | .Some(fs) => .Some(fs[i])
  | .None => .None

main: (): i32 {
  o: Opt[[2](u8) -> u8] = .Some([drop, keep])
  f: Opt[(u8) -> u8] = pick(o, u32(1))
  f ?
  | .Some(g) => i32(g(u8(42)))
  | .None => 1
}
`},
		// The operands are a record declared after the function type and a
		// sum: the pointer type names them ahead of their definitions
		// (docs/spec/90-backend.md section 6c).
		{"over types declared later", `
Table: type = struct { steps: [2](R) -> S, n: u8 }

R: type = struct { a: u8 }

S: type =
  | Full: u8
  | Empty

full: (r: R): S = S.Full(r.a)

empty: (r: R): S = S.Empty

main: (): i32 {
  t: Table = Table { steps: [empty, full], n: u8(2) }
  step: (R) -> S = t.steps[1]
  step(R { a: u8(42) }) ?
  | .Full(v) => i32(v)
  | .Empty => 1
}
`},
	})
}

// What the emitted C calls these types (docs/spec/20-types.md section
// 11.2, docs/spec/90-backend.md section 9): an instance at an argument
// with no name by the argument's fragment, and a function-typed element by
// a typedef of its pointer, defined once. A function type that has a
// declarator keeps it, so a program with no function-typed element has no
// such typedef and the C it had.
func TestEmittedNamesOfUnnamedArgumentsAndFunctionElements(t *testing.T) {
	emit := func(source string) string {
		t.Helper()
		output, err := New().WithSource("names.oak", source).EmitC().Get()
		if err != nil {
			t.Fatal(err)
		}
		return output
	}
	once := func(output string, wants ...string) {
		t.Helper()
		for _, want := range wants {
			if got := strings.Count(output, want); got != 1 {
				t.Errorf("want %q once in the C, found %d", want, got)
			}
		}
	}

	arguments := emit(unnamedArgumentTemplates + `
keep: (x: u8): u8 = x

first[R]: (src: View[u8, R]): Opt[View[u8, R]] = .Some(src)

main: (): i32 {
  a: Opt[[4]u8] = .Some([u8(1), u8(2), u8(3), u8(36)])
  f: Opt[(u8, u16) -> u32] = .None
  b: Box[[2][2]u8]
  g: Box[(u8) -> u8] = Box { v: keep, n: u8(1) }
  data: [1]u8 = [u8(5)]
  v: Opt[[]u8] = first(view(&data))
  extra: i32 = v ? | .Some(bytes) => i32(bytes[0]) | .None => 0
  a ?
  | .Some(xs) => i32(xs[3]) + i32(b.v[0][0]) + i32(g.n) + extra
  | .None => 1
}
`)
	once(arguments,
		"typedef struct oak_Opt_arr_u8_4 {\n",
		"typedef struct oak_Opt_view_u8 {\n",
		"typedef struct oak_Opt_fn_u8_u16_to_u32 {\n",
		"typedef struct oak_Box_arr_arr_u8_2_2 {\n",
		"typedef struct oak_Box_fn_u8_to_u8 {\n",
		"        oak_arr_u8_4 Some;\n",
		"        u32 (*Some)(u8, u16);\n",
		"  u8 (*v)(u8);\n",
	)
	// Each of these has a declarator: none is an element.
	if strings.Contains(arguments, "oak_0fnptr") {
		t.Errorf("a function type that is no element was given a typedef:\n%s", arguments)
	}

	elements := emit(`
inc: (x: i32): i32 = x + 1

dec: (x: i32): i32 = x - 1

total: (fs: [](i32) -> i32, rest: ...(i32) -> i32): i32 = fs[0](1) + rest[0](1)

main: (): i32 {
  fs: [2](i32) -> i32 = [inc, dec]
  gs: [2](i32) -> i32 = [dec, inc]
  fs[0](41) + total(view(&gs), inc) - 2
}
`)
	once(elements,
		"typedef i32 (*oak_0fnptr_i32_to_i32)(i32);\n",
		"typedef struct oak_arr_oak_0fnptr_i32_to_i32_2 { oak_0fnptr_i32_to_i32 v[ 2 ]; } oak_arr_oak_0fnptr_i32_to_i32_2;\n",
		"typedef struct oak_view_oak_0fnptr_i32_to_i32 {\n",
		"    const oak_0fnptr_i32_to_i32* base;\n",
	)
	if strings.Contains(elements, "void v[") || strings.Contains(elements, "oak_view_void") || strings.Contains(elements, "OAK_UNSUPPORTED") {
		t.Errorf("a function-typed element is still spelled void:\n%s", elements)
	}

	// A function type over a record declared after it: the record is named
	// ahead of its definition, once, and defined once.
	later := emit(`
Table: type = struct { steps: [2](R) -> u8, n: u8 }

R: type = struct { a: u8 }

main: (): i32 = 0
`)
	once(later,
		"typedef struct oak_R oak_R;\n",
		"typedef u8 (*oak_0fnptr_oak_R_to_u8)(oak_R);\n",
		"struct oak_R {\n",
	)
	order := []string{"typedef struct oak_R oak_R;", "typedef u8 (*oak_0fnptr_oak_R_to_u8)(oak_R);", "typedef struct oak_Table {", "struct oak_R {"}
	last := -1
	for _, part := range order {
		at := strings.Index(later, part)
		if at <= last {
			t.Errorf("%q is not after what precedes it in the order %q", part, order)
		}
		last = at
	}
}

// The header of a program is written by the same emitters (docs/spec/
// 92-ffi.md section 2.6), so a C consumer has the same names: it builds an
// array of two functions and an array argument with the header's types,
// and calls the exported functions with them.
func TestHeaderNamesUnnamedArgumentsAndFunctionElements(t *testing.T) {
	src := unnamedArgumentTemplates + `
pub pack: (a: [2]u8): Opt[[2]u8] = .Some(a)

pub first: (o: Opt[[2]u8]): u32 = o ?
  | .Some(a) => u32(a[0])
  | .None => u32(0)

pub boxed: (a: [2]u8): Box[[2]u8] = Box { v: a, n: u8(1) }

pub apply: (fs: [2](u8) -> u8, x: u8): u32 {
  f: (u8) -> u8 = fs[1]
  u32(f(x))
}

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
		"typedef struct oak_Opt_arr_u8_2 {",
		"typedef struct oak_Box_arr_u8_2 {",
		"typedef u8 (*oak_0fnptr_u8_to_u8)(u8);",
		"typedef struct oak_arr_oak_0fnptr_u8_to_u8_2 {",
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
static u8 zero(u8 x) { (void)x; return 0; }
static u8 same(u8 x) { return x; }
unsigned int probe_header(void) {
  oak_arr_u8_2 a = { { 30, 9 } };
  oak_arr_oak_0fnptr_u8_to_u8_2 fs = { { zero, same } };
  oak_Box_arr_u8_2 b = oak_boxed(a);
  return oak_first(oak_pack(a)) + oak_apply(fs, 3) + b.v.v[1];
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
