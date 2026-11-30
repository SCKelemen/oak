package compiler

import (
	"strings"
	"testing"
)

// An instance of a generic type is fully substituted at any depth: a
// payload or field that applies another generic type to the template's
// own parameters is that type's instance at the arguments
// (docs/spec/20-types.md §11.2). The review found a generic sum whose
// payload applies another generic to its parameter emitted with the
// parameter's name, `oak_T Put;` (adt-patterns-records F5): the checker
// resolved the payload once, at the declaration, and recorded the instance
// Box[T] there. A payload that applies a generic record was rejected
// outright ("expected Pair_T_u8, got Pair_u16_u8").
func TestGenericTypeAppliesAnotherToItsParameters(t *testing.T) {
	for _, tc := range []struct {
		name, source string
	}{
		// The review's reduction, its match made exhaustive.
		{name: "sum in a sum", source: `
Box[T]: type =
  | Put: T
  | Nil

Envelope[T]: type =
  | Wrap: Box[T]
  | Empty

f: (e: Envelope[Bool]): i32 {
  r: i32 = 0
  e ?
    | .Wrap(.Put(true)) -> { r = 1 }
    | .Wrap(.Put(false)) -> { r = 2 }
    | .Wrap(.Nil) -> { r = 4 }
    | .Empty -> { r = 3 }
  r
}

main: (): i32 {
  a: Envelope[Bool] = .Wrap(.Put(false))
  b: Envelope[Bool] = .Wrap(.Nil)
  c: Envelope[Bool] = .Wrap(.Put(true))
  d: Envelope[Bool] = .Empty
  f(a) * 10 + f(b) * 4 + f(c) * 3 + f(d)
}`},
		{name: "record in a sum", source: `
Pair[A, B]: type = struct { a: A, b: B }
Holder[T]: type = Has: Pair[T, u8] | None

sum: (h: Holder[u16]): u16 = h ?
  | .Has(p) => p.a + u16(p.b)
  | .None => u16(0)

main: (): i32 {
  p: Pair[u16, u8]
  p.a = u16(40)
  p.b = u8(2)
  h: Holder[u16] = .Has(p)
  n: Holder[u16] = .None
  i32(sum(h)) + i32(sum(n))
}`},
		{name: "three deep", source: `
Pair[A, B]: type = struct { a: A, b: B }
Box[T]: type = Put: T | Nil
Envelope[T]: type = Wrap: T | Empty
Deep[T]: type = D: Envelope[Box[Pair[T, u8]]] | E

unbox: (b: Box[Pair[u16, u8]]): u16 = b ? | .Put(p) => p.a + u16(p.b) | .Nil => u16(1)
open: (e: Envelope[Box[Pair[u16, u8]]]): u16 = e ? | .Wrap(b) => unbox(b) | .Empty => u16(2)
read: (d: Deep[u16]): u16 = d ? | .D(e) => open(e) | .E => u16(3)

main: (): i32 {
  p: Pair[u16, u8]
  p.a = u16(34)
  p.b = u8(2)
  full: Deep[u16] = .D(.Wrap(.Put(p)))
  nil: Deep[u16] = .D(.Wrap(.Nil))
  empty: Deep[u16] = .D(.Empty)
  none: Deep[u16] = .E
  i32(read(full)) + i32(read(nil)) + i32(read(empty)) + i32(read(none))
}`},
		// Nothing constructs or matches the variant that holds the inner
		// instance: it is laid out all the same.
		{name: "variant never used", source: `
Box[T]: type = Put: T | Nil
Envelope[T]: type = Wrap: Box[T] | Empty

is_empty: (e: Envelope[u8]): Bool = e ?
  | .Wrap(b) => false
  | .Empty => true

main: (): i32 {
  c: Envelope[u8] = .Empty
  is_empty(c) ? i32(42) | i32(1)
}`},
		{name: "two instances", source: `
Box[T]: type = Put: T | Nil
Envelope[T]: type = Wrap: Box[T] | Empty

small: (b: Box[u8]): u8 = b ? | .Put(n) => n | .Nil => u8(0)
wide: (b: Box[u16]): u16 = b ? | .Put(n) => n | .Nil => u16(0)
open8: (e: Envelope[u8]): u8 = e ? | .Wrap(b) => small(b) | .Empty => u8(0)
open16: (e: Envelope[u16]): u16 = e ? | .Wrap(b) => wide(b) | .Empty => u16(0)

main: (): i32 {
  a: Envelope[u8] = .Wrap(.Put(u8(40)))
  b: Envelope[u16] = .Wrap(.Put(u16(2)))
  i32(open8(a)) + i32(open16(b))
}`},
		{name: "parameters in swapped order", source: `
Pair[A, B]: type = struct { a: A, b: B }
Flip[A, B]: type = F: Pair[B, A] | N

get: (f: Flip[u8, u16]): u16 = f ? | .F(p) => p.a + u16(p.b) | .N => u16(0)

main: (): i32 {
  p: Pair[u16, u8]
  p.a = u16(40)
  p.b = u8(2)
  f: Flip[u8, u16] = .F(p)
  i32(get(f))
}`},
		{name: "array of the parameter", source: `
Arr[T]: type = Many: [4]T | None

sum: (a: Arr[u8]): u8 = a ? | .Many(xs) => xs[0] + xs[3] | .None => u8(0)

main: (): i32 {
  xs: [4]u8 = [u8(40), u8(0), u8(0), u8(2)]
  a: Arr[u8] = .Many(xs)
  i32(sum(a))
}`},
		{name: "array of an instance", source: `
Box[T]: type = Put: T | Nil
Row[T]: type = Cells: [2]Box[T] | Bare

unbox: (b: Box[u8]): u8 = b ? | .Put(n) => n | .Nil => u8(0)
total: (r: Row[u8]): u8 = r ? | .Cells(cs) => unbox(cs[0]) + unbox(cs[1]) | .Bare => u8(0)

main: (): i32 {
  cells: [2]Box[u8] = [.Put(u8(40)), .Put(u8(2))]
  r: Row[u8] = .Cells(cells)
  i32(total(r))
}`},
		{name: "const argument in the nested application", source: `
Ring[T, N: u32]: type = struct { buffer: [N]T, count: u32 }
Slot[T]: type = S: Ring[T, 4] | E

last: (s: Slot[u8]): u8 = s ? | .S(r) => r.buffer[3] | .E => u8(0)

main: (): i32 {
  r: Ring[u8, 4]
  r.buffer[3] = u8(42)
  r.count = u32(4)
  s: Slot[u8] = .S(r)
  i32(last(s))
}`},
		{name: "record fields", source: `
Box[T]: type = Put: T | Nil
Pair[A, B]: type = struct { a: A, b: B }
Ring[T, N: u32]: type = struct { buffer: [N]T, count: u32 }
Kit[T, U, N: u32]: type = struct {
  boxed: Box[T]
  swapped: Pair[U, T]
  ring: Ring[T, N]
  deep: Box[Pair[T, Box[U]]]
  cells: [N]Box[U]
}

main: (): i32 {
  k: Kit[u8, u16, 2]
  k.boxed = .Put(u8(10))
  k.swapped.a = u16(10)
  k.swapped.b = u8(5)
  k.ring.buffer[1] = u8(5)
  k.cells[1] = .Put(u16(5))
  inner: Pair[u8, Box[u16]]
  inner.a = u8(2)
  inner.b = .Put(u16(5))
  k.deep = .Put(inner)
  a: u8 = k.boxed ? | .Put(n) => n | .Nil => u8(0)
  c: u16 = k.cells[1] ? | .Put(n) => n | .Nil => u16(0)
  got: Pair[u8, Box[u16]] = k.deep ? | .Put(p) => p | .Nil => inner
  d: u16 = got.b ? | .Put(n) => n | .Nil => u16(0)
  i32(a) + i32(k.swapped.a) + i32(k.swapped.b) + i32(k.ring.buffer[1]) + i32(c) + i32(got.a) + i32(d)
}`},
		// A refinement takes no type parameter (OAK-T0602), so there is no
		// refinement over T: a payload may apply one to a constant, and an
		// instance may be at one.
		{name: "refinements", source: `
Small: type = u8 where value < u8(50)
Under[L: u8]: type = u8 where value < L
Box[T]: type = Put: T | Nil
Envelope[T]: type = Wrap: Box[T] | Empty
Capped[T]: type = Val: Under[50] | Raw: T

unbox: (b: Box[Small]): u8 = b ? | .Put(v) => u8(v) | .Nil => u8(0)
open: (e: Envelope[Small]): u8 = e ? | .Wrap(b) => unbox(b) | .Empty => u8(0)
get: (c: Capped[u16]): u16 = c ? | .Val(v) => u16(u8(v)) | .Raw(n) => n

main: (): i32 {
  e: Envelope[Small] = .Wrap(.Put(Small(u8(30))))
  c: Capped[u16] = .Val(Under[50](u8(10)))
  r: Capped[u16] = .Raw(u16(2))
  i32(open(e)) + i32(get(c)) + i32(get(r))
}`},
		// A record holds a sum whose payload is another sum: the C lane
		// lays the inner one out first, then the outer, then the record.
		{name: "record of a sum of a sum", source: `
Box[T]: type = Put: T | Nil
Envelope[T]: type = Wrap: Box[T] | Empty
Shelf[T]: type = struct { item: Envelope[T], count: u8 }

unbox: (b: Box[u8]): u8 = b ? | .Put(n) => n | .Nil => u8(0)
open: (e: Envelope[u8]): u8 = e ? | .Wrap(b) => unbox(b) | .Empty => u8(0)

main: (): i32 {
  s: Shelf[u8] = Shelf { item: .Wrap(.Put(u8(40))), count: u8(2) }
  i32(open(s.item)) + i32(s.count)
}`},
		{name: "plain record of a sum of a sum", source: `
Inner: type = P: u8 | Q
Outer: type = W: Inner | Z
Holder: type = struct { e: Outer, n: u8 }

inner: (i: Inner): u8 = i ? | .P(n) => n | .Q => u8(0)
outer: (o: Outer): u8 = o ? | .W(i) => inner(i) | .Z => u8(0)

main: (): i32 {
  h: Holder = Holder { e: .W(.P(u8(40))), n: u8(2) }
  i32(outer(h.e)) + i32(h.n)
}`},
		// Zero-initialized storage holds the first variant with a zero
		// payload (docs/spec/30-adts-patterns.md §2): the payload of the
		// instance, not of the declaration.
		{name: "zero value", source: `
Box[T]: type = Put: T | Nil
Pair[A, B]: type = struct { a: A, b: B }
Envelope[T]: type = Wrap: Box[Pair[T, u8]] | Empty

inner: (b: Box[Pair[u16, u8]]): i32 = b ? | .Put(p) => i32(p.a) + i32(p.b) + 42 | .Nil => 1

main: (): i32 {
  e: Envelope[u16]
  e ? | .Wrap(b) => inner(b) | .Empty => 2
}`},
		{name: "generic function builds the instance", source: `
Box[T]: type = Put: T | Nil
Envelope[T]: type = Wrap: Box[T] | Empty

seal[T]: (x: T): Envelope[T] {
  b: Box[T] = .Put(x)
  .Wrap(b)
}
keep[T]: (x: T): T = x

unbox: (b: Box[u8]): u8 = b ? | .Put(n) => n | .Nil => u8(0)
open: (e: Envelope[u8]): u8 = e ? | .Wrap(b) => unbox(b) | .Empty => u8(0)

main: (): i32 {
  e: Envelope[u8] = keep(seal(u8(42)))
  i32(open(e))
}`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := strings.TrimSpace(tc.source) + "\n"
			name := "generic_payload_" + strings.ReplaceAll(tc.name, " ", "_")
			checkOnEveryLane(t, name, func() Compilation { return New().WithSource(name+".oak", src) }, 42, false)
		})
	}
}

// A generic type may name its own instance where it does not store it:
// through a typed index, Node[T]: type = struct { next: Idx[Node[T]], val:
// T } (docs/spec/20-types.md §11.2). An instance of a generic record was
// kept only after its fields were resolved, so the field began the same
// instantiation again and the compiler overflowed its stack. The sum was
// rejected instead ("expected Idx_Chain_T, got Idx_Chain_u8").
func TestGenericTypeNamesItselfThroughATypedIndex(t *testing.T) {
	for _, tc := range []struct {
		name, source string
	}{
		{name: "record", source: `
Idx[T]: type = struct { raw: u32 }
Node[T]: type = struct { next: Idx[Node[T]], val: T }

after: (n: Node[u8]): u32 = n.next.raw
follow: (n: Node[u8]): Idx[Node[u8]] = n.next

main: (): i32 {
  n: Node[u8]
  n.val = 35
  n.next.raw = 7
  i: Idx[Node[u8]] = follow(n)
  after(n) == u32(7) && i.raw == u32(7) ? i32(n.val) + 7 | 1
}`},
		{name: "sum", source: `
Idx[T]: type = struct { raw: u32 }
Chain[T]: type = Link: Idx[Chain[T]] | End: T

next: (c: Chain[u8]): u32 = c ? | .Link(i) => i.raw | .End(v) => u32(v)

main: (): i32 {
  i: Idx[Chain[u8]]
  i.raw = 40
  a: Chain[u8] = .Link(i)
  b: Chain[u8] = .End(u8(2))
  next(a) + next(b) == u32(42) ? 42 | 1
}`},
		{name: "record and sum", source: `
Idx[T]: type = struct { raw: u32 }
Opt[T]: type = Some: T | None
Cell[T]: type = struct { val: T, link: Opt[Idx[Cell[T]]] }

link: (c: Cell[u8]): u32 = c.link ? | .Some(i) => i.raw | .None => u32(0)

main: (): i32 {
  i: Idx[Cell[u8]]
  i.raw = 7
  c: Cell[u8]
  c.val = 35
  c.link = .Some(i)
  link(c) == u32(7) ? i32(c.val) + 7 | 1
}`},
		{name: "two records", source: `
Idx[T]: type = struct { raw: u32 }
Ping[T]: type = struct { val: T, pong: Idx[Pong[T]] }
Pong[T]: type = struct { val: T, ping: Idx[Ping[T]] }

reach: (p: Ping[u8], q: Pong[u8]): u32 = p.pong.raw + q.ping.raw

main: (): i32 {
  p: Ping[u8]
  p.val = 30
  p.pong.raw = 3
  q: Pong[u8]
  q.val = 5
  q.ping.raw = 4
  reach(p, q) == u32(7) ? i32(p.val) + i32(q.val) + 7 | 1
}`},
		// A generic function at the record's instance and at its typed
		// index: the instance the field names is the one the call names.
		{name: "generic functions at the instances", source: `
Idx[T]: type = struct { raw: u32 }
Node[T]: type = struct { next: Idx[Node[T]], val: T }

keep[T]: (x: T): T = x
value[T]: (n: Node[T]): T = n.val
raw_of[T]: (i: Idx[T]): u32 = i.raw

main: (): i32 {
  n: Node[u8]
  n.val = 35
  n.next.raw = 7
  m: Node[u8] = keep(n)
  i: Idx[Node[u8]] = keep(m.next)
  raw_of(i) == u32(7) && raw_of(m.next) == u32(7) ? i32(value(m)) + 7 | 1
}`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := strings.TrimSpace(tc.source) + "\n"
			name := "generic_typed_index_" + strings.ReplaceAll(tc.name, " ", "_")
			checkOnEveryLane(t, name, func() Compilation { return New().WithSource(name+".oak", src) }, 42, false)
		})
	}
}

// The template and the type its payload applies may come from another
// package, and the instance from a third place.
func TestGenericPayloadAcrossPackages(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": helloManifest,
		"shapes/shapes.oak": `package shapes

pub Box[T]: type = Put: T | Nil
pub Pair[A, B]: type = struct { a: A, b: B }
pub Envelope[T]: type = Wrap: Box[Pair[T, u8]] | Empty

pub unbox: (b: Box[Pair[u16, u8]]): u16 = b ? | .Put(p) => p.a + u16(p.b) | .Nil => u16(0)
`,
		"main.oak": `package main

import("example.com/hello/shapes")

Outer[T]: type = Sealed: shapes.Envelope[T] | Open

open: (e: shapes.Envelope[u16]): u16 = e ? | .Wrap(b) => shapes.unbox(b) | .Empty => u16(0)
read: (o: Outer[u16]): u16 = o ? | .Sealed(e) => open(e) | .Open => u16(0)

main: (): i32 = {
  p: shapes.Pair[u16, u8]
  p.a = u16(40)
  p.b = u8(2)
  o: Outer[u16] = .Sealed(.Wrap(.Put(p)))
  i32(read(o))
}
`,
	})
	checkOnEveryLane(t, "generic_payload_imported", func() Compilation { return New().WithPackageDir(root) }, 42, false)
}

// The emitted C names no type parameter: every instance the program's
// types reach is laid out, and the declarations are not.
func TestGenericPayloadEmitsNoParameterName(t *testing.T) {
	const source = `
Box[T]: type = Put: T | Nil
Pair[A, B]: type = struct { a: A, b: B }
Envelope[T]: type = Wrap: Box[Pair[T, u8]] | Empty

main: (): i32 {
  e: Envelope[u16] = .Empty
  e ? | .Wrap(b) => 1 | .Empty => 42
}
`
	output, err := New().WithSource("generic_payload_names.oak", source).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, unwanted := range []string{"oak_T", "oak_A", "oak_B", "oak_Box_T", "oak_Pair_T_u8", "oak_Box_Pair_T_u8"} {
		if strings.Contains(output, unwanted+" ") || strings.Contains(output, unwanted+";") {
			t.Errorf("the emitted C names %s", unwanted)
		}
	}
	for _, wanted := range []string{"oak_Envelope_u16", "oak_Box_Pair_u16_u8", "oak_Pair_u16_u8"} {
		if !strings.Contains(output, "} "+wanted+";") {
			t.Errorf("the emitted C does not define %s", wanted)
		}
	}
}
