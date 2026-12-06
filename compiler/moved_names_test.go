package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/internal/ice"
)

// A rewrite that writes a name, or moves syntax that holds one, keeps what
// the name means (docs/spec/90-backend.md section 17; moved_names.go).
//
// An identifier carries no resolution, so every stage looks a name up
// again where it stands. Six rewrites could land a name where its spelling
// finds another declaration, and each then built a program that computes
// something the source does not say, or refused one the language accepts:
//
//   - the source inliner spliced a helper that declares its own `pick`
//     into a caller, whose later call of the package's `pick` found the
//     helper's: the built program gave 22 where the source says 21. A
//     helper that declares a function keeps its call now
//     (inlinableBodyWithScalarLocals), and the cells of such helpers hold
//     the value;
//   - the capturing-literal pass moved a literal bound to a local into an
//     arm whose binder is spelled like the parameter the literal reads (51
//     for 11), and lifted a literal that calls a function declared in the
//     body to the package, where the name finds the package's (106 for 7);
//   - the operator rewrite wrote the name of the function an operator is
//     bound to under a function of the body with that name (100 for 3) or
//     a binder with it (refused);
//   - the return lowering threaded the rest of a block into an arm whose
//     binder a function declared there then read (refused, and `oak
//     prove` refuted a true theorem);
//   - derivation wrote parameters `a`, `b`, `v` into helpers of the
//     package, beside a declaration with one of those names (refused);
//   - a deferred statement is copied before a `break`, under whatever
//     binds its names there. What that copy should read is a question of
//     the specification, not settled: the cells of that rewrite hold what
//     every lane does today.
//
// The table below is the family: a program for each rewrite and each kind
// of declaration that can stand between the place a name was resolved and
// the place it lands. In each the two candidates give different values,
// so a name that finds the wrong one is seen. A loop has no variable in
// Oak and there is no `with`; the name a `try` declares is the binder of
// an arm (compiler/try.go), and stands in the table as one.

// movedNameCell is one program of the table.
type movedNameCell struct {
	// pass is the rewrite, name what stands in the way.
	pass, name string
	// want is the value of `call` as the source reads, by the scope rules
	// of docs/spec/10-syntax.md section 3. When refuses is set the
	// language refuses the program, under that code, and want is not read.
	want    int
	refuses string
	// left is set for a program the compiler does not build yet although
	// the source reads as want: the code it stops with.
	left string
	// call is the call of f the theorem and main make; `f()` when empty.
	call string
	body string
}

const (
	movedOpt   = "Opt: type = None | Some: u32\n\n"
	movedApply = "apply: (g: (u32) -> u32, x: u32): u32 = g(x)\n\n"
	movedPlus  = "V: type = struct { x: u32 }\n\noperator(+) plus: (a: V, b: V): V = V { x: a.x + b.x }\n\n"
	movedPoint = "P: type = struct { x: u8 }\n\n"
)

// source is the cell's program: the body, a theorem that states the value
// (when the program has one), and a main that exits with it.
func (c movedNameCell) source() string {
	call := c.call
	if call == "" {
		call = "f()"
	}
	var out strings.Builder
	out.WriteString(c.body)
	if c.refuses == "" {
		fmt.Fprintf(&out, "\nmeans: theorem () { %s == u32(%d) }\n", call, c.want)
	}
	fmt.Fprintf(&out, "\nmain: (): i32 {\n  i32_bits_u32(%s)\n}\n", call)
	return out.String()
}

func movedNameCells() []movedNameCell {
	return []movedNameCell{
		// The source inliner (inline.go): a helper's body is spliced into
		// the caller. A helper that declares a function is not spliced:
		// its cells hold the value with the call kept.
		{pass: "inline", name: "a function the helper declares", want: 21, body: `pub pick: (x: u32, y: u32): u32 = x

inner: (): u32 {
  pick: (x: u32, y: u32): u32 = y
  pick(u32(1), u32(2))
}

f: (): u32 {
  a: u32 = inner()
  b: u32 = pick(u32(1), u32(2))
  a * u32(10) + b
}
`},
		{pass: "inline", name: "a function the helper declares, called twice", want: 44, body: `pub pick: (x: u32, y: u32): u32 = x

inner: (n: u32): u32 {
  pick: (x: u32, y: u32): u32 = y
  pick(u32(1), n)
}

f: (): u32 {
  a: u32 = inner(u32(2))
  b: u32 = inner(u32(4))
  c: u32 = pick(u32(4), u32(9))
  a * u32(10) + b * u32(5) + c
}
`},
		{pass: "inline", name: "a function the helper declares in a block", want: 13, body: `pub pick: (x: u32, y: u32): u32 = x

inner: (): u32 {
  r: u32 = 0
  {
    pick: (x: u32, y: u32): u32 = y
    r = pick(u32(1), u32(2))
  }
  r + pick(u32(1), u32(2))
}

f: (): u32 {
  a: u32 = inner()
  b: u32 = pick(u32(1), u32(2))
  a * u32(4) + b
}
`},
		{pass: "inline", name: "a function the helper declares after naming the package's", want: 13, body: `pub pick: (x: u32, y: u32): u32 = x

inner: (): u32 {
  a: u32 = pick(u32(1), u32(2))
  pick: (x: u32, y: u32): u32 = y
  a + pick(u32(1), u32(2))
}

f: (): u32 {
  a: u32 = inner()
  b: u32 = pick(u32(1), u32(2))
  a * u32(4) + b
}
`},
		{pass: "inline", name: "a function the caller declares, spelled like a binding the helper reads", want: 108, body: `k: u32 = 7

inner: (): u32 = k + u32(100)

f: (): u32 {
  k: (): u32 = u32(1)
  inner() + k()
}
`},
		{pass: "inline", name: "a function the caller declares before the call", want: 12, body: `pub pick: (x: u32, y: u32): u32 = x

inner: (): u32 = pick(u32(1), u32(2))

f: (): u32 {
  pick: (x: u32, y: u32): u32 = y
  a: u32 = inner()
  b: u32 = pick(u32(1), u32(2))
  a * u32(10) + b
}
`},
		{pass: "inline", name: "a function the caller declares after the call", want: 12, body: `pub pick: (x: u32, y: u32): u32 = x

inner: (): u32 = pick(u32(1), u32(2))

f: (): u32 {
  a: u32 = inner()
  pick: (x: u32, y: u32): u32 = y
  b: u32 = pick(u32(1), u32(2))
  a * u32(10) + b
}
`},
		// The helper names the package's function as a value, and the
		// caller's function of that name has its type: a copy under the
		// caller's would be accepted by every check but the one of names.
		{pass: "inline", name: "a function the caller declares, spelled like a function the helper names", want: 12, body: `pub pick: (x: u32, y: u32): u32 = x

inner: (): (u32, u32) -> u32 = pick

f: (): u32 {
  pick: (x: u32, y: u32): u32 = y
  g: (u32, u32) -> u32 = inner()
  g(u32(1), u32(2)) * u32(10) + pick(u32(1), u32(2))
}
`},
		{pass: "inline", name: "the binder of an arm", want: 108, call: "f(.Some(u32(1)))", body: movedOpt + `k: u32 = 7

inner: (): u32 = k + u32(100)

f: (o: Opt): u32 {
  r: u32 = 0
  o ? .Some(k) => { r = inner() + k } | .None => { }
  r
}
`},
		{pass: "inline", name: "the binder of a quantifier", want: 1, body: `k: u8 = 7

inner: (): u8 = k

f: (): u32 {
  all: Bool = forall (k: u8) { inner() == u8(7) }
  all ? u32(1) | u32(0)
}
`},
		{pass: "inline", name: "a parameter of a literal", want: 108, body: movedApply + `k: u32 = 7

inner: (): u32 = k + u32(100)

f: (): u32 = apply(fn(k: u32): u32 = inner() + k, u32(1))
`},
		{pass: "inline", name: "a local declared later in the block", refuses: "OAK-T1003", body: `k: u32 = 7

inner: (): u32 = k + u32(100)

f: (): u32 {
  a: u32 = inner()
  k: u32 = 1
  a + k
}
`},
		// The name a try declares is the binder of an arm (compiler/try.go)
		// and hides the package's k here, where the same declaration
		// without try is refused (OAK-T1003).
		{pass: "inline", name: "the name a try declares", want: 108, body: `Option[T]: type = None | Some: T

k: u32 = 7

some: (): Option[u32] = .Some(u32(1))

inner: (): u32 = k + u32(100)

g: (): Option[u32] {
  k: u32 = try some()
  .Some(inner() + k)
}

f: (): u32 = g() ? .Some(v) => v | .None => u32(0)
`},

		// A generic function the helper declares. An instance of one that
		// reads the body it is declared in is a function of that body: the
		// checker's copy of the template, placed after it in the helper's
		// block (typechecker/local_instances.go).
		{pass: "inline", name: "a generic function the helper declares calls a function it declares", want: 21, body: `pub pick: (x: u32, y: u32): u32 = x

inner: (): u32 {
  pick: (x: u32, y: u32): u32 = y
  use[T]: (a: T): u32 = pick(u32(1), u32(2))
  use(u8(0))
}

f: (): u32 {
  a: u32 = inner()
  b: u32 = pick(u32(1), u32(2))
  a * u32(10) + b
}
`},
		{pass: "inline", name: "a generic function the helper declares, called twice", want: 89, body: `pub pick: (x: u32, y: u32): u32 = x

inner: (n: u32): u32 {
  pick: (x: u32, y: u32): u32 = y
  use[T]: (a: T): u32 = pick(u32(1), u32(3))
  use(u8(0)) + n
}

f: (): u32 {
  a: u32 = inner(u32(2))
  b: u32 = inner(u32(4))
  c: u32 = pick(u32(4), u32(9))
  a * u32(10) + b * u32(5) + c
}
`},
		{pass: "inline", name: "a generic function the helper declares, called at two types", want: 122, body: `pub pick: (x: u32, y: u32): u32 = x

inner: (): u32 {
  pick: (x: u32, y: u32): u32 = y
  use[T]: (a: T): u32 = pick(u32(1), u32(2))
  use(u8(0)) * u32(10) + use(u16(0))
}

f: (): u32 {
  a: u32 = inner()
  b: u32 = pick(u32(1), u32(2))
  a + b * u32(100)
}
`},
		{pass: "inline", name: "a generic function the helper declares calls a generic function it declares", want: 21, body: `pub pick[T]: (x: T, y: u32): u32 = u32(1)

inner: (): u32 {
  pick[T]: (x: T, y: u32): u32 = y
  use[T]: (a: T): u32 = pick(a, u32(2))
  use(u8(0))
}

f: (): u32 {
  a: u32 = inner()
  b: u32 = pick(u8(1), u32(2))
  a * u32(10) + b
}
`},
		{pass: "inline", name: "a generic function the helper declares calls another, which calls a function it declares", want: 21, body: `pub pick: (x: u32, y: u32): u32 = x

inner: (): u32 {
  pick: (x: u32, y: u32): u32 = y
  low[T]: (a: T): u32 = pick(u32(1), u32(2))
  use[T]: (a: T): u32 = low(a)
  use(u8(0))
}

f: (): u32 {
  a: u32 = inner()
  b: u32 = pick(u32(1), u32(2))
  a * u32(10) + b
}
`},
		// The generic function stands above the helper's pick, so it names
		// the package's, and its instance is a function of the program.
		{pass: "inline", name: "a generic function the helper declares above the function it names", want: 121, body: `pub pick: (x: u32, y: u32): u32 = x

inner: (): u32 {
  use[T]: (a: T): u32 = pick(u32(1), u32(2))
  pick: (x: u32, y: u32): u32 = y
  use(u8(0)) * u32(10) + pick(u32(1), u32(2))
}

f: (): u32 {
  a: u32 = inner()
  b: u32 = pick(u32(1), u32(2))
  a * u32(10) + b
}
`},
		// A function with a constraint is checked where it is declared and
		// again in each instance (docs/spec/20-types.md section 11.2).
		{pass: "inline", name: "a constrained generic function the helper declares calls a function it declares", want: 21, body: `XY: type = { x: u32, y: u32 }

P: type = struct { x: u32, y: u32, tag: u32 }

pub pick: (x: u32, y: u32): u32 = x

inner: (): u32 {
  pick: (x: u32, y: u32): u32 = y
  use[T: XY]: (a: T): u32 = pick(u32(1), u32(2))
  p: P = P { x: 3, y: 4, tag: 7 }
  use(p)
}

f: (): u32 {
  a: u32 = inner()
  b: u32 = pick(u32(1), u32(2))
  a * u32(10) + b
}
`},
		{pass: "inline", name: "a generic function of a helper that a helper calls", want: 21, body: `pub pick: (x: u32, y: u32): u32 = x

deep: (): u32 {
  pick: (x: u32, y: u32): u32 = y
  use[T]: (a: T): u32 = pick(u32(1), u32(2))
  use(u8(0))
}

inner: (): u32 {
  v: u32 = deep()
  v
}

f: (): u32 {
  a: u32 = inner()
  b: u32 = pick(u32(1), u32(2))
  a * u32(10) + b
}
`},
		// The helper is called in a template of the caller's body, and
		// the caller declares functions itself: neither is spliced.
		{pass: "inline", name: "a helper called in a generic function of the caller's body", want: 21, body: `pub pick: (x: u32, y: u32): u32 = x

inner: (): u32 {
  pick: (x: u32, y: u32): u32 = y
  pick(u32(1), u32(2))
}

f: (): u32 {
  one: (): u32 = u32(1)
  use[T]: (a: T): u32 {
    v: u32 = inner()
    w: u32 = pick(u32(1), u32(2))
    v * u32(10) + w * one()
  }
  use(u8(0))
}
`},

		// The capturing-literal pass (closures.go): a literal bound to a
		// local moves to its one use.
		{pass: "closure-move", name: "the binder of an arm", want: 11, call: "f(u32(10), .Some(u32(50)))", body: movedOpt + movedApply + `f: (k: u32, o: Opt): u32 {
  g := fn(v: u32): u32 = v + k
  o ? .Some(k) => apply(g, u32(1)) | .None => u32(0)
}
`},
		{pass: "closure-move", name: "the binder of an arm that the arm reads too", want: 61, call: "f(u32(10), .Some(u32(50)))", body: movedOpt + movedApply + `f: (k: u32, o: Opt): u32 {
  g := fn(v: u32): u32 = v + k
  o ? .Some(k) => apply(g, u32(1)) + k | .None => u32(0)
}
`},
		{pass: "closure-move", name: "the binders of two arms", want: 11, call: "f(u32(10), .Some(u32(50)))", body: movedOpt + movedApply + `f: (k: u32, o: Opt): u32 {
  g := fn(v: u32): u32 = v + k
  o ? .Some(k) => (o ? .Some(k) => apply(g, u32(1)) | .None => u32(0)) | .None => u32(0)
}
`},
		{pass: "closure-move", name: "the binder of a quantifier", want: 1, call: "f(u32(10))", body: movedApply + `f: (k: u32): u32 {
  g := fn(v: u32): u32 = v + k
  all: Bool = forall (k: u8) { apply(g, u32(1)) == u32(11) }
  all ? u32(1) | u32(0)
}
`},
		{pass: "closure-move", name: "the name a try declares", want: 61, body: `Option[T]: type = None | Some: T

` + movedApply + `some: (): Option[u32] = .Some(u32(50))

across: (k: u32): Option[u32] {
  g := fn(v: u32): u32 = v + k
  k: u32 = try some()
  .Some(apply(g, u32(1)) + k)
}

f: (): u32 = across(u32(10)) ? .Some(v) => v | .None => u32(0)
`},
		// The literal that takes it then captures the parameter through
		// the one inside it, and a literal lifted with a capturing literal
		// in its body is not specialized again
		// (docs/spec/60-effects-allocation.md section 11).
		{pass: "closure-move", name: "a parameter of a literal", want: 13, left: "OAK-T0401", call: "f(u32(10))", body: movedApply + `f: (k: u32): u32 {
  g := fn(v: u32): u32 = v + k
  apply(fn(k: u32): u32 = apply(g, u32(1)) + k, u32(2))
}
`},
		{pass: "closure-move", name: "a function declared between", want: 111, call: "f(u32(10))", body: movedApply + `helper: (x: u32): u32 = x + u32(100)

f: (k: u32): u32 {
  g := fn(v: u32): u32 = helper(v) + k
  helper: (x: u32): u32 = x + u32(1)
  apply(g, helper(u32(0)))
}
`},
		{pass: "closure-move", name: "a local declared between", refuses: "OAK-T1003", call: "f(u32(10))", body: movedApply + `n: u32 = 7

f: (k: u32): u32 {
  g := fn(v: u32): u32 = v + k + n
  n: u32 = 1
  apply(g, n)
}
`},
		{pass: "closure-move", name: "a use where the local is out of scope", refuses: "OAK-T1001", call: "f(u32(10))", body: movedApply + `f: (k: u32): u32 {
  {
    g := fn(v: u32): u32 = v + k
  }
  apply(g, u32(1))
}
`},
		{pass: "closure-move", name: "a deferred statement after the local", want: 111, call: "f(u32(10), true)", body: movedApply + `f: (k: u32, c: Bool): u32 {
  acc: u32 = 0
  r: u32 = c ? {
    g := fn(v: u32): u32 = v + k
    defer acc = acc + u32(100)
    apply(g, u32(1))
  } | { u32(0) }
  r + acc
}
`},

		// The capturing-literal pass: a literal is lifted to a function of
		// the package.
		{pass: "closure-lift", name: "a function declared in the body", want: 7, body: movedApply + `helper: (x: u32): u32 = x + u32(100)

f: (): u32 {
  k: u32 = 5
  helper: (x: u32): u32 = x + u32(1)
  apply(fn(v: u32): u32 = helper(v) + k, u32(1))
}
`},
		{pass: "closure-lift", name: "a function declared in the body and none in the package", want: 7, body: movedApply + `f: (): u32 {
  k: u32 = 5
  helper: (x: u32): u32 = x + u32(1)
  apply(fn(v: u32): u32 = helper(v) + k, u32(1))
}
`},
		{pass: "closure-lift", name: "a function declared in the body that calls another", want: 18, body: movedApply + `helper: (x: u32): u32 = x + u32(100)
twice: (x: u32): u32 = x + u32(1000)

f: (): u32 {
  k: u32 = 5
  helper: (x: u32): u32 = x + u32(1)
  twice: (x: u32): u32 = helper(helper(x)) * u32(2)
  apply(fn(v: u32): u32 = twice(v) + k, u32(1)) + helper(u32(6))
}
`},
		{pass: "closure-lift", name: "a function declared in the body, named before and after", want: 114, body: movedApply + `helper: (x: u32): u32 = x + u32(100)

f: (): u32 {
  k: u32 = 5
  a: u32 = helper(u32(0))
  helper: (x: u32): u32 = x + u32(1)
  b: u32 = apply(fn(v: u32): u32 = helper(v) + k, u32(1))
  a + b + helper(u32(6))
}
`},
		{pass: "closure-lift", name: "a function declared in the body and two literals", want: 16, body: movedApply + `helper: (x: u32): u32 = x + u32(100)

f: (): u32 {
  k: u32 = 5
  helper: (x: u32): u32 = x + u32(1)
  a: u32 = apply(fn(v: u32): u32 = helper(v) + k, u32(1))
  b: u32 = apply(fn(v: u32): u32 = helper(v) + k + k, u32(1))
  a + b - u32(3)
}
`},
		// A declared function that reads a local of the function around it
		// has no environment on a compiled lane
		// (docs/spec/60-effects-allocation.md section 11).
		{pass: "closure-lift", name: "a function declared in the body, under a generic function of the body", want: 7, body: movedApply + `helper: (x: u32): u32 = x + u32(100)

f: (): u32 {
  helper: (x: u32): u32 = x + u32(1)
  use[T]: (a: T): u32 = apply(fn(v: u32): u32 = helper(v), u32(6))
  use(u8(0))
}
`},
		{pass: "closure-lift", name: "a function declared in the body that reads a local", refuses: "OAK-T0401", body: movedApply + `helper: (x: u32): u32 = x + u32(100)

f: (): u32 {
  k: u32 = 5
  helper: (x: u32): u32 = x + k
  apply(fn(v: u32): u32 = helper(v) + k, u32(1))
}
`},
		{pass: "closure-lift", name: "a function declared in the body and a literal with no capture", want: 2, body: movedApply + `helper: (x: u32): u32 = x + u32(100)

f: (): u32 {
  helper: (x: u32): u32 = x + u32(1)
  apply(fn(v: u32): u32 = helper(v), u32(1))
}
`},
		// A capture is a parameter or an annotated local of the function
		// (docs/spec/60-effects-allocation.md section 11): the binder of an
		// arm or of a quantifier is neither, and the literal is refused.
		{pass: "closure-lift", name: "the binder of an arm beside a capture", refuses: "OAK-T0401", call: "f(u32(10), .Some(u32(50)))", body: movedOpt + movedApply + `b: u32 = 100

f: (k: u32, o: Opt): u32 {
  o ? .Some(b) => apply(fn(v: u32): u32 = v + b + k, u32(1)) | .None => u32(0)
}
`},
		{pass: "closure-lift", name: "the binder of an arm spelled like a capture", refuses: "OAK-T0401", call: "f(u32(10), .Some(u32(50)))", body: movedOpt + movedApply + `f: (k: u32, o: Opt): u32 {
  o ? .Some(k) => apply(fn(v: u32): u32 = v + k, u32(1)) | .None => u32(0)
}
`},
		{pass: "closure-lift", name: "the binder of an arm of another width, spelled like a capture", refuses: "OAK-T0401", call: "f(u32(10), .Some8(u8(200)))", body: `Opt8: type = None8 | Some8: u8

` + movedApply + `f: (k: u32, o: Opt8): u32 {
  o ? .Some8(k) => apply(fn(v: u32): u32 = v + u32(k + k) / u32(2), u32(1)) | .None8 => u32(0)
}
`},
		{pass: "closure-lift", name: "the binder of a quantifier beside a capture", refuses: "OAK-T0401", call: "f(u32(10))", body: movedApply + `f: (k: u32): u32 {
  all: Bool = forall (b: u8) { apply(fn(v: u32): u32 = v + u32(b) + k, u32(1)) == u32(11) + u32(b) }
  all ? u32(1) | u32(0)
}
`},
		{pass: "closure-lift", name: "an unannotated local beside a capture", refuses: "OAK-T0401", call: "f(u32(10))", body: movedApply + `f: (k: u32): u32 {
  n := u32(5)
  apply(fn(v: u32): u32 = v + n + k, u32(1))
}
`},
		// A literal inside a lifted literal is not specialized again.
		{pass: "closure-lift", name: "a parameter of another literal", want: 23, left: "OAK-T0401", call: "f(u32(10))", body: movedApply + `f: (k: u32): u32 {
  apply(fn(w: u32): u32 = apply(fn(v: u32): u32 = v + w + k, u32(1)) + w, u32(6))
}
`},
		{pass: "closure-lift", name: "a parameter of the literal spelled like a binding of the package", want: 18, call: "f(u32(10))", body: movedApply + `v: u32 = 7

f: (k: u32): u32 = apply(fn(v: u32): u32 = v + k, u32(1)) + v
`},
		// The callee is cloned for the call, and a call through its
		// function parameter becomes a call of the lifted literal: the
		// calls that find the parameter, not the ones spelled like it.
		{pass: "closure-lift", name: "a function the callee declares, spelled like its parameter", want: 112, call: "f(u32(10))", body: `apply: (g: (u32) -> u32, x: u32): u32 {
  r: u32 = g(x)
  g: (y: u32): u32 = y + u32(100)
  r + g(x)
}

f: (k: u32): u32 = apply(fn(v: u32): u32 = v + k, u32(1))
`},
		{pass: "closure-lift", name: "the binder of an arm of the callee, spelled like its parameter", want: 111, call: "f(u32(10))", body: movedOpt + `apply: (g: (u32) -> u32, o: Opt): u32 {
  r: u32 = g(u32(1))
  o ? .Some(g) => r + g | .None => r
}

f: (k: u32): u32 = apply(fn(v: u32): u32 = v + k, .Some(u32(100)))
`},
		// The shape is a literal passed to a function of the package
		// (docs/spec/60-effects-allocation.md section 11). One passed to a
		// function declared in a body, or forwarded to one, is outside it,
		// whatever the package declares under that name.
		{pass: "closure-lift", name: "a function declared in the body, spelled like the callee", refuses: "OAK-T0401", call: "f(u32(10))", body: movedApply + `f: (k: u32): u32 {
  apply: (g: (u32) -> u32, x: u32): u32 = g(x) + u32(100)
  apply(fn(v: u32): u32 = v + k, u32(1))
}
`},
		{pass: "closure-lift", name: "a function the callee declares, spelled like the one it forwards to", refuses: "OAK-T0401", call: "f(u32(10))", body: `inner: (g: (u32) -> u32, x: u32): u32 = g(x)

outer: (g: (u32) -> u32, x: u32): u32 {
  inner: (h: (u32) -> u32, y: u32): u32 = h(y) + u32(100)
  inner(g, x)
}

f: (k: u32): u32 = outer(fn(v: u32): u32 = v + k, u32(1))
`},
		// The pass reads which names a literal captures by their spelling:
		// a name the literal binds anywhere is no capture of it, here the
		// parameter j it reads before an arm of its own binds a j.
		{pass: "closure-lift", name: "a name the literal reads and an arm of its own binds", want: 73, left: "OAK-T0401", call: "f(u32(10), u32(60))", body: movedOpt + movedApply + `f: (k: u32, j: u32): u32 = apply(fn(v: u32): u32 {
  r: u32 = v + j + k
  o: Opt = .Some(u32(2))
  o ? .Some(j) => r + j | .None => r
}, u32(1))
`},

		// The operator rewrite (operators.go): an operator becomes a call
		// of the function it is bound to, by name.
		{pass: "operator", name: "a function declared in the body", want: 3, body: movedPlus + `f: (): u32 {
  plus: (a: V, b: V): V = V { x: 100 }
  p := V { x: 1 }
  q := V { x: 2 }
  r := p + q
  r.x
}
`},
		{pass: "operator", name: "a function declared in the body and called by name", want: 103, body: movedPlus + `f: (): u32 {
  plus: (a: V, b: V): V = V { x: 100 }
  p := V { x: 1 }
  q := V { x: 2 }
  r := p + q
  s := plus(p, q)
  r.x + s.x
}
`},
		{pass: "operator", name: "a function declared after the operator", want: 3, body: movedPlus + `f: (): u32 {
  p := V { x: 1 }
  q := V { x: 2 }
  r := p + q
  plus: (a: V, b: V): V = V { x: 100 }
  r.x
}
`},
		{pass: "operator", name: "a function declared in the body, under a generic function of the body", want: 103, body: movedPlus + `f: (): u32 {
  plus: (a: V, b: V): V = V { x: 100 }
  use[T]: (a: T): u32 {
    p := V { x: 1 }
    q := V { x: 2 }
    r := p + q
    s := plus(p, q)
    r.x + s.x
  }
  use(u8(0))
}
`},
		{pass: "operator", name: "the binder of an arm", want: 13, call: "f(.Some(u32(10)))", body: movedOpt + movedPlus + `f: (o: Opt): u32 {
  p := V { x: 1 }
  q := V { x: 2 }
  o ? .Some(plus) => { r := p + q
    r.x + plus } | .None => u32(0)
}
`},
		{pass: "operator", name: "the binders of two arms", want: 63, call: "f(.Some(u32(50)))", body: movedOpt + movedPlus + `f: (o: Opt): u32 {
  p := V { x: 1 }
  q := V { x: 2 }
  o ? .Some(plus) => (o ? .Some(plus) => { r := p + q
    r.x + plus + u32(10) } | .None => u32(0)) | .None => u32(0)
}
`},
		{pass: "operator", name: "the binder of a quantifier", want: 1, body: movedPlus + `f: (): u32 {
  p := V { x: 1 }
  q := V { x: 2 }
  all: Bool = forall (plus: u8) { (p + q).x == u32(3) }
  all ? u32(1) | u32(0)
}
`},
		{pass: "operator", name: "a parameter of a literal", want: 13, body: movedApply + movedPlus + `f: (): u32 = apply(fn(plus: u32): u32 {
  p := V { x: 1 }
  q := V { x: 2 }
  (p + q).x + plus
}, u32(10))
`},
		{pass: "operator", name: "a binder over the operator at another type", want: 60, call: "f(.Some(u32(50)))", body: movedOpt + movedPlus + `f: (o: Opt): u32 {
  p := V { x: 1 }
  q := V { x: 2 }
  s: u32 = (p + q).x
  o ? .Some(plus) => plus + u32(7) + s | .None => u32(0)
}
`},
		{pass: "operator", name: "a local of that name", refuses: "OAK-T1003", body: movedPlus + `f: (): u32 {
  plus: u32 = 10
  p := V { x: 1 }
  q := V { x: 2 }
  (p + q).x + plus
}
`},
		{pass: "operator", name: "a parameter of that name", refuses: "OAK-T1003", call: "f(u32(10))", body: movedPlus + `f: (plus: u32): u32 {
  p := V { x: 1 }
  q := V { x: 2 }
  (p + q).x + plus
}
`},

		// The return lowering (parser/return_bindings.go): the statements
		// after a guard are threaded into the arm that falls through.
		{pass: "return", name: "a function declared after the guard reads the name", want: 7, call: "f(.Some(u32(50)))", body: movedOpt + `k: u32 = 7

f: (o: Opt): u32 {
  o ? .None => { return u32(0) } | .Some(k) => { }
  use: (): u32 = k
  use()
}
`},
		{pass: "return", name: "a function declared after the guard, spelled like the binder", want: 7, call: "f(.Some(u32(50)))", body: movedOpt + `f: (o: Opt): u32 {
  o ? .None => { return u32(0) } | .Some(k) => { }
  k: (): u32 = u32(7)
  k()
}
`},
		{pass: "return", name: "a parameter of a function declared after the guard", want: 57, call: "f(.Some(u32(9)))", body: movedOpt + `k: u32 = 7

f: (o: Opt): u32 {
  o ? .None => { return u32(0) } | .Some(n) => { }
  add: (n: u32): u32 = n + k
  add(u32(50))
}
`},
		{pass: "return", name: "a read after the guard", want: 7, call: "f(.Some(u32(50)))", body: movedOpt + `k: u32 = 7

f: (o: Opt): u32 {
  o ? .None => { return u32(0) } | .Some(k) => { }
  k
}
`},
		{pass: "return", name: "a quantifier after the guard reads the name", want: 1, call: "f(.Some(u32(50)))", body: movedOpt + `k: u8 = 7

f: (o: Opt): u32 {
  o ? .None => { return u32(0) } | .Some(k) => { }
  all: Bool = forall (b: u8) { k == u8(7) || b == k }
  all ? u32(1) | u32(0)
}
`},
		// A literal may not read a binding of the package
		// (docs/spec/60-effects-allocation.md section 11), with or without
		// the guard.
		{pass: "return", name: "a literal after the guard reads the name", refuses: "OAK-T0401", call: "f(.Some(u32(50)))", body: movedOpt + movedApply + `k: u32 = 7

f: (o: Opt): u32 {
  o ? .None => { return u32(0) } | .Some(k) => { }
  apply(fn(v: u32): u32 = v + k, u32(1))
}
`},

		// Derivation (derive.go): a generated helper of the package has
		// parameters and locals of its own.
		{pass: "derive", name: "the parameter of a hash", want: 7, body: `v: u32 = 7

` + movedPoint + `hash_p: (p: P): u64 = derive.hash

f: (): u32 {
  p := P { x: 1 }
  hash_p(p) == hash_p(p) ? v | u32(0)
}
`},
		{pass: "derive", name: "the local of a hash", want: 7, body: `h: u32 = 7

` + movedPoint + `hash_p: (p: P): u64 = derive.hash

f: (): u32 {
  p := P { x: 1 }
  hash_p(p) == hash_p(p) ? h | u32(0)
}
`},
		{pass: "derive", name: "the parameters of an equality", want: 9, body: `a: u32 = 7
b: u32 = 2

` + movedPoint + `same: (l: P, r: P): Bool = derive.equal

f: (): u32 {
  p := P { x: 1 }
  same(p, p) ? a + b | u32(0)
}
`},
		{pass: "derive", name: "the binders of an equality's arms", want: 9, body: movedOpt + `x: u32 = 7
y: u32 = 2

same: (l: Opt, r: Opt): Bool = derive.equal

f: (): u32 = same(.Some(u32(1)), .Some(u32(1))) ? x + y | u32(0)
`},
		{pass: "derive", name: "a function spelled like the parameter", want: 7, body: `v: (): u32 = u32(7)

` + movedPoint + `hash_p: (p: P): u64 = derive.hash

f: (): u32 {
  p := P { x: 1 }
  hash_p(p) == hash_p(p) ? v() | u32(0)
}
`},
	}
}

// movedDeferCell is a program of the deferred-statement rewrite
// (parser/defer.go). The statement is moved to the end of its block and
// copied before each `break` that leaves the block, and its names are
// looked up where it then stands. runs is the value every lane gives, with
// the names read there; written is the value with the names read where
// `defer` stands, -1 when the program would then be refused. Which the
// language means is a decision of the specification
// (docs/spec/10-syntax.md section 4b, rule 4); the test holds the lanes to
// what they do, so that a change is one somebody made.
type movedDeferCell struct {
	name          string
	runs, written int
	call          string
	body          string
}

func movedDeferCells() []movedDeferCell {
	return []movedDeferCell{
		{name: "a break under the binder of an arm", runs: 50, written: 1, call: "f(.Some(u32(50)))", body: movedOpt + `f: (o: Opt): u32 {
  acc: u32 = 0
  i: u32 = 0
  while i < u32(1) {
    h: u32 = 1
    defer acc = acc + h
    i = i + u32(1)
    o ? .Some(h) => { break } | .None => { }
  }
  acc
}
`},
		{name: "a function declared after the statement", runs: 1, written: 7, call: "f()", body: `pick: (): u32 = u32(7)

f: (): u32 {
  acc: u32 = 0
  {
    defer acc = acc + pick()
    pick: (): u32 = u32(1)
    acc = acc + pick() - pick()
  }
  acc
}
`},
		{name: "a break under a function declared in a block", runs: 1, written: 7, call: "f()", body: `pick: (): u32 = u32(7)

f: (): u32 {
  acc: u32 = 0
  i: u32 = 0
  while i < u32(1) {
    defer acc = acc + pick()
    i = i + u32(1)
    {
      pick: (): u32 = u32(1)
      acc = acc + pick() - pick()
      break
    }
  }
  acc
}
`},
		{name: "a local declared after the statement", runs: 5, written: -1, call: "f()", body: `f: (): u32 {
  acc: u32 = 0
  {
    defer acc = acc + h
    h: u32 = 5
  }
  acc
}
`},
	}
}

func (c movedDeferCell) source() string {
	return fmt.Sprintf("%s\nmeans: theorem () { %s == u32(%d) }\n\nmain: (): i32 {\n  i32_bits_u32(%s)\n}\n", c.body, c.call, c.runs, c.call)
}

// movedCellFile is the file a cell is written to for the lanes a test of
// this package does not drive.
func movedCellFile(pass, name string) string {
	return pass + "--" + strings.NewReplacer(" ", "-", ",", "", "'", "").Replace(name) + ".oak"
}

// TestMovedNamesKeepTheirMeaning is the table. Each program is built and
// run on the C lane, where the fail-closed check of moved_names.go is on,
// and run in the interpreter on the checked tree. With
// OAK_MOVED_NAME_CELLS set to a directory the test also writes each
// program there, under a first line that says what the source gives, for
// the lanes a test of this package does not drive: `oak vet`, `oak prove`
// with each solver, `--native` and `oak run`.
func TestMovedNamesKeepTheirMeaning(t *testing.T) {
	dump := os.Getenv("OAK_MOVED_NAME_CELLS")
	write := func(t *testing.T, pass, name, header, source string) {
		if dump == "" {
			return
		}
		if err := os.WriteFile(filepath.Join(dump, movedCellFile(pass, name)), []byte(header+source), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	for _, cell := range movedNameCells() {
		t.Run(cell.pass+"/"+cell.name, func(t *testing.T) {
			t.Parallel()
			source := cell.source()
			header := fmt.Sprintf("// want: %d\n", cell.want)
			if cell.refuses != "" {
				header = "// want: refused\n"
			}
			write(t, cell.pass, cell.name, header, source)
			stopped := cell.refuses
			if stopped == "" {
				stopped = cell.left
			}
			if stopped != "" {
				_, err := New().WithSource("cell.oak", source).EmitC().Get()
				if err == nil || !strings.Contains(err.Error(), stopped) {
					t.Fatalf("the program is not refused with %s: %v\n%s", stopped, err, source)
				}
				if cell.left != "" {
					t.Logf("not built yet: the source gives %d and the compiler stops with %s", cell.want, cell.left)
				}
				return
			}
			_, code, abnormal := buildAndRunFrom(t, "cell", New().WithSource("cell.oak", source))
			if abnormal || code != cell.want {
				t.Errorf("the built program exits %d (abnormal %t), and the source gives %d\n%s", code, abnormal, cell.want, source)
			}
			if got := interpretChecked(t, source); got != int64(cell.want) {
				t.Errorf("the interpreter gives %d on the checked tree, and the source gives %d\n%s", got, cell.want, source)
			}
		})
	}
	for _, cell := range movedDeferCells() {
		t.Run("defer/"+cell.name, func(t *testing.T) {
			t.Parallel()
			source := cell.source()
			header := fmt.Sprintf("// want: %d\n// with the names read where defer stands: %d\n", cell.runs, cell.written)
			if cell.written < 0 {
				header = fmt.Sprintf("// want: %d\n// with the names read where defer stands: refused\n", cell.runs)
			}
			write(t, "defer", cell.name, header, source)
			_, code, abnormal := buildAndRunFrom(t, "cell", New().WithSource("cell.oak", source))
			if abnormal || code != cell.runs {
				t.Errorf("the built program exits %d (abnormal %t); every lane gave %d when this table was made\n%s", code, abnormal, cell.runs, source)
			}
			if got := interpretChecked(t, source); got != int64(cell.runs) {
				t.Errorf("the interpreter gives %d on the checked tree; every lane gave %d when this table was made\n%s", got, cell.runs, source)
			}
			// The interpreter on the tree as parsed, which no checker has
			// read: the parser has moved the statement already.
			if got := interpret(t, source); got != int64(cell.runs) {
				t.Errorf("the interpreter gives %d on the parsed tree; every lane gave %d when this table was made\n%s", got, cell.runs, source)
			}
		})
	}
}

// movedCell returns the program of one cell of the table.
func movedCell(t *testing.T, pass, name string) string {
	t.Helper()
	for _, cell := range movedNameCells() {
		if cell.pass == pass && cell.name == name {
			return cell.source()
		}
	}
	t.Fatalf("the table has no cell %s/%s", pass, name)
	return ""
}

// panicOf runs f and returns what it panicked with, "" when it returned.
func panicOf(f func()) (message string) {
	defer func() {
		if recovered := recover(); recovered != nil {
			message = fmt.Sprint(recovered)
		}
	}()
	f()
	return ""
}

// The check does not rest on the passes being right: with the repair of a
// pass taken out, the program whose value that pass changed does not reach
// a backend. Each row is a wrong value the review's audit of the name
// tables found on every compiled lane.
func TestMovedNameCheckStopsWhatAPassBreaks(t *testing.T) {
	for _, row := range []struct {
		pass, cell string
		unrepaired string
		// finds is what the internal error says of the name.
		finds []string
	}{
		{"inline", "a function the caller declares, spelled like a function the helper names", passInline,
			[]string{"pick at ", "in f, written by the source inliner, finds the function declared in the body at", "meant no binder of the body"}},
		{"operator", "a function declared in the body", passOperators,
			[]string{"plus at ", "in f, written by the operator rewrite, finds the function declared in the body at", "meant no binder of the body"}},
		{"closure-lift", "a function declared in the body", passClosures,
			[]string{"helper at ", "written by the capturing-literal pass, finds no binder of the body", "meant the function declared in the body at"}},
		{"closure-move", "the binder of an arm", passClosures,
			[]string{"k at ", "in f, written by the capturing-literal pass, finds the arm's binder at", "meant the parameter or binder at"}},
	} {
		t.Run(row.pass+"/"+row.cell, func(t *testing.T) {
			source := movedCell(t, row.pass, row.cell)
			comp := New().WithSource("cell.oak", source)
			if _, err := comp.EmitC().Get(); err != nil {
				t.Fatalf("the program does not build: %v\n%s", err, source)
			}
			if _, err := comp.WithCodegenChecks().Check().Get(); err != nil {
				t.Fatalf("the program is not accepted under the checks of the compiled lanes: %v\n%s", err, source)
			}
			comp.unrepairedNames = map[string]bool{row.unrepaired: true}
			lanes := []struct {
				name string
				run  func()
			}{{"a build", func() { _, _ = comp.EmitC().Get() }}}
			if row.unrepaired != passInline {
				// `oak vet` does not run the inliner, which is a build's
				// (Compilation.emitC), so it has none of its names to hold.
				lanes = append(lanes, struct {
					name string
					run  func()
				}{"`oak vet`", func() { _, _ = comp.WithCodegenChecks().Check().Get() }})
			}
			for _, lane := range lanes {
				// The internal error is reported under elaboration, the
				// rewrites, whichever stage the check runs in: type
				// checking for `oak vet`, optimization for a build.
				before := ice.Current()
				message := panicOf(lane.run)
				reported := ice.Current()
				ice.Resume(before)
				if !strings.Contains(message, "a rewrite of the compiler changed what a name means") {
					t.Fatalf("%s without the repair of %s is not stopped: %q\n%s", lane.name, row.unrepaired, message, source)
				}
				if reported != ice.Elaborate {
					t.Errorf("%s: the internal error is reported under %v, want %v", lane.name, reported, ice.Elaborate)
				}
				for _, text := range row.finds {
					if !strings.Contains(message, text) {
						t.Errorf("%s: the internal error does not say %q:\n%s", lane.name, text, message)
					}
				}
				t.Logf("%s: %s", lane.name, message)
			}
			// A command that generates no code keeps no record and pays
			// nothing for the check; it reads the tree as the pass left it.
			if message := panicOf(func() { _, _ = comp.Check().Get() }); message != "" {
				t.Errorf("a compilation without the checks of the compiled lanes panicked: %s", message)
			}
		})
	}
}

// A deferred statement copied before a `break` is not recorded: what its
// names should mean there is not settled (movedDeferCell). The check reads
// such a copy like any other name once somebody records it. Here the test
// records what the copy would mean if a deferred statement named what its
// names mean where `defer` stands, and the check finds the arm's binder.
func TestMovedNameCheckReadsACopiedDeferredStatement(t *testing.T) {
	cell := movedDeferCells()[0]
	tree, err := New().WithSource("cell.oak", cell.source()).Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	var local *ast.VariableDeclaration
	var copied *ast.Identifier
	walkSyntax(reflect.ValueOf(tree.Root), func(node any) bool {
		switch n := node.(type) {
		case *ast.VariableDeclaration:
			if n.Name != nil && n.Name.Value == "h" {
				local = n
			}
		case *ast.MatchArm:
			if binder, binds := armBinder(n.Pattern); binds && binder.Name.Value == "h" {
				walkSyntax(reflect.ValueOf(n.Body), func(inner any) bool {
					if id, isName := inner.(*ast.Identifier); isName && id.Value == "h" {
						copied = id
					}
					return true
				})
			}
		}
		return true
	})
	if local == nil || copied == nil {
		t.Fatalf("the program has no local h or no copy of the deferred statement under the arm's binder\n%s", cell.source())
	}
	names := newMovedNames()
	if failures := names.failures(packageFunctions(tree.Root)); len(failures) != 0 {
		t.Fatalf("a record with nothing in it fails: %v", failures)
	}
	names.record(passDefer, copied, local)
	failures := names.failures(packageFunctions(tree.Root))
	if len(failures) != 1 || !strings.Contains(failures[0], "h at ") ||
		!strings.Contains(failures[0], "written by the deferred-statement rewrite, finds the arm's binder at") ||
		!strings.Contains(failures[0], "meant the local declared at") {
		t.Fatalf("the check does not find the arm's binder under the copy: %v", failures)
	}
	t.Log(failures[0])

	// The record follows a copy of the tree: a compilation that inlines
	// nothing reads the copy its source check typed
	// (compiler/inline_validation.go).
	copies := map[any]reflect.Value{}
	clone := cloneSyntaxGraph(reflect.ValueOf(tree.Root), copies).Interface().(*ast.Program)
	kept := names.copiesOf(copies)
	if len(kept) != 2 {
		t.Fatalf("the record keeps %d copies of a tree of %d nodes, and holds one name and one binder", len(kept), len(copies))
	}
	names.follow(inlineSourceCheck{copies: kept}.copyOf)
	if after := names.failures(packageFunctions(clone)); len(after) != 1 || after[0] != failures[0] {
		t.Fatalf("the record does not follow the copy of the tree: %v", after)
	}
	if stale := names.failures(packageFunctions(tree.Root)); len(stale) != 0 {
		t.Fatalf("the record still holds the tree it was copied from: %v", stale)
	}
}

// The names of an instance are the checker's copies of the names of its
// template (typechecker/local_instances.go), and the check holds each to
// the record of the name it is a copy of. The test records, as the
// capturing-literal pass does for a name of a literal it moves, that the
// `pick` the template calls means the function its body declares. The
// copy in the instance finds that function too. A copy that finds another
// binder than its original must find is the compiler's mistake, as the
// original is. Read without the checker's word on which functions are
// instances, the copy is a name no pass wrote, and the original alone is
// held.
func TestMovedNameCheckHoldsTheNamesOfAnInstance(t *testing.T) {
	const source = `pick: (x: u32, y: u32): u32 = x

f: (): u32 {
  pick: (x: u32, y: u32): u32 = y
  other: (x: u32, y: u32): u32 = x + y
  use[T]: (a: T): u32 = pick(u32(1), u32(2))
  use(u8(0))
}

main: (): i32 = i32_bits_u32(f())
`
	model, err := New().WithSource("cell.oak", source).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	checker := model.TypeChecker
	functions := packageFunctions(model.Tree.Root)
	var declared, other *ast.FunctionStatement
	var original, copied *ast.Identifier
	walkSyntax(reflect.ValueOf(functions), func(node any) bool {
		inner, isFunction := node.(*ast.FunctionStatement)
		if !isFunction || inner.Name == nil {
			return true
		}
		switch ast.SourceSpelling(inner.Name.Value) {
		case "f", "main":
		case "pick":
			if inner.Token.Line == 4 {
				declared = inner
			}
		case "other":
			other = inner
		default:
			// The template and its instance.
			walkSyntax(reflect.ValueOf(inner.Body), func(part any) bool {
				if id, isName := part.(*ast.Identifier); isName && id.Value == "pick" {
					if checker.InstantiatedFunction(inner) {
						copied = id
					} else {
						original = id
					}
				}
				return true
			})
		}
		return true
	})
	if declared == nil || other == nil || original == nil || copied == nil {
		t.Fatalf("the checked program does not hold the two functions of the body (%t, %t), the name in the template (%t) and its copy in an instance (%t)\n%s",
			declared != nil, other != nil, original != nil, copied != nil, source)
	}
	failuresWith := func(meant *ast.FunctionStatement, instances bool) []string {
		names := newMovedNames()
		names.record(passClosures, original, meant)
		if instances {
			names.instancesOf(checker.InstantiatedFunction)
		}
		return names.failures(functions)
	}
	for _, instances := range []bool{true, false} {
		if failures := failuresWith(declared, instances); len(failures) != 0 {
			t.Fatalf("a recorded name and its copy fail where they find what the name must find (the checker's word on instances: %t): %v", instances, failures)
		}
	}
	const (
		held = "pick at 6:25 in f, written by the capturing-literal pass, finds the function declared in the body at 4:3 and meant the function declared in the body at 5:3"
		copy = "pick at 6:25 in f, the copy in an instance of a name written by the capturing-literal pass, finds the function declared in the body at 4:3 and meant the function declared in the body at 5:3"
	)
	failures := failuresWith(other, true)
	if len(failures) != 2 || !slices.Contains(failures, held) || !slices.Contains(failures, copy) {
		t.Fatalf("want the original and its copy stopped, each by its line, got:\n%s", strings.Join(failures, "\n"))
	}
	// Without the checker's word the copy is read as a name no pass wrote.
	if failures := failuresWith(other, false); len(failures) != 1 || failures[0] != held {
		t.Fatalf("want the original alone stopped where no function is known to be an instance, got:\n%s", strings.Join(failures, "\n"))
	}
}

// armBinder returns the binding of a `.Variant(name)` pattern.
func armBinder(pattern ast.Pattern) (*ast.BindingPattern, bool) {
	switch p := pattern.(type) {
	case *ast.BindingPattern:
		return p, true
	case *ast.VariantPattern:
		return armBinder(p.Payload)
	}
	return nil, false
}

// The resolver the passes and the check share finds, for each name of a
// body, the declaration the checker's scope finds
// (docs/spec/10-syntax.md section 3): a local from the statement after its
// declaration, a function declared in a body from its statement and in
// its own body, the binder of an arm in the arm, of a quantifier and of a
// literal in their bodies, and the package's name everywhere else.
func TestNameScopesFindWhatTheCheckerFinds(t *testing.T) {
	const source = `Opt: type = None | Some: u32

apply: (g: (u32) -> u32, x: u32): u32 = g(x)

k: u32 = 7

pick: (): u32 = u32(1)

f: (p: u32, o: Opt): u32 {
  a: u32 = k + p
  b: u32 = pick()
  pick: (): u32 = pick() + u32(1)
  c: u32 = pick()
  d: u32 = o ? .Some(k) => k + a | .None => k
  all: Bool = forall (k: u8) { u32(k) == a }
  e: u32 = apply(fn(k: u32): u32 = k + b, c)
  {
    k: (): u32 = d
    a = k()
  }
  all ? k + e | a
}
`
	tree, err := New().WithSource("scopes.oak", source).Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	var f *ast.FunctionStatement
	for _, statement := range tree.Root.Statements {
		if fn, isFunction := statement.(*ast.FunctionStatement); isFunction && fn.Name.Value == "f" {
			f = fn
		}
	}
	var got []string
	walk := nameWalk{use: func(id *ast.Identifier, scope *nameScope, callee bool) {
		if id.Value != "k" && id.Value != "pick" {
			return
		}
		kind := "the package's"
		switch binder := scope.find(id.Value).(type) {
		case *ast.BindingPattern:
			kind = "the arm's binder"
		case *ast.FunctionStatement:
			kind = fmt.Sprintf("the function declared at line %d", binder.Token.Line)
		case *ast.FunctionParameter:
			kind = fmt.Sprintf("the binder at line %d", binder.Token.Line)
		}
		got = append(got, fmt.Sprintf("%d:%d %s: %s", id.Token.Line, id.Token.Column, id.Value, kind))
	}}
	walk.function(f, nil)
	want := []string{
		"10:12 k: the package's",
		"11:12 pick: the package's",
		"12:19 pick: the function declared at line 12",
		"13:12 pick: the function declared at line 12",
		"14:28 k: the arm's binder",
		"14:45 k: the package's",
		"15:36 k: the binder at line 15",
		"16:36 k: the binder at line 16",
		"19:9 k: the function declared at line 18",
		"21:9 k: the package's",
	}
	if strings.Join(got, "\n") != strings.Join(want, "\n") {
		t.Fatalf("the names of f resolve to\n%s\nand the scope rules give\n%s", strings.Join(got, "\n"), strings.Join(want, "\n"))
	}
}
