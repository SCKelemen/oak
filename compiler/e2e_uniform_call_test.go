package compiler

import (
	"strings"
	"testing"
)

// Uniform call syntax (docs/spec/10-syntax.md section 13, ml ask 5.2):
// recv.f(args) is f(recv, args...) when recv's type has no method or field
// named f and a function f is visible at the call site. Chaining reads left
// to right, primitives and records alike are receivers, generic functions
// resolve as for any call, and a method declared for an ADT receiver still
// wins. Compiled and interpreted programs agree.
func TestE2EUniformCallSyntax(t *testing.T) {
	src := `
Vec: type = struct { x: f32, y: f32 }
scale: (v: Vec, k: f32): Vec = Vec { x: v.x * k, y: v.y * k }
norm1: (v: Vec): f32 = v.x + v.y
double: (x: u32): u32 = x + x
first[T]: (xs: []T): T = xs[0]

Shape: type = Dot | Line: u32
length: (s: Shape): u32 = s ? | .Dot => u32(1) | .Line(n) => n

main: (): i32 {
  v: Vec = Vec { x: 1.0, y: 2.0 }
  chained: f32 = v.scale(2.0).norm1()          // norm1(scale(v, 2.0)) = 6
  prim: u32 = u32(21).double()                 // 42
  xs: [3]u32 = [7, 8, 9]
  head: u32 = view(&xs).first()                // first[u32](view(&xs)) = 7
  s: Shape = .Line(u32(5))
  free: u32 = s.length()                       // an ADT receiver: length(s) = 5
  chained == 6.0 && prim == u32(42) && head == u32(7) && free == u32(5) ? 42 | 1
}
`
	code, abnormal := buildAndRun(t, "uniformcall", src)
	if abnormal || code != 42 {
		t.Fatalf("compiled exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
	if got := interpretChecked(t, src); got != 42 {
		t.Fatalf("interpreter main() = %d, want 42", got)
	}
	out, err := New().WithSource("uniformcall.oak", src).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	// The lowering is the plain call: no dispatch table, no thunk.
	for _, want := range []string{"oak_norm1( oak_scale( v, ", "oak_double( ", "oak_length( s )"} {
		if !strings.Contains(out, want) {
			t.Fatalf("emitted C lacks %q", want)
		}
	}
}

// Across packages, recv.f(args) reaches an exported function f of the
// package that declares recv's type without naming the alias, and never an
// unexported one; a field is never callable this way; an unknown name is
// an error that names the receiver type.
func TestE2EUniformCallAcrossPackages(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": "module example.com/ufcs\noak 0.1.0\n",
		"geo/geo.oak": `package geo
pub Point: type = struct { x: i32, y: i32 }
pub make: (x: i32, y: i32): Point = Point { x: x, y: y }
pub shift: (p: Point, dx: i32): Point = Point { x: p.x + dx, y: p.y }
pub sum: (p: Point): i32 = p.x + p.y
hidden: (p: Point): i32 = 0
`,
		"main.oak": `package main
import("example.com/ufcs/geo")
main: (): i32 {
  p: geo.Point = geo.make(1, 2)
  p.shift(39).sum()
}
`,
	})
	_, code, abnormal := buildAndRunFrom(t, "ufcs", New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
	rejected := writeModule(t, map[string]string{
		"oak.mod": "module example.com/ufcs2\noak 0.1.0\n",
		"geo/geo.oak": `package geo
pub Point: type = struct { x: i32, y: i32 }
pub make: (x: i32, y: i32): Point = Point { x: x, y: y }
hidden: (p: Point): i32 = 0
`,
		"main.oak": `package main
import("example.com/ufcs2/geo")
main: (): i32 { geo.make(1, 2).hidden() }
`,
	})
	_, err := New().WithPackageDir(rejected).Check().Get()
	if err == nil || !strings.Contains(err.Error(), "no method or function hidden") {
		t.Fatalf("unexported function reachable through uniform call syntax: %v", err)
	}
	cases := []struct{ name, src, want string }{
		{"field", "Vec: type = struct { x: f32, y: f32 }\nmain: (): i32 {\n  v: Vec = Vec { x: 1.0, y: 2.0 }\n  v.x()\n  0\n}", "x is a field of Vec, not a function"},
		{"unknown", "Vec: type = struct { x: f32, y: f32 }\nmain: (): i32 {\n  v: Vec = Vec { x: 1.0, y: 2.0 }\n  v.norm()\n  0\n}", "no method or function norm for Vec"},
		{"arity", "Vec: type = struct { x: f32, y: f32 }\nscale: (v: Vec, k: f32): Vec = v\nmain: (): i32 {\n  v: Vec = Vec { x: 1.0, y: 2.0 }\n  w: Vec = v.scale()\n  0\n}", "argument"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			_, err := New().WithSource(c.name+".oak", c.src).Check().Get()
			if err == nil || !strings.Contains(err.Error(), c.want) {
				t.Fatalf("error = %v, want mention of %q", err, c.want)
			}
		})
	}
}

// A method declared for an ADT receiver wins over a free function of the
// same name: with both declared, s.size() has the method's type.
func TestUniformCallMethodPrecedence(t *testing.T) {
	src := `
Shape: type = Dot | Line: u32
fn (s: Shape) size(): u32 = s ? | .Dot => u32(1) | .Line(n) => n
size: (s: Shape): Bool = true
main: (): i32 {
  s: Shape = .Line(u32(5))
  n: u32 = s.size()
  i32_bits_u32(n)
}
`
	if _, err := New().WithSource("precedence.oak", src).Check().Get(); err != nil {
		t.Fatalf("the method should win: %v", err)
	}
	// Without the method, the same call is the free function and the u32
	// binding is a type error.
	free := `
Shape: type = Dot | Line: u32
size: (s: Shape): Bool = true
main: (): i32 {
  s: Shape = .Line(u32(5))
  n: u32 = s.size()
  i32_bits_u32(n)
}
`
	if _, err := New().WithSource("free.oak", free).Check().Get(); err == nil {
		t.Fatalf("a Bool result bound to u32 should be rejected")
	}
}

// The label of recv.f(args) names the function an identifier f names at
// the call (docs/spec/10-syntax.md section 13). Elaboration gives a
// function spelled like a builtin, a member of a package and a name an
// import binds an internal name at every identifier, and leaves a member
// label as it is written, so the label was looked up under a spelling no
// function has: the root's `len` and a package's private function were
// `no method or function` on every lane. Each program exits 42, compiled
// and interpreted.
func TestE2EUniformCallNamesWhatAnIdentifierNames(t *testing.T) {
	const vec = "Vec: type = struct { x: u32, y: u32 }\n"
	const fortyTwo = "main: (): i32 = f() == u32(42) ? 42 | 1\n"
	for name, src := range map[string]string{
		"a function of the root named like a builtin": vec + "len: (v: Vec): u32 = v.x + v.y\n" +
			"f: (): u32 {\n  v := Vec { x: 40, y: 2 }\n  v.len()\n}\n" + fortyTwo,
		"a parameter of function type named like a builtin": vec + "sum: (v: Vec): u32 = v.x + v.y\n" +
			"apply: (v: Vec, len: (Vec) -> u32): u32 = v.len()\n" +
			"f: (): u32 {\n  v := Vec { x: 40, y: 2 }\n  apply(v, sum)\n}\n" + fortyTwo,
		"a function declared in a body, named like a builtin": vec +
			"f: (): u32 {\n  len: (w: Vec): u32 = w.x + w.y\n  v := Vec { x: 40, y: 2 }\n  v.len()\n}\n" + fortyTwo,
		// The call above the declaration is the root's function, and the
		// one below it the body's (section 3).
		"a function declared in a body that hides the root's": vec + "len: (v: Vec): u32 = v.x + v.y\n" +
			"f: (): u32 {\n  v := Vec { x: 1, y: 2 }\n  a: u32 = v.len()\n  len: (w: Vec): u32 = w.x * w.y + u32(10)\n  a * u32(10) + v.len()\n}\n" + fortyTwo,
		// The same, with ordinary names: what it always did.
		"a function declared in a body that hides the root's, by another name": vec + "norm1: (v: Vec): u32 = v.x + v.y\n" +
			"f: (): u32 {\n  v := Vec { x: 1, y: 2 }\n  a: u32 = v.norm1()\n  norm1: (w: Vec): u32 = w.x * w.y + u32(10)\n  a * u32(10) + v.norm1()\n}\n" + fortyTwo,
	} {
		t.Run(name, func(t *testing.T) {
			if code, abnormal := buildAndRun(t, "uniform_names", src); abnormal || code != 42 {
				t.Fatalf("compiled exit = (%d, abnormal=%v), want 42", code, abnormal)
			}
			if got := interpretChecked(t, src); got != 42 {
				t.Fatalf("interpreter main() = %d, want 42", got)
			}
		})
	}
}

// Inside a package, recv.f(args) is the package's function f: its own,
// exported or not, whatever the receiver's type is, and never a function
// of the root package, which no package imports. The label was looked up
// as it is written in the one scope the checker has, where the root's
// functions stand under their own names: a package could not call its
// private function this way, and where the root declared a function of
// the name, the call in the package took the root's. `geo.total` returned
// 50 where the source says 3, on every lane, after `oak vet` had accepted
// the program.
func TestE2EUniformCallInsideAPackage(t *testing.T) {
	const geo = "package geo\npub Vec: type = struct { x: u32, y: u32 }\npub make: (x: u32, y: u32): Vec = Vec { x: x, y: y }\n"
	module := func(geoRest, main string) string {
		return writeModule(t, map[string]string{
			"oak.mod":     "module example.com/ufcs\noak 0.1.0\n",
			"geo/geo.oak": geo + geoRest,
			"main.oak":    "package main\nimport(\"example.com/ufcs/geo\")\n" + main,
		})
	}
	for name, c := range map[string]struct {
		geo, main string
		exit      int
	}{
		"a private function of the package": {
			"norm1: (v: Vec): u32 = v.x + v.y\npub total: (v: Vec): u32 = v.norm1() + u32(39)\n",
			"main: (): i32 {\n  v := geo.make(u32(1), u32(2))\n  i32_bits_u32(geo.total(v))\n}\n", 42},
		"a private function on a number": {
			"double: (x: u32): u32 = x * u32(2)\npub quad: (x: u32): u32 = x.double().double()\n",
			"main: (): i32 = i32_bits_u32(geo.quad(u32(10)) + u32(2))\n", 42},
		"a function of the package named like a builtin": {
			"pub len: (v: Vec): u32 = v.x + v.y\npub total: (v: Vec): u32 = v.len() + u32(4)\n",
			"main: (): i32 {\n  v := geo.make(u32(1), u32(2))\n  i32_bits_u32(geo.total(v) * u32(5) + v.len() + u32(4))\n}\n", 42},
		// The root declares a function of the name the package calls: the
		// package's is 3, the root's 50.
		"the package's function beside the root's": {
			"norm1: (v: Vec): u32 = v.x + v.y\npub total: (v: Vec): u32 = v.norm1()\n",
			"norm1: (v: geo.Vec): u32 = u32(50)\nmain: (): i32 {\n  v := geo.make(u32(1), u32(2))\n  i32_bits_u32(geo.total(v) + v.norm1() - u32(11))\n}\n", 42},
		// The control: the same package with a plain call.
		"the package's function beside the root's, called plainly": {
			"norm1: (v: Vec): u32 = v.x + v.y\npub total: (v: Vec): u32 = norm1(v)\n",
			"norm1: (v: geo.Vec): u32 = u32(50)\nmain: (): i32 {\n  v := geo.make(u32(1), u32(2))\n  i32_bits_u32(geo.total(v) + norm1(v) - u32(11))\n}\n", 42},
	} {
		t.Run(name, func(t *testing.T) {
			root := module(c.geo, c.main)
			_, code, abnormal := buildAndRunFrom(t, "ufcs_package", New().WithPackageDir(root))
			if abnormal || code != c.exit {
				t.Fatalf("compiled exit = (%d, abnormal=%v), want %d", code, abnormal, c.exit)
			}
			if got := interpretCheckedCompilation(t, New().WithPackageDir(root)); got != int64(c.exit) {
				t.Fatalf("interpreter main() = %d, want %d", got, c.exit)
			}
		})
	}
	// What a package does not declare is not found in the root: a package
	// does not see its importer, and the root's function named like a
	// builtin is the root's alone.
	for name, c := range map[string]struct{ geo, main, want string }{
		"a function only the root declares": {
			"pub total: (v: Vec): u32 = v.norm1()\n",
			"norm1: (v: geo.Vec): u32 = u32(50)\nmain: (): i32 = i32_bits_u32(geo.total(geo.make(u32(1), u32(2))))\n",
			"no method or function norm1"},
		"a function named like a builtin that only the root declares": {
			"pub total: (v: Vec): u32 = v.len()\n",
			"len: (v: geo.Vec): u32 = v.x + v.y\nmain: (): i32 = i32_bits_u32(geo.total(geo.make(u32(1), u32(2))))\n",
			"no method or function len"},
		"a private function of another package": {
			"norm1: (v: Vec): u32 = v.x + v.y\npub total: (v: Vec): u32 = v.norm1()\n",
			"main: (): i32 = i32_bits_u32(geo.make(u32(1), u32(2)).norm1())\n",
			"no method or function norm1"},
	} {
		t.Run(name, func(t *testing.T) {
			_, err := New().WithPackageDir(module(c.geo, c.main)).Check().Get()
			if err == nil || !strings.Contains(err.Error(), c.want) {
				t.Fatalf("error = %v, want mention of %q", err, c.want)
			}
		})
	}
}
