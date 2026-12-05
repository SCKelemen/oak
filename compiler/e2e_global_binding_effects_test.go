package compiler

// Global effects by binding (docs/spec/50-borrowing.md section 2;
// docs/spec/83-modules.md section 7, "Scope is per package"). The
// elaborated program is one flat tree in which the root package keeps its
// source names, so a binding of an imported package can be spelled like a
// global of the root, and a function value like a function of the root. A
// callee's summary counts a name as a global only where the name denotes
// one there: e2e_global_effects_shadowing_test.go has a parameter, a local
// and a match binding, and the cases here are the ones it lacks. A call
// through a value is no call of the function spelled the same, and a
// caller is held to a callee's effect on a global only through loans of
// that global (borrowchecker/global_effects.go).

import (
	"strings"
	"testing"
)

// bindingsModule is a module whose root package imports the package lib,
// and the package mid, which imports lib too, when one is given.
func bindingsModule(t *testing.T, library, middle, root string) string {
	t.Helper()
	files := map[string]string{
		"oak.mod":     "module example.com/bindings\noak 0.1.0\n",
		"lib/lib.oak": "package lib\n\n" + library,
	}
	imports := "import(\"example.com/bindings/lib\")\n"
	if middle != "" {
		files["mid/mid.oak"] = "package mid\n\nimport(\"example.com/bindings/lib\")\n\n" + middle
		imports += "import(\"example.com/bindings/mid\")\n"
	}
	files["main.oak"] = "package main\n\n" + imports + "\n" + root
	return writeModule(t, files)
}

// libraryFill writes through a span parameter named dst.
const libraryFill = `pub fill: (dst: [*]u8, value: u8): () {
  i: u32 = 0
  while i < len(dst) {
    dst[i] = value
    i = i + 1
  }
}
`

// Each program lends a global of the root package to a function of another
// package in which a binding has the global's spelling.
var globalNamedLikeBinding = []struct{ name, library, root string }{
	{"a parameter two calls deep", `inner: (dst: [*]u8, value: u8): () {
  dst[0] = value
}

pub outer: (cells: [*]u8, value: u8): () {
  inner(cells, value)
}
`, `dst: [4]u8

main: (): i32 {
  s: [*]u8 = span(&dst)
  lib.outer(s, u8(42))
  i32(s[0])
}
`},
	// The local is an owner itself, an array.
	{"a local array of the callee", `pub total: (cells: [*]u8): u8 {
  dst: [2]u8
  dst[0] = cells[0]
  dst[1] = cells[1]
  cells[2] = dst[0] + dst[1]
  cells[2]
}
`, `dst: [4]u8

main: (): i32 {
  s: [*]u8 = span(&dst)
  s[0] = u8(40)
  s[1] = u8(2)
  i32(lib.total(s))
}
`},
	{"a field name", `Slot: type = struct { dst: u8, src: u8 }

pub move: (cells: [*]u8, value: u8): u8 {
  slot: Slot = Slot { dst: u8(0), src: value }
  slot.dst = slot.src
  cells[0] = slot.dst
  slot.dst
}
`, `dst: [4]u8

main: (): i32 {
  s: [*]u8 = span(&dst)
  moved: u8 = lib.move(s, u8(42))
  i32(s[0])
}
`},
	{"a quantifier binder", `pub settle: (cells: [*]u8, value: u8): Bool {
  cells[0] = value
  forall (dst: u8) { u32(dst) < u32(256) }
}
`, `dst: [4]u8

main: (): i32 {
  s: [*]u8 = span(&dst)
  lib.settle(s, u8(42)) ? i32(s[0]) | 7
}
`},
	{"a function literal parameter", `pub offset: (value: u8): u8 {
  next: (u8) -> u8 = fn(dst: u8): u8 = dst + u8(1)
  value
}
`, `dst: [4]u8

main: (): i32 {
  s: [*]u8 = span(&dst)
  s[0] = lib.offset(u8(42))
  i32(s[0])
}
`},
	// Two owners of one spelling: the library counts in its own table, and
	// the root's table, lent as a span, keeps what the root wrote.
	{"a global of the library", `table: [4]u8

pub bump: (): u8 {
  table[0] = table[0] + u8(1)
  table[0]
}
`, `table: [4]u8

main: (): i32 {
  s: [*]u8 = span(&table)
  s[0] = u8(40)
  first: u8 = lib.bump()
  second: u8 = lib.bump()
  i32(s[0] + second)
}
`},
	// The library function holds a span of its own local across a call it
	// cannot see into. That call may reach every global, the root's
	// scratch among them, and the local is none of them.
	{"a local the callee has borrowed", `pub run: (step: (u8) -> u8): u8 {
  scratch: [2]u8
  s: [*]u8 = span(&scratch)
  s[0] = u8(41)
  step(s[0])
}
`, `scratch: [4]u8

inc: (x: u8): u8 = x + u8(1)

main: (): i32 {
  scratch[0] = lib.run(inc)
  i32(scratch[0])
}
`},
}

// globalNamedLikeBindingTour calls every library function of the table
// from one root and exits 42 when each did what it says.
const globalNamedLikeBindingTour = `dst: [4]u8
table: [4]u8
scratch: [4]u8

inc: (x: u8): u8 = x + u8(1)

main: (): i32 {
  scratch[0] = lib.run(inc)
  s: [*]u8 = span(&dst)
  s[1] = u8(1)
  lib.outer(s, u8(2))
  sum: u8 = lib.total(s)
  moved: u8 = lib.move(s, u8(5))
  settled: Bool = lib.settle(s, u8(6))
  kept: u8 = lib.offset(u8(9))
  t: [*]u8 = span(&table)
  t[0] = u8(7)
  first: u8 = lib.bump()
  second: u8 = lib.bump()
  filled: Bool = s[0] == u8(6) && s[1] == u8(1) && s[2] == u8(3)
  returned: Bool = sum == u8(3) && moved == u8(5) && settled && kept == u8(9)
  apart: Bool = t[0] == u8(7) && first == u8(1) && second == u8(2)
  filled && returned && apart ? i32(scratch[0]) | 7
}
`

func TestE2EGlobalNamedLikeCalleeBinding(t *testing.T) {
	var libraries []string
	for _, c := range globalNamedLikeBinding {
		libraries = append(libraries, c.library)
		t.Run(c.name, func(t *testing.T) {
			if _, err := New().WithPackageDir(bindingsModule(t, c.library, "", c.root)).Check().Get(); err != nil {
				t.Fatalf("as written: %v", err)
			}
			if _, err := New().WithPackageDir(bindingsModule(t, c.library, "", c.root)).EmitC().Get(); err != nil {
				t.Fatalf("as built: %v", err)
			}
		})
	}
	tour := bindingsModule(t, strings.Join(libraries, "\n"), "", globalNamedLikeBindingTour)
	if exit, abnormal := buildPackageAndRun(t, New().WithPackageDir(tour)); abnormal || exit != 42 {
		t.Fatalf("compiled: exit %d abnormal=%v, want 42", exit, abnormal)
	}
}

// The same with the standard library on the other side: the program of the
// report (requests note, D18), where bytes.fill has a parameter dst, and a
// program whose global is spelled like a local that processnative borrows
// across a call to the host. That one failed inside the library's source.
func TestE2EGlobalNamedLikeLibraryBinding(t *testing.T) {
	for _, c := range []struct{ name, source string }{
		{"a parameter of bytes.fill", `import("bytes")

dst: [4]u8

main: (): i32 {
  bytes.fill(span(&dst), u8(7))
  dst[0] == u8(7) ? 42 | 1
}
`},
		{"a local of processnative", `import("processnative")

one: [1]u8

main: (): i32 {
  size: u64 = processnative.processnative_args_size()
  size > u64(0) && one[0] == u8(0) ? 42 | 1
}
`},
	} {
		t.Run(c.name, func(t *testing.T) {
			// One file that imports a package, as `oak build file.oak` takes it.
			program := func() Compilation {
				return New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": c.source})
			}
			if _, err := program().Check().Get(); err != nil {
				t.Fatalf("as written: %v", err)
			}
			if exit, abnormal := buildPackageAndRun(t, program()); abnormal || exit != 42 {
				t.Fatalf("compiled: exit %d abnormal=%v, want 42", exit, abnormal)
			}
		})
	}
}

// libraryTable is a library with a global of its own that it exports,
// writes and reads.
const libraryTable = `pub table: [4]u8

pub poke: (): () {
  table[0] = u8(1)
}

pub peek: (): u8 {
  table[0]
}
`

// The other direction: a callee that does reach the global its caller has
// lent is still refused, whatever its bindings are spelled like. Each
// fixture is checked as written and as built, and the two agree.
func TestGlobalReachedByCalleeStaysRejected(t *testing.T) {
	for _, c := range []struct{ name, library, middle, root, diagnostic string }{
		{"the callee writes its exported global under the caller's view", libraryTable, "", `main: (): i32 {
  v: []u8 = view(&lib.table)
  lib.poke()
  i32(v[0])
}
`, "OAK-B0103"},
		{"the callee reads its exported global under the caller's span", libraryTable, "", `main: (): i32 {
  s: [*]u8 = span(&lib.table)
  seen: u8 = lib.peek()
  i32(s[0]) + i32(seen)
}
`, "OAK-B0102"},
		// The reverse of the program of the report: the callee names the
		// global it is lent in the same call, beside the parameter that
		// carries the loan.
		{"the callee writes the global the call lends it", `pub table: [4]u8

pub smash: (dst: [*]u8): () {
  table[0] = u8(9)
  dst[0] = u8(1)
}
`, "", `main: (): i32 {
  lib.smash(span(&lib.table))
  i32(lib.table[0])
}
`, "OAK-B0102"},
		{"the callee writes a global of another package by its qualified name", libraryTable, `pub relay: (): () {
  lib.table[0] = u8(1)
}
`, `main: (): i32 {
  v: []u8 = view(&lib.table)
  mid.relay()
  i32(v[0])
}
`, "OAK-B0103"},
		{"the lent global is the library's, beside a root global of its spelling", libraryTable, "", `table: [4]u8

main: (): i32 {
  v: []u8 = view(&lib.table)
  lib.poke()
  i32(v[0]) + i32(table[0])
}
`, "OAK-B0103"},
		{"a root function writes the global after a library call that took it", libraryFill, "", `dst: [4]u8

wipe: (): () {
  dst[0] = u8(0)
}

main: (): i32 {
  s: [*]u8 = span(&dst)
  lib.fill(s, u8(42))
  wipe()
  i32(s[0])
}
`, "OAK-B0102"},
		// The library calls its parameter f, and the root declares a pure
		// function f. The call is not a call of that function: clobber
		// arrives, and writes the store the caller is viewing.
		{"a call through a function value spelled like a root function", `pub apply: (f: (u32) -> u32, x: u32): u32 {
  f(x)
}
`, "", `store: [4]u32

f: (x: u32): u32 = x + u32(1)

clobber: (x: u32): u32 {
  store[0] = x
  x
}

main: (): i32 {
  store[0] = u32(42)
  v: []u32 = view(&store)
  wrote: u32 = lib.apply(clobber, u32(7))
  i32_bits_u32(v[0])
}
`, "OAK-B0103"},
		// The library declares a function f in its body and calls it under
		// a view of its own table, which that function writes. The root's
		// f is another function.
		{"a call of a function the body declares, spelled like a root function", `pub table: [4]u8

pub run: (): u8 {
  f: (x: u8): u8 {
    table[0] = x
    x
  }
  table[0] = u8(42)
  v: []u8 = view(&table)
  wrote: u8 = f(u8(7))
  v[0]
}
`, "", `f: (x: u8): u8 = x + u8(1)

main: (): i32 {
  i32(lib.run())
}
`, "OAK-B0103"},
		// The library's local is spelled like the root's global, and the
		// library is still held to the loans of its own local.
		{"a library local borrowed and then used", `pub total: (): u8 {
  dst: [2]u8
  s: [*]u8 = span(&dst)
  dst[0] = u8(1)
  s[0]
}
`, "", `dst: [4]u8

main: (): i32 {
  i32(lib.total()) + i32(dst[0])
}
`, "OAK-B0102"},
	} {
		t.Run(c.name, func(t *testing.T) {
			_, written := New().WithPackageDir(bindingsModule(t, c.library, c.middle, c.root)).Check().Get()
			_, built := New().WithPackageDir(bindingsModule(t, c.library, c.middle, c.root)).EmitC().Get()
			for lane, err := range map[string]error{"as written": written, "as built": built} {
				if err == nil || !strings.Contains(err.Error(), c.diagnostic) {
					t.Fatalf("%s: want %s, got %v", lane, c.diagnostic, err)
				}
			}
		})
	}
}

// A library function can today name a global of the root package by its
// bare name, which the module rules do not intend (docs/spec/83-modules.md
// section 7). While the type checker resolves the name to that global, the
// access is real and stays in the summary: the program is refused, by the
// borrow checker now, or by the name's resolution once that is closed.
func TestGlobalNamedByLibraryStaysRejected(t *testing.T) {
	const root = `secret: [4]u8

main: (): i32 {
  v: []u8 = view(&secret)
  wrote: u8 = lib.poke()
  i32(v[0]) + i32(wrote)
}
`
	for _, c := range []struct{ name, library string }{
		{"by its bare name", `pub poke: (): u8 {
  secret[0] = u8(1)
  u8(1)
}
`},
		{"after a block whose local has its spelling", `pub poke: (): u8 {
  first: u8 = u8(0)
  {
    secret: u8 = u8(7)
    first = secret
  }
  secret[0] = first
  first
}
`},
		{"before a local of its spelling", `pub poke: (): u8 {
  secret[0] = u8(1)
  secret: u8 = u8(7)
  secret
}
`},
	} {
		t.Run(c.name, func(t *testing.T) {
			_, written := New().WithPackageDir(bindingsModule(t, c.library, "", root)).Check().Get()
			_, built := New().WithPackageDir(bindingsModule(t, c.library, "", root)).EmitC().Get()
			for lane, err := range map[string]error{"as written": written, "as built": built} {
				if err == nil || !(strings.Contains(err.Error(), "OAK-B0103") || strings.Contains(err.Error(), "OAK-T1001")) {
					t.Fatalf("%s: want OAK-B0103, or OAK-T1001 for the name, got %v", lane, err)
				}
			}
		})
	}
}

// Inside one package the no-shadowing rule keeps a parameter from being
// spelled like a global or a function of the package, with one exception
// it does not cover: the binder of a match arm. It is a binding, and the
// global is itself again where it is not in scope. The parameter of a
// generic function was a second exception while a template's body was
// checked only where it was instantiated; a template is held to the scope
// it is declared in now, as a function that is not generic is
// (docs/notes/library-language-requests-2026-11.md, D82), so the two rows
// that spelled such a parameter like a global are refusals, and the row
// beside each spells the parameter apart and holds what the row held. A
// callee that is a binding is no function of the package, and a function
// that calls itself is.
func TestGlobalNamedLikeBindingInOnePackage(t *testing.T) {
	const decl = `Found: type = Missing | At: u8
store: [4]u8
`
	for _, c := range []struct{ name, source, diagnostic string }{
		{"an arm's binder", decl + `pick: (found: Found): u8 {
  found ? | .At(store) => store | .Missing => u8(0)
}

main: (): i32 {
  s: [*]u8 = span(&store)
  s[0] = pick(.At(u8(42)))
  i32(s[0])
}
`, ""},
		{"the global after the arm", decl + `pick: (found: Found): u8 {
  x: u8 = found ? | .At(store) => store | .Missing => u8(0)
  store[1] = x
  x
}

main: (): i32 {
  v: []u8 = view(&store)
  got: u8 = pick(.At(u8(42)))
  i32(v[1])
}
`, "OAK-B0103"},
		{"a generic function's parameter", `store: [4]u8

fill[T]: (store: [*]T, value: T): () {
  store[0] = value
}

main: (): i32 {
  fill[u8](span(&store), u8(42))
  i32(store[0])
}
`, "OAK-T1003"},
		{"a generic function that names the global it is lent", `store: [4]u8

fill[T]: (dst: [*]T, value: T): () {
  dst[0] = value
  store[1] = u8(0)
}

main: (): i32 {
  fill[u8](span(&store), u8(42))
  i32(store[0])
}
`, "OAK-B0102"},
		// A parameter spelled like the package's function f is refused in a
		// generic function as in any other.
		{"a generic function's function parameter", `store: [4]u32

f: (x: u32): u32 = x + u32(1)

clobber: (x: u32): u32 {
  store[0] = x
  x
}

apply[T]: (f: (T) -> T, x: T): T {
  f(x)
}

main: (): i32 {
  store[0] = u32(42)
  v: []u32 = view(&store)
  wrote: u32 = apply[u32](clobber, u32(7))
  i32_bits_u32(v[0])
}
`, "OAK-T1003"},
		// The parameter is called, not a function of the package: clobber
		// arrives and writes the array the caller is viewing.
		{"a generic function's function parameter, spelled apart", `store: [4]u32

f: (x: u32): u32 = x + u32(1)

clobber: (x: u32): u32 {
  store[0] = x
  x
}

apply[T]: (call: (T) -> T, x: T): T {
  call(x)
}

main: (): i32 {
  store[0] = u32(42)
  v: []u32 = view(&store)
  wrote: u32 = apply[u32](clobber, u32(7))
  i32_bits_u32(v[0])
}
`, "OAK-B0103"},
		// A binding shadows a floating-point intrinsic (docs/spec/20-types.md
		// section 11.3.5): the parameter sqrt is called, and it is clobber.
		{"a function value spelled like an intrinsic", `store: [4]u32

clobber: (x: f64): f64 {
  store[0] = u32(7)
  x
}

apply: (sqrt: (f64) -> f64, x: f64): f64 = sqrt(x)

main: (): i32 {
  store[0] = u32(42)
  v: []u32 = view(&store)
  got: f64 = apply(clobber, 4.0)
  i32_bits_u32(v[0])
}
`, "OAK-B0103"},
		// A function's call of itself is a call of that function. The type
		// checker resolves the name in the function's own scope, and so
		// records the call as it records one through a value.
		{"a function that calls itself", `store: [4]u32

countdown: (n: u32): u32 = n == u32(0) ? u32(0) | countdown(n - u32(1))

main: (): i32 {
  store[0] = u32(42)
  v: []u32 = view(&store)
  left: u32 = countdown(u32(3))
  i32_bits_u32(v[0] + left)
}
`, ""},
		{"a generic function that calls itself", `store: [4]u32

descend[T]: (seed: T, n: u32): T = n == u32(0) ? seed | descend[T](seed, n - u32(1))

main: (): i32 {
  store[0] = u32(42)
  v: []u32 = view(&store)
  got: u32 = descend[u32](u32(0), u32(3))
  i32_bits_u32(v[0] + got)
}
`, ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			_, written := New().WithSource("binder.oak", c.source).Check().Get()
			_, built := New().WithSource("binder.oak", c.source).EmitC().Get()
			for lane, err := range map[string]error{"as written": written, "as built": built} {
				if c.diagnostic == "" {
					if err != nil {
						t.Fatalf("%s: %v", lane, err)
					}
				} else if err == nil || !strings.Contains(err.Error(), c.diagnostic) {
					t.Fatalf("%s: want %s, got %v", lane, c.diagnostic, err)
				}
			}
		})
	}
}

// The three controls of the atomic-effects change (#859) build and exit 42
// as they did: a local array of cells lent as a span, a global scalar cell
// named by the callee, and a global plain array lent to a callee.
func TestE2EGlobalEffectControls(t *testing.T) {
	for _, c := range []struct{ name, source string }{
		{"a local array of cells", `bump: (c: [*]Atomic[u32]): u32 {
  atomic_fetch_add_relaxed(c[0], u32(1))
}

main: (): i32 {
  cells: [1]Atomic[u32]
  c: [*]Atomic[u32] = span(&cells)
  prior: u32 = bump(c)
  42
}
`},
		{"a global scalar cell", `counter: Atomic[u32]

bump: (): u32 {
  atomic_fetch_add_relaxed(counter, u32(1))
}

main: (): i32 {
  prior: u32 = bump()
  42
}
`},
		{"a global plain array", `cells: [1]u32

bump: (c: [*]u32): u32 {
  c[0] = c[0] + u32(1)
  c[0]
}

main: (): i32 {
  c: [*]u32 = span(&cells)
  prior: u32 = bump(c)
  42
}
`},
	} {
		t.Run(c.name, func(t *testing.T) {
			if exit, abnormal := buildAndRun(t, "control", c.source); abnormal || exit != 42 {
				t.Fatalf("compiled: exit %d abnormal=%v, want 42", exit, abnormal)
			}
		})
	}
}
