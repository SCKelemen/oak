package compiler

import (
	"errors"
	"regexp"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/typechecker"
)

// inferredTypedBindings are programs around an unannotated binding whose
// checked type is not a fixed-width scalar: a string, an instance of a
// generic sum type, a sum type narrowed in a match arm, a vector, a member
// of the `c` library, a function value, and arrays and views of them.
var inferredTypedBindings = []inferredBindingCase{
	// The reproduction of the review's c-backend finding 12, case (c): the
	// binding was declared `i32`. The arms of the conditional and of the
	// match differ in length, which is what the programs read.
	{name: "string literal", want: 42, src: `main: (): i32 {
  s := "hello"
  len(s) == u32(5) ? 42 | 1
}`},
	{name: "string copied to an inferred binding", want: 42, src: `main: (): i32 {
  s: string = "hello"
  t := s
  len(t) == u32(5) ? 42 | 1
}`},
	{name: "string value of a conditional", want: 42, src: `main: (): i32 {
  flag: Bool = true
  s := flag ? "hello" | "hi"
  len(s) == u32(5) ? 42 | 1
}`},
	// Lowering splits the match into a value-less declaration and
	// assignments in the arms.
	{name: "string value of a match on a sum type", want: 42, src: `Sel: type = Miss | Hit: u8

main: (): i32 {
  o: Sel = Sel.Hit(u8(3))
  s := o ? | .Hit(n) => "hello" | .Miss => "hi"
  len(s) == u32(5) ? 42 | 1
}`},
	{name: "string top level", want: 42, src: `g := "hello"

main: (): i32 {
  len(g) == u32(5) ? 42 | 1
}`},
	{name: "string inside a while body", want: 42, src: `main: (): i32 {
  n: i32 = 0
  hit: Bool = false
  while n < 3 {
    s := "hello"
    hit = len(s) == u32(5)
    n = n + 1
  }
  hit ? 42 | 1
}`},

	// u8_checked_u32 is a builtin, so the C backend has no declared return
	// type to read the binding's type from.
	{name: "Result of a checked conversion", want: 42, src: `import(std)

main: (): i32 {
  r := u8_checked_u32(u32(42))
  r ? | .Ok(v) => i32(v) | .Err(e) => 1
}`},
	{name: "Result copied to an inferred binding", want: 42, src: `import(std)

main: (): i32 {
  r: Result[u8, Overflow] = u8_checked_u32(u32(42))
  q := r
  q ? | .Ok(v) => i32(v) | .Err(e) => 1
}`},
	{name: "Result value of a conditional", want: 42, src: `import(std)

main: (): i32 {
  flag: Bool = true
  r := flag ? u8_checked_u32(u32(42)) | u8_checked_u32(u32(300))
  r ? | .Ok(v) => i32(v) | .Err(e) => 1
}`},
	{name: "Result value of a match with a block arm", want: 42, src: `import(std)

main: (): i32 {
  flag: Bool = true
  r := flag ? { t := u8_checked_u32(u32(42)); t } | u8_checked_u32(u32(300))
  r ? | .Ok(v) => i32(v) | .Err(e) => 1
}`},
	{name: "Result value of a match on a sum type", want: 42, src: `import(std)

Sel: type = Miss | Hit: u8

main: (): i32 {
  o: Sel = Sel.Hit(u8(3))
  r := o ? | .Hit(n) => u8_checked_u32(u32(42)) | .Miss => u8_checked_u32(u32(300))
  r ? | .Ok(v) => i32(v) | .Err(e) => 1
}`},
	{name: "Result read from an array", want: 42, src: `import(std)

main: (): i32 {
  xs: [2]Result[u8, Overflow] = [u8_checked_u32(u32(42)), u8_checked_u32(u32(300))]
  r := xs[0]
  r ? | .Ok(v) => i32(v) | .Err(e) => 1
}`},

	{name: "Option copied to an inferred binding", want: 42, src: `import(std)

main: (): i32 {
  o: Option[u8] = Option.Some(u8(42))
  p := o
  p ? | .Some(v) => i32(v) | .None => 1
}`},
	{name: "Option read from a field", want: 42, src: `import(std)

Holder: type = struct { f: Option[u8] }

main: (): i32 {
  h: Holder = Holder { f: Option.Some(u8(42)) }
  p := h.f
  p ? | .Some(v) => i32(v) | .None => 1
}`},
	{name: "Option value of a conditional over calls", want: 42, src: `import(std)

get: (n: u8): Option[u8] = n < u8(100) ? Option.Some(n) | Option.None

main: (): i32 {
  flag: Bool = true
  p := flag ? get(u8(42)) | get(u8(200))
  p ? | .Some(v) => i32(v) | .None => 1
}`},
	{name: "generic sum copied to an inferred binding", want: 42, src: `Box[T]: type = Full: T | Empty

main: (): i32 {
  b: Box[u8] = Box.Full(u8(42))
  d := b
  d ? | .Full(v) => i32(v) | .Empty => 1
}`},
	{name: "array of Option copied to an inferred binding", want: 42, src: `import(std)

main: (): i32 {
  src: [2]Option[u8] = [Option.Some(u8(42)), Option.None]
  xs := src
  xs[0] ? | .Some(v) => i32(v) | .None => 1
}`},
	{name: "view of Option", want: 42, src: `import(std)

main: (): i32 {
  src: [2]Option[u8] = [Option.Some(u8(42)), Option.None]
  v := view(&src)
  w := v
  w[0] ? | .Some(n) => i32(n) | .None => 1
}`},

	// Inside the arm the scrutinee has the type of its variant; a copy of
	// it is the sum type.
	{name: "scrutinee copied inside its arm", want: 42, src: `Opt: type = None | Some: u8

main: (): i32 {
  o: Opt = Opt.Some(u8(42))
  o ?
    | .Some(n) => {
      y := o
      y ? | .Some(m) => i32(m) | .None => 1
    }
    | .None => 2
}`},
	{name: "generic scrutinee copied inside its arm", want: 42, src: `import(std)

main: (): i32 {
  o: Option[u8] = Option.Some(u8(42))
  o ?
    | .Some(n) => {
      y := o
      y ? | .Some(m) => i32(m) | .None => 1
    }
    | .None => 2
}`},

	{name: "vector", want: 42, src: `main: (): i32 {
  a := simd.splat_u8x16(u8(65))
  b := a
  simd.movemask_u8x16(simd.eq_u8x16(a, b)) == u32(65535) ? 42 | 1
}`},
	{name: "vector value of a conditional", want: 42, src: `main: (): i32 {
  flag: Bool = true
  a := flag ? simd.splat_u8x16(u8(65)) | simd.splat_u8x16(u8(66))
  simd.movemask_u8x16(simd.eq_u8x16(a, simd.splat_u8x16(u8(65)))) == u32(65535) ? 42 | 1
}`},

	// Declared `i32`, a `c.Double` lost its fraction and a `c.Int64` its
	// high half, with no word from the C compiler.
	{name: "c.Double", want: 42, src: `main: (): i32 {
  d := c.Double(41.5)
  f64(d) == 41.5 ? 42 | 1
}`},
	{name: "c.Int64", want: 42, src: `main: (): i32 {
  n := c.Int64(i64(4294967338))
  m := n
  i64(m) == i64(4294967338) ? 42 | 1
}`},
	{name: "c.Ptr of an extern binding", want: 42, foreign: true, src: `malloc: (n: c.Size): c.Ptr = c.extern("malloc")
free: (p: c.Ptr): () = c.extern("free")

main: (): i32 {
  p := malloc(c.Size(u32(64)))
  q := p
  free(q)
  42
}`},

	// Lowering declares f and g ahead of the arms that assign them.
	{name: "function value of a match", want: 42, src: `inc: (n: u8): u8 = n + u8(1)
dec: (n: u8): u8 = n - u8(1)
Sel: type = Miss | Hit: u8

main: (): i32 {
  o: Sel = Sel.Hit(u8(3))
  f := o ? | .Hit(n) => inc | .Miss => dec
  flag: Bool = true
  g := flag ? { t := dec; t } | inc
  i32(f(u8(40))) + i32(g(u8(2)))
}`},
	{name: "function value", want: 42, src: `inc: (n: u8): u8 = n + u8(1)

main: (): i32 {
  f := inc
  g := f
  i32(g(u8(41)))
}`},
}

// Lowering writes the checked type of an unannotated binding onto its
// declaration (docs/spec/90-backend.md section 6a), so the binding builds
// as the annotated one does. The C backend declared every binding it could
// not type from the initializer's syntax `i32`: the C compiler refused a
// string, a sum type or a vector initializer (review c-backend, findings 7
// and 12), and narrowed a wider scalar one without a diagnostic.
func TestInferredBindingsTakeTheirCheckedType(t *testing.T) {
	runInferredBindings(t, inferredTypedBindings)
}

// Two bindings give the code generator nothing to declare: one of `()`,
// which has no storage, and one of an anonymous record shape, which has no
// layout. The checker accepts both and the interpreter runs them. A
// compilation that lowers for the code generator, and one that asks to be
// held to it as `oak vet` does, refuses the binding while it checks types,
// in its values phase (docs/spec/90-backend.md section 5b): `OAK-C0302` at
// the name of a unit binding, `OAK-T0901` for the shape. Every form the
// sweep found reaching the C compiler is here: `void x`, an `i32`
// initialized from a call that returns nothing, an `i32` initialized from
// a designated initializer list.
func TestBindingsWithoutStorageAreRefusedBeforeAnyBackend(t *testing.T) {
	const bump = `calls: i32 = 0

bump: (): () {
  calls = calls + 1
}

`
	const unit, shape = typechecker.CodeUnitBinding, typechecker.CodeNotValueType
	for _, tc := range []struct {
		name, src, code string
		// refused is the start of each diagnostic, in order.
		refused []string
	}{
		{"unit result", bump + `main: (): i32 {
  x := bump()
  calls + 41
}`, unit, []string{"8:3: variable x: no compiled lane stores a binding of type ()"}},
		{"unit annotated", bump + `main: (): i32 {
  x: () = bump()
  calls + 41
}`, unit, []string{"8:3: variable x: no compiled lane stores a binding of type ()"}},
		{"unit value of a match with a block arm", bump + `main: (): i32 {
  flag: Bool = true
  x := flag ? { bump(); bump() } | bump()
  calls + 40
}`, unit, []string{"9:3: variable x: no compiled lane stores a binding of type ()"}},
		{"array of unit", bump + `main: (): i32 {
  xs := [bump(), bump()]
  calls + 40
}`, unit, []string{"8:3: variable xs: no compiled lane stores a binding of type []()"}},
		{"unit top level", `g: ()

main: (): i32 {
  42
}`, unit, []string{"1:1: variable g: no compiled lane stores a binding of type ()"}},
		{"anonymous record", `main: (): i32 {
  p := { a: u8(40), b: u8(2) }
  i32(p.a) + i32(p.b)
}`, shape, []string{"2:8: variable p: the record shape { a: u8, b: u8 } is not a value type"}},
		{"anonymous record annotated", `main: (): i32 {
  p: { a: u8, b: u8 } = { a: u8(40), b: u8(2) }
  i32(p.a) + i32(p.b)
}`, shape, []string{"2:6: variable p: the record shape { a: u8, b: u8 } is not a value type"}},
		{"anonymous record copied", `main: (): i32 {
  p := { a: u8(40), b: u8(2) }
  q := p
  i32(q.a) + i32(q.b)
}`, shape, []string{"2:8: variable p: the record shape", "3:8: variable q: the record shape"}},
		{"anonymous record value of a conditional", `main: (): i32 {
  flag: Bool = true
  p := flag ? ({ a: u8(40), b: u8(2) }) | ({ a: u8(1), b: u8(1) })
  i32(p.a) + i32(p.b)
}`, shape, []string{"3:13: variable p: the record shape { a: u8, b: u8 } is not a value type"}},
		{"array of anonymous records", `main: (): i32 {
  ps := [{ a: u8(40), b: u8(2) }, { a: u8(1), b: u8(1) }]
  i32(ps[0].a) + i32(ps[0].b)
}`, shape, []string{"2:9: variable ps: the record shape { a: u8, b: u8 } (in []{ a: u8, b: u8 }) is not a value type"}},
		{"anonymous record top level", `g := { a: u8(40), b: u8(2) }

main: (): i32 {
  i32(g.a) + i32(g.b)
}`, shape, []string{"1:6: variable g: the record shape { a: u8, b: u8 } is not a value type"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			comp := New().WithSource("no_storage.oak", tc.src).WithTarget(target.Host()).WithEntryReachable()
			_, built := comp.EmitC().Get()
			_, vetted := comp.WithCodegenChecks().Check().Get()
			for lane, err := range map[string]error{"EmitC": built, "a check held to the code generator": vetted} {
				var rejected *DiagnosticError
				if !errors.As(err, &rejected) || rejected.Phase != "values" || len(rejected.Diagnostics) != len(tc.refused) {
					t.Errorf("%s: want %d diagnostic(s) of the values phase, got %v", lane, len(tc.refused), err)
					continue
				}
				for i, d := range rejected.Diagnostics {
					if printed := d.PlainText(); d.Code != tc.code || !strings.Contains(printed, tc.refused[i]) {
						t.Errorf("%s: diagnostic %d is %s, want %s %q", lane, i+1, printed, tc.code, tc.refused[i])
					}
				}
			}
			if _, err := comp.Check().Get(); err != nil {
				t.Errorf("a check that generates no code refuses the program: %v", err)
			}
			if got := interpretCompilation(t, comp); got != 42 {
				t.Fatalf("interpreter: main() = %d, want 42", got)
			}
		})
	}
}

// A variable of type `()` named main is how `main: () { ... }` begins. In a
// build that links an executable the entry-point check reports it, with
// the spelling of the function (OAK-C0201, docs/spec/90-backend.md section
// 3a), and the restriction on a binding of `()` is not reported for that
// declaration (compiler/entry_point.go, entryPointFirst). Everywhere else
// the binding is OAK-C0302: where no entry-point check reports the
// variable, and for every other unit binding of the same program.
func TestUnitVariableNamedMainIsTheEntryPointsToReport(t *testing.T) {
	const bump = `calls: i32 = 0

bump: (): () {
  calls = calls + 1
}

`
	executable := func(source string) Compilation {
		return New().WithSource("probe.oak", source).WithEntryReachable()
	}
	linux := target.Target{OS: target.OSLinux, Arch: target.ArchArm64}
	// A module whose root package, of two files, holds the variable, and
	// one whose root package has no main and imports a package that holds
	// a variable of the name.
	const module = "module example.com/app\noak 0.1.0\n"
	const helper = "package main\n\nimport(\"example.com/app/lib\")\n\nhelper: (): i32 = lib.answer()\n"
	root := writeModule(t, map[string]string{
		"oak.mod":     module,
		"a.oak":       helper,
		"b.oak":       "package main\n\nmain: ()\n",
		"lib/lib.oak": "package lib\n\npub answer: (): i32 = 42\n",
	})
	dependency := writeModule(t, map[string]string{
		"oak.mod":     module,
		"a.oak":       helper,
		"lib/lib.oak": "package lib\n\nmain: ()\n\npub answer: (): i32 = 42\n",
	})
	for _, tc := range []struct {
		name string
		comp Compilation
		// linked: the build is an executable the Oak assembler links, whose
		// start code calls main; every other build is asked for its C.
		linked bool
		phase  string
		// refused is the code and the start of each diagnostic, in order.
		refused [][2]string
	}{
		{"an executable", executable("main: ()\n"), false, "entry",
			[][2]string{{CodeEntryPointMissing, "probe.oak:1:1: an executable starts at a function named main, and main is a variable here"}}},
		{"an executable the Oak assembler links", New().WithSource("probe.oak", "main: ()\n").WithTarget(linux), true, "entry",
			[][2]string{{CodeEntryPointMissing, "probe.oak:1:1: an executable starts at a function named main, and main is a variable here"}}},
		// A call the optimizer may inline has the program checked ahead of
		// the ordinary type check (compiler/inline_validation.go).
		{"an executable with a helper to inline", executable("inc: (n: i32): i32 = n + 1\nuse: (): i32 = inc(41)\nmain: ()\n"), false, "entry",
			[][2]string{{CodeEntryPointMissing, "probe.oak:3:1: an executable starts at a function named main, and main is a variable here"}}},
		{"an executable with another unit binding", executable(bump + "use: (): i32 {\n  x := bump()\n  calls\n}\n\nmain: ()\n"), false, "values",
			[][2]string{{typechecker.CodeUnitBinding, "8:3: variable x: no compiled lane stores a binding of type ()"}}},
		{"an executable with another unit global", executable("g: ()\nmain: ()\n"), false, "values",
			[][2]string{{typechecker.CodeUnitBinding, "1:1: variable g: no compiled lane stores a binding of type ()"}}},
		{"an executable that starts at a named function", executable("start: (): i32 = 0\nmain: ()\n").WithEntryFunction("start"), false, "values",
			[][2]string{{typechecker.CodeUnitBinding, "2:1: variable main: no compiled lane stores a binding of type ()"}}},
		{"emitted C", New().WithSource("probe.oak", "main: ()\n"), false, "values",
			[][2]string{{typechecker.CodeUnitBinding, "1:1: variable main: no compiled lane stores a binding of type ()"}}},
		{"an object", New().WithSource("probe.oak", "main: ()\n").WithEntryWrapper(), false, "values",
			[][2]string{{typechecker.CodeUnitBinding, "1:1: variable main: no compiled lane stores a binding of type ()"}}},
		{"a library", New().WithSource("shape.oak", "g: ()\ntwice: (x: u32): u32 = x + x\n"), false, "values",
			[][2]string{{typechecker.CodeUnitBinding, "1:1: variable g: no compiled lane stores a binding of type ()"}}},
		{"a library built as an executable", executable("g: ()\ntwice: (x: u32): u32 = x + x\n"), false, "values",
			[][2]string{{typechecker.CodeUnitBinding, "1:1: variable g: no compiled lane stores a binding of type ()"}}},
		{"an executable with a unit local", executable(bump + "main: (): i32 {\n  x := bump()\n  calls\n}\n"), false, "values",
			[][2]string{{typechecker.CodeUnitBinding, "8:3: variable x: no compiled lane stores a binding of type ()"}}},
		// A file that imports a package by path is a one-file root package,
		// under a file's import rules: the program uses what it imports
		// (import_rules.go), so that the entry point is what is wrong with it.
		{"an executable of a one-file package", New().WithSessionSources(t.TempDir(), map[string]string{"hello.oak": "import(\"host\")\n\nmain: ()\n\nsay: (): i32 {\n  host.host_write_all(host.host_stdout(), text_literal(\"hello\\n\"))\n  0\n}\n"}).WithEntryReachable(), false, "entry",
			[][2]string{{CodeEntryPointMissing, "hello.oak:3:1: an executable starts at a function named main, and main is a variable here"}}},
		{"an executable of a package directory", New().WithPackageDir(root).WithEntryReachable(), false, "entry",
			[][2]string{{CodeEntryPointMissing, "b.oak:3:1: an executable starts at a function named main, and main is a variable here"}}},
		// No entry-point check reports the declaration of another package:
		// the root package has no main, and the binding is refused first.
		// Its help spells the name as the package's file writes it.
		{"an executable whose dependency holds the variable", New().WithPackageDir(dependency).WithEntryReachable(), false, "values",
			[][2]string{{typechecker.CodeUnitBinding, "lib.oak:3:1: variable example.com/app/lib.main: no compiled lane stores a binding of type (): unit has one value and no storage (docs/spec/90-backend.md section 5b)\n  = help: remove the binding: it holds nothing; a function names its result after the parameter list: `main: (): () { ... }`"}}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var err error
			if tc.linked {
				var image []byte
				if image, err = tc.comp.EmitExecutable().Get(); len(image) != 0 {
					t.Fatal("an executable was linked")
				}
			} else {
				var generated string
				if generated, err = tc.comp.EmitC().Get(); generated != "" {
					t.Fatalf("the C backend ran:\n%s", generated)
				}
			}
			var rejected *DiagnosticError
			if !errors.As(err, &rejected) || rejected.Phase != tc.phase || len(rejected.Diagnostics) != len(tc.refused) {
				t.Fatalf("want %d diagnostic(s) of the %s phase, got %v", len(tc.refused), tc.phase, err)
			}
			for i, d := range rejected.Diagnostics {
				// As the rejection prints it (DiagnosticError.Error).
				if printed := modules.DemangleText(d.PlainText()); d.Code != tc.refused[i][0] || !strings.Contains(printed, tc.refused[i][1]) {
					t.Errorf("diagnostic %d is %s, want %s %q", i+1, printed, tc.refused[i][0], tc.refused[i][1])
				}
			}
		})
	}
}

// An MMIO register handle is its `u64` address (codegen/mmio.go) and has no
// type syntax, so an unannotated binding is the only local that holds one.
// Declared `i32`, a register above 2^31 was read at another address.
func TestInferredMmioHandleKeepsItsAddress(t *testing.T) {
	requireArm64Host(t)
	src := `peek: (addr: u64): u32 {
  value: u32 = 0
  unsafe {
    r := arm64.mmio_unsafe_rw_u32(addr)
    value = arm64.mmio_read_rw_u32(r)
  }
  value
}

main: (): i32 {
  0
}`
	code, err := New().WithSource("mmio_handle.oak", src).WithTarget(target.Host()).EmitC().Get()
	if err != nil {
		t.Fatalf("EmitC: %v", err)
	}
	declaration := regexp.MustCompile(`(\w+)\s+r\s*=\s*oak_arm64_mmio_unsafe_rw_u32\(`).FindStringSubmatch(code)
	if declaration == nil {
		t.Fatalf("the emitted C does not declare the handle from its constructor")
	}
	if declaration[1] != "u64" {
		t.Fatalf("the handle is declared %s, want u64", declaration[1])
	}
}
