package compiler

import (
	"slices"
	"strings"
	"testing"
)

// Function values on the compiled lanes (docs/spec/90-backend.md section
// 9): a function declared inside a body, a function type as a result, a
// generic function named as a value, a call through an index and through a
// match. Each of the first three passed `oak vet` and stopped in the C
// compiler, or in the backend with a message that had no code.

// functionValueCompilation is the compilation of one program: a single
// source, or, for a program that imports a package, a module that holds it
// as its main package.
func functionValueCompilation(t *testing.T, name, source string) func() Compilation {
	t.Helper()
	if !strings.Contains(source, `:= import("`) {
		return func() Compilation { return New().WithSource(name+".oak", source) }
	}
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": "package main\n\n" + source})
	return func() Compilation { return New().WithPackageDir(root) }
}

// functionValuesRun builds and runs each program on the interpreter, the C
// backend and the native backend, and requires 42.
func functionValuesRun(t *testing.T, prefix string, programs []struct{ name, source string }) {
	for _, program := range programs {
		t.Run(program.name, func(t *testing.T) {
			t.Parallel()
			name := prefix + "_" + strings.NewReplacer(" ", "_", ",", "").Replace(program.name)
			checkOnEveryLane(t, name, functionValueCompilation(t, name, strings.TrimSpace(program.source)+"\n"), 42, false)
		})
	}
}

// A function declared inside a body that reads nothing of the function
// around it is a function: the rest of its block calls it and names it as a
// value, and every lane runs it. The C backend wrote a comment where the
// declaration stood, so each of these was an undeclared name in C; the one
// named like a function of the package built and called that function.
func TestFunctionDeclaredInsideABodyIsAFunction(t *testing.T) {
	functionValuesRun(t, "declared_inside", []struct{ name, source string }{
		{"called", `
main: (): i32 {
  add5: (i: u32): u32 = i + u32(5)
  i32_bits_u32(add5(u32(37)))
}
`},
		{"passed", `
apply: (f: (u32) -> u32, x: u32): u32 = f(x)

main: (): i32 {
  by_key: (i: u32): u32 = i + u32(5)
  i32_bits_u32(apply(by_key, u32(37)))
}
`},
		{"bound and returned", `
make: (): (u32) -> u32 {
  add5: (i: u32): u32 = i + u32(5)
  add5
}

main: (): i32 {
  f: (u32) -> u32 = make()
  inner: (i: u32): u32 = i + u32(1)
  g: (u32) -> u32 = inner
  i32_bits_u32(g(f(u32(36))))
}
`},
		{"one name in two functions", `
first: (): u32 {
  helper: (i: u32): u32 = i + u32(1)
  helper(u32(19))
}

second: (): u32 {
  helper: (i: u32): u32 = i + u32(2)
  helper(u32(20))
}

main: (): i32 = i32_bits_u32(first() + second())
`},
		{"one name in two blocks", `
pick: (wide: Bool, x: u32): u32 {
  r: u32 = 0
  wide ? {
    step: (i: u32): u32 = i + u32(2)
    r = step(x)
  } | {
    step: (i: u32): u32 = i + u32(1)
    r = step(x)
  }
  r
}

main: (): i32 = i32_bits_u32(pick(true, u32(19)) + pick(false, u32(20)))
`},
		{"declared inside one declared inside", `
main: (): i32 {
  outer: (i: u32): u32 {
    inner: (j: u32): u32 = j + u32(1)
    inner(i) + u32(4)
  }
  i32_bits_u32(outer(u32(37)))
}
`},
		{"calls the one before it", `
main: (): i32 {
  one: (i: u32): u32 = i + u32(1)
  five: (i: u32): u32 = one(i) + u32(4)
  i32_bits_u32(five(u32(37)))
}
`},
		// The name of a function of the package is hidden from the
		// declaration to the end of the block, and not before it.
		{"named like a function of the package", `
add5: (i: u32): u32 = i + u32(50)

main: (): i32 {
  before: u32 = add5(u32(0))
  add5: (i: u32): u32 = i + u32(5)
  i32_bits_u32(add5(u32(37)) + before - u32(50))
}
`},
		{"reads a package-level binding", `
base: u32 = 5

main: (): i32 {
  add: (i: u32): u32 = i + base
  i32_bits_u32(add(u32(37)))
}
`},
		{"named by a function literal", `
main: (): i32 {
  inner: (v: u32): u32 = v + u32(1)
  g := fn(v: u32): u32 = inner(v)
  i32_bits_u32(g(u32(41)))
}
`},
		// What the backend collects from a function before it writes one:
		// its strings, the types of its locals, its helpers.
		{"holds a string, an array and a conversion", `
main: (): i32 {
  measure: (n: u32): u32 {
    text: string = "four"
    xs: [3]u16 = [u16(30), u16(4), u16(4)]
    v: []u16 = view(&xs)
    u32(v[0]) + u32(u8_trunc_u32(n)) + len(str_bytes(text)) + len(v)
  }
  i32_bits_u32(measure(u32(261)))
}
`},
		{"takes a variadic parameter", `
main: (): i32 {
  sum: (xs: ...u32): u32 {
    total: u32 = 0
    i: u32 = 0
    while i < len(xs) {
      total = total + xs[i]
      i = i + u32(1)
    }
    total
  }
  i32_bits_u32(sum(u32(40), u32(1), u32(1)))
}
`},
		{"takes and returns a function", `
one: (v: u32): u32 = v + u32(1)

main: (): i32 {
  same: (f: (u32) -> u32): (u32) -> u32 = f
  g: (u32) -> u32 = same(one)
  i32_bits_u32(g(u32(41)))
}
`},
		// A generic function of the package under the same name is hidden
		// as any other function is: the call went to its instance, on
		// every lane.
		{"hides a generic function of the package", `
same[T]: (v: T): T = v

main: (): i32 {
  before: u32 = same(u32(0))
  same: (v: u32): u32 = v + u32(1)
  i32_bits_u32(same(u32(41)) + before)
}
`},
		// A generic function declared in the same body is a function, and
		// naming it captures nothing.
		{"calls a generic function declared beside it", `
main: (): i32 {
  same[T]: (v: T): T = v
  g: (v: u32): u32 = same(v) + u32(1)
  h := fn(v: u32): u32 = same(v) + u32(1)
  i32_bits_u32(g(u32(20)) + h(u32(20)))
}
`},
		{"inside a method and inside a literal", `
Side: type = Left | Right

fn (s: Side) weight(k: u32): u32 {
  bump: (i: u32): u32 = i + u32(1)
  s ? | .Left => bump(k) | .Right => k
}

main: (): i32 {
  f := fn(k: u32): u32 {
    twice: (i: u32): u32 = i + i
    twice(k)
  }
  s: Side = .Left
  i32_bits_u32(s.weight(u32(21)) + f(u32(10)))
}
`},
	})
}

// An extern binding declared inside a body is the foreign function for the
// rest of its block, called and named as a value, as one declared at
// package level is (docs/spec/92-ffi.md section 2.3). The call was an
// undeclared name in C. The interpreter calls no foreign code, so these
// are the compiled lanes.
func TestExternBindingDeclaredInsideABody(t *testing.T) {
	for _, program := range []struct{ name, source string }{
		{"called and named", `
main: (): i32 {
  c_abs: (v: c.Int): c.Int = c.extern("abs")
  f: (c.Int) -> c.Int = c_abs
  i32(f(c.Int(-40))) + i32(c_abs(c.Int(-2)))
}
`},
		{"one symbol bound in two bodies", `
first: (): i32 {
  c_abs: (v: c.Int): c.Int = c.extern("abs")
  i32(c_abs(c.Int(-40)))
}

second: (): i32 {
  c_abs: (v: c.Int): c.Int = c.extern("abs")
  i32(c_abs(c.Int(-2)))
}

main: (): i32 = first() + second()
`},
	} {
		t.Run(program.name, func(t *testing.T) {
			t.Parallel()
			name := "extern_inside_" + strings.NewReplacer(" ", "_").Replace(program.name)
			checkOnEveryLane(t, name, functionValueCompilation(t, name, strings.TrimSpace(program.source)+"\n"), 42, true)
		})
	}
}

// functionValueRefusedWhereCodeIsGenerated holds a program to a refusal of
// the compiled lanes: a build refuses it, and so does a check that is held
// to what the code generator lowers, which is what `oak vet` asks for, with
// the code and the words given.
func functionValueRefusedWhereCodeIsGenerated(t *testing.T, comp func() Compilation, code, says string) {
	t.Helper()
	for lane, check := range map[string]func() error{
		"a build":         func() error { _, err := comp().EmitC().Get(); return err },
		"a native build":  func() error { _, err := comp().WithNativeBodies().EmitNative(HostObjectFormat()).Get(); return err },
		"a check for vet": func() error { _, err := comp().WithCodegenChecks().Check().Get(); return err },
	} {
		if err := check(); err == nil || !strings.Contains(err.Error(), code) || !strings.Contains(err.Error(), says) {
			t.Errorf("%s: want %s saying %q, got %v", lane, code, says, err)
		}
	}
}

// capturingFunctions are functions that read a binding of the function
// around them: a function declared inside a body, and a literal that reads
// a binding which holds a function value. Each main gives 42 where the
// program runs.
var capturingFunctions = []struct{ name, names, source string }{
	{"declared, a local", "function add captures [k]", `
main: (): i32 {
  k: u32 = 5
  add: (i: u32): u32 = i + k
  i32_bits_u32(add(u32(37)))
}
`},
	{"declared, a parameter", "function add captures [k]", `
run: (k: u32): u32 {
  add: (i: u32): u32 = i + k
  add(u32(37))
}

main: (): i32 = i32_bits_u32(run(u32(5)))
`},
	{"declared, the binder of a pattern", "function add captures [k]", `
Opt: type = Some: u32 | None

main: (): i32 {
  o: Opt = .Some(u32(40))
  o ? | .Some(k) => {
    add: (i: u32): u32 = i + k
    i32_bits_u32(add(u32(2)))
  } | .None => 1
}
`},
	{"declared, a parameter that holds a function", "function g captures [f]", `
one: (v: u32): u32 = v + u32(1)

run: (f: (u32) -> u32, x: u32): u32 {
  g: (v: u32): u32 = f(v)
  g(x)
}

main: (): i32 = i32_bits_u32(run(one, u32(41)))
`},
	{"declared, through one declared inside it", "function outer captures [k]", `
main: (): i32 {
  k: u32 = 5
  outer: (i: u32): u32 {
    inner: (j: u32): u32 = j + k
    inner(i)
  }
  i32_bits_u32(outer(u32(37)))
}
`},
	// The environment is the one the function was declared in: it is
	// read when the function runs, written through, and outlives the
	// call that made it.
	{"declared, the binding written after it and through it", "function bump captures [total]", `
main: (): i32 {
  total: u32 = 0
  bump: (): () { total = total + u32(1) }
  total = u32(40)
  bump()
  bump()
  i32_bits_u32(total)
}
`},
	{"declared, returned from the function that holds the binding", "function add captures [k]", `
make: (k: u32): (u32) -> u32 {
  add: (i: u32): u32 = i + k
  add
}

main: (): i32 {
  f: (u32) -> u32 = make(u32(5))
  g: (u32) -> u32 = make(u32(100))
  i32_bits_u32(f(u32(37)) + g(u32(0)) - u32(100))
}
`},
	{"literal, a parameter that holds a function", "closure captures [f]", `
one: (v: u32): u32 = v + u32(1)

run: (f: (u32) -> u32): u32 {
  g := fn(): (u32) -> u32 = f
  h: (u32) -> u32 = g()
  h(u32(41))
}

main: (): i32 = i32_bits_u32(run(one))
`},
	{"literal, a local that holds a function", "closure captures [f]", `
one: (v: u32): u32 = v + u32(1)

main: (): i32 {
  f: (u32) -> u32 = one
  g := fn(): (u32) -> u32 = f
  h: (u32) -> u32 = g()
  i32_bits_u32(h(u32(41)))
}
`},
}

// A function declared inside a body that reads a binding of the function
// around it, and a literal that reads such a binding which holds a
// function value, are refused where code is generated, under the literal's
// code (OAK-T0401, docs/spec/60-effects-allocation.md section 11,
// docs/spec/90-backend.md section 5b). Each passed `oak vet` and stopped in
// the C compiler: no compiled lane has a place for the environment.
func TestCapturingFunctionIsRefusedWhereCodeIsGenerated(t *testing.T) {
	for _, program := range capturingFunctions {
		t.Run(program.name, func(t *testing.T) {
			t.Parallel()
			source := strings.TrimSpace(program.source) + "\n"
			functionValueRefusedWhereCodeIsGenerated(t, func() Compilation { return New().WithSource("capture.oak", source) }, "OAK-T0401", program.names)
		})
	}
}

// The same programs are Oak for a command that generates no code: a
// session and `oak prove` ran each in the environment the function was
// declared in, and run it, with the value they gave. Whether a declared
// function may capture, and what a capture means, is not settled.
func TestCapturingFunctionRunsWhereNoCodeIsGenerated(t *testing.T) {
	for _, program := range capturingFunctions {
		t.Run(program.name, func(t *testing.T) {
			t.Parallel()
			source := strings.TrimSpace(program.source) + "\n"
			if got := interpretCheckedCompilation(t, New().WithSource("capture.oak", source)); got != 42 {
				t.Errorf("interpreted %d, want 42", got)
			}
		})
	}
}

// A literal that reads a binding which holds no function is refused by
// every command, as it was: that is the rule for a literal
// (docs/spec/60-effects-allocation.md section 11). With a function value
// beside it the compiled lanes name both and the other commands the one.
func TestLiteralCaptureOfAValueIsRefusedByEveryCommand(t *testing.T) {
	const scalar = `main: (): i32 {
  k: u32 = 5
  add := fn(i: u32): u32 = i + k
  i32_bits_u32(add(u32(37)))
}
`
	const both = `one: (v: u32): u32 = v + u32(1)

run: (f: (u32) -> u32, k: u32): u32 {
  g := fn(i: u32): u32 = f(i) + k
  g(u32(36))
}

main: (): i32 = i32_bits_u32(run(one, u32(5)))
`
	for _, program := range []struct{ name, source, checked, compiled string }{
		{"a local", scalar, "closure captures [k]", "closure captures [k]"},
		{"a function value and a local", both, "closure captures [k]", "closure captures [f k]"},
	} {
		t.Run(program.name, func(t *testing.T) {
			comp := func() Compilation { return New().WithSource("capture.oak", program.source) }
			if _, err := comp().Check().Get(); err == nil || !strings.Contains(err.Error(), "OAK-T0401") || !strings.Contains(err.Error(), program.checked) {
				t.Errorf("a check: want OAK-T0401 saying %q, got %v", program.checked, err)
			}
			functionValueRefusedWhereCodeIsGenerated(t, comp, "OAK-T0401", program.compiled)
		})
	}
}

// Where the two forms differ, as they did: a literal that captures in the
// one shape with justified storage, passed to a function of the package,
// is specialized away (docs/spec/60-effects-allocation.md section 11), and
// the declared form is not a literal passed; a literal may not read a
// package-level binding, and a declared function may. Neither is settled
// here.
func TestCaptureWhereTheDeclaredFormAndTheLiteralDiffer(t *testing.T) {
	const passed = `
apply: (f: (u32) -> u32, x: u32): u32 = f(x)

main: (): i32 {
  k: u32 = 5
  i32_bits_u32(apply(fn(i: u32): u32 = i + k, u32(37)))
}
`
	const global = `
base: u32 = 5

main: (): i32 {
  add := fn(i: u32): u32 = i + base
  i32_bits_u32(add(u32(37)))
}
`
	t.Run("literal passed with its capture", func(t *testing.T) {
		checkOnEveryLane(t, "capture_passed", func() Compilation { return New().WithSource("capture_passed.oak", strings.TrimSpace(passed)+"\n") }, 42, false)
	})
	t.Run("literal reading a package-level binding", func(t *testing.T) {
		if _, err := New().WithSource("capture_global.oak", strings.TrimSpace(global)+"\n").Check().Get(); err == nil || !strings.Contains(err.Error(), "closure captures [base]") {
			t.Errorf("want OAK-T0401 for the literal, got %v", err)
		}
	})
}

// A function type as a result has a C spelling: the name of its pointer
// type, in the prototype, the definition and the header. It was `void`, so
// a call the inliner did not remove stopped in the C compiler.
func TestFunctionTypeAsAResult(t *testing.T) {
	functionValuesRun(t, "function_result", []struct{ name, source string }{
		{"called where it stands", `
one: (x: u32): u32 = x + u32(1)

pick: (): (u32) -> u32 = one

main: (): i32 = i32_bits_u32(pick()(u32(41)))
`},
		{"bound", `
one: (x: u32): u32 = x + u32(1)

pick: (): (u32) -> u32 = one

main: (): i32 {
  f: (u32) -> u32 = pick()
  i32_bits_u32(f(u32(41)))
}
`},
		{"chosen in a body", `
one: (x: u32): u32 = x + u32(1)

two: (x: u32): u32 = x + u32(2)

pick: (n: u32): (u32) -> u32 {
  n == u32(0) ? { return two }
  one
}

apply: (f: (u32) -> u32, x: u32): u32 = f(x)

main: (): i32 = i32_bits_u32(apply(pick(u32(1)), u32(20)) + pick(u32(0))(u32(19)))
`},
		{"of what a field, an element and a payload hold", `
one: (x: u32): u32 = x + u32(1)

R: type = struct { f: (u32) -> u32, n: u8 }

S: type = Has: (u32) -> u32 | No

field: (r: R): (u32) -> u32 = r.f

element: (fs: [2](u32) -> u32, i: u32): (u32) -> u32 = fs[i]

payload: (s: S): (u32) -> u32 = s ? | .Has(f) => f | .No => one

main: (): i32 {
  r: R = R { f: one, n: u8(1) }
  fs: [2](u32) -> u32 = [one, one]
  s: S = .Has(one)
  i32_bits_u32(field(r)(u32(12)) + element(fs, u32(1))(u32(13)) + payload(s)(u32(14)))
}
`},
		{"a function that returns a function that returns one", `
one: (x: u32): u32 = x + u32(1)

inner: (): (u32) -> u32 = one

outer: (): () -> (u32) -> u32 = inner

main: (): i32 = i32_bits_u32(outer()()(u32(41)))
`},
		{"of a method and of a literal", `
one: (x: u32): u32 = x + u32(1)

two: (x: u32): u32 = x + u32(2)

Side: type = Left | Right

fn (s: Side) step(): (u32) -> u32 = s ? | .Left => one | .Right => two

main: (): i32 {
  choose := fn(n: u32): (u32) -> u32 { n == u32(0) ? { return two }; one }
  s: Side = .Right
  i32_bits_u32(s.step()(u32(19)) + choose(u32(1))(u32(20)))
}
`},
	})
}

// The emitted names: a result takes the pointer type an element has,
// defined once at file scope ahead of the prototypes; a function declared
// inside a body is a function of the unit under the emitter's name; and a
// program with neither has neither spelling.
func TestEmittedNamesOfFunctionValues(t *testing.T) {
	emit := func(t *testing.T, source string) string {
		t.Helper()
		c, err := New().WithSource("names.oak", strings.TrimSpace(source)+"\n").EmitC().Get()
		if err != nil {
			t.Fatalf("emit: %v", err)
		}
		return c
	}
	t.Run("result", func(t *testing.T) {
		c := emit(t, `
one: (x: u32): u32 = x + u32(1)

pick: (n: u32): (u32) -> u32 {
  n == u32(0) ? { return one }
  one
}

main: (): i32 = i32_bits_u32(pick(u32(1))(u32(41)))
`)
		typedef := "typedef u32 (*oak_0fnptr_u32_to_u32)(u32);"
		if strings.Count(c, typedef) != 1 {
			t.Errorf("want the pointer type defined once, %q", typedef)
		}
		for _, want := range []string{"oak_0fnptr_u32_to_u32 oak_pick( u32 n );", "oak_0fnptr_u32_to_u32 oak_pick( u32 n ) {"} {
			if !strings.Contains(c, want) {
				t.Errorf("missing %q", want)
			}
		}
		if strings.Index(c, typedef) > strings.Index(c, "oak_pick( u32 n );") {
			t.Errorf("the pointer type is defined after the prototype that names it")
		}
		if strings.Contains(c, "void oak_pick") || strings.Contains(c, "OAK_UNSUPPORTED") {
			t.Errorf("the result is still spelled void, or a marker is left")
		}
	})
	t.Run("declared inside a body", func(t *testing.T) {
		c := emit(t, `
first: (): u32 {
  helper: (i: u32): u32 { i == u32(0) ? { return u32(7) }; i + u32(1) }
  helper(u32(19))
}

second: (): u32 {
  helper: (i: u32): u32 { i == u32(0) ? { return u32(9) }; i + u32(2) }
  helper(u32(20))
}

main: (): i32 = i32_bits_u32(first() + second())
`)
		for _, want := range []string{"oak_0local_0( u32 i );", "oak_0local_1( u32 i );", "oak_0local_0( u32 i ) {", "oak_0local_1( u32 i ) {"} {
			if !strings.Contains(c, want) {
				t.Errorf("missing %q", want)
			}
		}
		if strings.Contains(c, "oak_helper") || strings.Contains(c, "TODO: emit statement") {
			t.Errorf("the name the program wrote is a symbol, or the declaration is still a comment")
		}
	})
	t.Run("neither", func(t *testing.T) {
		c := emit(t, `
one: (x: u32): u32 = x + u32(1)

apply: (f: (u32) -> u32, x: u32): u32 { x == u32(0) ? { return u32(0) }; f(x) }

main: (): i32 {
  f: (u32) -> u32 = one
  i32_bits_u32(apply(f, u32(41)))
}
`)
		if strings.Contains(c, "oak_0fnptr") || strings.Contains(c, "oak_0local") {
			t.Errorf("a program with no function-typed result or element and no function declared inside a body names a pointer type or a local function")
		}
	})
}

// The header of a package whose exported function returns a function
// names the pointer type before the prototype, and nothing of what the
// function declares inside its body.
func TestHeaderNamesAFunctionTypedResult(t *testing.T) {
	header, err := New().WithSource("api.oak", `one: (x: u32): u32 = x + u32(1)

pub pick: (): (u32) -> u32 {
  inner: (x: u32): u32 = one(x)
  inner
}

main: (): i32 = i32_bits_u32(pick()(u32(41)))
`).EmitHeader().Get()
	if err != nil {
		t.Fatalf("header: %v", err)
	}
	typedef, prototype := "typedef u32 (*oak_0fnptr_u32_to_u32)(u32);", "oak_0fnptr_u32_to_u32 (oak_pick)( void );"
	if !strings.Contains(header, typedef) || !strings.Contains(header, prototype) || strings.Index(header, typedef) > strings.Index(header, prototype) {
		t.Errorf("want %q and then %q in the header:\n%s", typedef, prototype, header)
	}
	// A function declared inside the body of an exported one is no part
	// of the interface.
	if strings.Contains(header, "0local") || strings.Contains(header, "inner") {
		t.Errorf("the header names a function declared inside a body:\n%s", header)
	}
}

// A generic function named as a value is the instance its position asks
// for: the type arguments are read off the function type the position
// gives (docs/spec/20-types.md section 11.2). The name was left in the
// tree, where no stage after the checker has the template: "identifier not
// found" in the interpreter, an undeclared name in C.
func TestGenericFunctionAsAValueIsItsInstance(t *testing.T) {
	functionValuesRun(t, "generic_value", []struct{ name, source string }{
		{"annotated binding", `
same[T]: (v: T): T = v

main: (): i32 {
  f: (u32) -> u32 = same
  i32_bits_u32(f(u32(42)))
}
`},
		{"argument", `
same[T]: (v: T): T = v

apply: (f: (u32) -> u32, x: u32): u32 = f(x)

main: (): i32 = i32_bits_u32(apply(same, u32(42)))
`},
		{"result, field, element, payload, arm", `
same[T]: (v: T): T = v

other: (v: u32): u32 = u32(0)

R: type = struct { f: (u32) -> u32, n: u8 }

S: type = Has: (u32) -> u32 | No

make: (): (u32) -> u32 = same

main: (): i32 {
  r: R = R { f: same, n: u8(1) }
  fs: [2](u32) -> u32 = [same, same]
  s: S = .Has(same)
  g: (u32) -> u32 = r.f
  h: (u32) -> u32 = s ? | .Has(q) => q | .No => other
  k: (u32) -> u32 = r.n == u8(1) ? same | other
  i32_bits_u32(make()(u32(10)) + g(u32(10)) + fs[1](u32(10)) + h(u32(10)) + k(u32(2)))
}
`},
		{"two instances of one function", `
same[T]: (v: T): T = v

main: (): i32 {
  f: (u32) -> u32 = same
  g: (Bool) -> Bool = same
  g(true) ? i32_bits_u32(f(u32(42))) | 1
}
`},
		// `z: () -> u32 = zero` declares a function z, as the grammar reads
		// a name, an empty parameter list and a result; the binding of that
		// type is written with parentheses.
		{"a function of two parameters, one of them in the result alone", `
first[A, B]: (a: A, b: B): A = a

zero[T]: (): T = 0

main: (): i32 {
  f: (u32, u8) -> u32 = first
  z: (() -> u32) = zero
  i32_bits_u32(f(u32(42), u8(7)) + z())
}
`},
		{"at a length", `
total[N]: (xs: [N]u32): u32 = xs[0] + xs[N - 1]

main: (): i32 {
  f: ([3]u32) -> u32 = total
  xs: [3]u32 = [u32(40), u32(1), u32(2)]
  i32_bits_u32(f(xs))
}
`},
		{"a function of another package", `
cmp := import("cmp")

apply: (f: (u32, u32) -> u32, a: u32, b: u32): u32 = f(a, b)

main: (): i32 {
  f: (u32, u32) -> u32 = cmp.min
  i32_bits_u32(f(u32(21), u32(50)) + apply(cmp.min, u32(60), u32(21)))
}
`},
		// A constrained generic function and a function of an extensible
		// record are templates as well.
		{"a constrained function", `
Position: type = { x: i32, y: i32 }

Point: type = struct {
  x: i32
  y: i32
}

sum_xy[T: Position]: (p: T): i32 = p.x + p.y

apply: (f: (Point) -> i32, p: Point): i32 = f(p)

main: (): i32 {
  pt: Point = Point { x: 12, y: 2 }
  f: (Point) -> i32 = sum_xy
  f(pt) + apply(sum_xy, pt) + sum_xy(pt)
}
`},
		{"a function of an extensible record", `
P: type = struct { name: u32, age: u32 }

get: (p: { r | name: u32 }): u32 = p.name

apply: (f: (P) -> u32, p: P): u32 = f(p)

main: (): i32 {
  p: P = P { name: 21, age: 7 }
  f: (P) -> u32 = get
  i32_bits_u32(f(p) + apply(get, p))
}
`},
		{"declared inside a body", `
main: (): i32 {
  same[T]: (v: T): T = v
  f: (u32) -> u32 = same
  i32_bits_u32(f(u32(41)) + (same(true) ? u32(1) | u32(0)))
}
`},
		// The parameter of a generic function has its type once the other
		// arguments have determined it, whichever comes first.
		{"passed to a generic function", `
same[T]: (v: T): T = v

apply[T]: (f: (T) -> T, x: T): T = f(x)

twice[T]: (x: T, f: (T) -> T): T = f(f(x))

both[A, B]: (f: (A) -> A, g: (B) -> B, a: A, b: B): A = g(b) == b ? f(a) | a

main: (): i32 = i32_bits_u32(apply(same, u32(10)) + twice(u32(10), same) + both(same, same, u32(22), u8(1)))
`},
		{"a function of another package passed to a generic function", `
cmp := import("cmp")

fold[T]: (xs: []T, start: T, f: (T, T) -> T): T {
  acc: T = start
  i: u32 = 0
  while i < len(xs) {
    acc = f(acc, xs[i])
    i = i + u32(1)
  }
  acc
}

main: (): i32 {
  xs: [3]u32 = [u32(50), u32(42), u32(60)]
  i32_bits_u32(fold(view(&xs), u32(99), cmp.min))
}
`},
	})
}

// Where no position gives the name a function type there is no instance
// to name, and the checker says so with the registry's code for a type
// parameter that nothing determines (OAK-T1005). The first of these is the
// review's `type-system` F12: it passed `oak vet` and stopped the backend
// on "inferred callable f has no supported C signature", with no code and
// no place.
func TestGenericFunctionWithNothingToDetermineItIsRefused(t *testing.T) {
	for _, program := range []struct{ name, source string }{
		{"an inferred binding used at two types", `
identity[T]: (value: T): T = value

main: (): i32 = { f := identity; a: u32 = f(u32(1)); b: Bool = f(true); (a == 1 && b) ? 0 | 1 }
`},
		{"an inferred binding", `
same[T]: (v: T): T = v

main: (): i32 {
  f := same
  i32_bits_u32(f(u32(42)))
}
`},
		{"a conditional called where it stands", `
same[T]: (v: T): T = v

other: (v: u32): u32 = u32(0)

main: (): i32 = i32_bits_u32((u32(1) < u32(2) ? same | other)(u32(42)))
`},
		{"a position whose type says nothing of a parameter", `
first[A, B]: (a: A): A = a

main: (): i32 {
  f: (u32) -> u32 = first
  i32_bits_u32(f(u32(42)))
}
`},
		{"a constrained function", `
Position: type = { x: i32, y: i32 }

Point: type = struct {
  x: i32
  y: i32
}

sum_xy[T: Position]: (p: T): i32 = p.x + p.y

main: (): i32 {
  pt: Point = Point { x: 40, y: 2 }
  f := sum_xy
  f(pt)
}
`},
		{"a function of another package", `
cmp := import("cmp")

main: (): i32 {
  f := cmp.min
  i32_bits_u32(f(u32(42), u32(50)))
}
`},
	} {
		t.Run(program.name, func(t *testing.T) {
			t.Parallel()
			comp := functionValueCompilation(t, "undetermined", strings.TrimSpace(program.source)+"\n")
			for lane, check := range map[string]func() error{
				"a build": func() error { _, err := comp().EmitC().Get(); return err },
				"a check": func() error { _, err := comp().Check().Get(); return err },
			} {
				err := check()
				if err == nil || !strings.Contains(err.Error(), "OAK-T1005") || !strings.Contains(err.Error(), "is not determined here") {
					t.Errorf("%s: want OAK-T1005, got %v", lane, err)
				}
				if err != nil && (strings.Contains(err.Error(), "has no supported C signature") || strings.Contains(err.Error(), "codegen:")) {
					t.Errorf("%s: the backend's message is back: %v", lane, err)
				}
			}
		})
	}
}

// An index in callee position is a call of the element, whatever the index
// is (docs/spec/10-syntax.md section 13). With a name for the index it was
// read as a method call on the array and refused, by the checker and by
// the interpreter.
func TestIndexInCalleePositionCallsTheElement(t *testing.T) {
	functionValuesRun(t, "index_callee", []struct{ name, source string }{
		{"owned array", `
one: (x: u32): u32 = x + u32(1)

two: (x: u32): u32 = x + u32(2)

main: (): i32 {
  fs: [2](u32) -> u32 = [one, two]
  i: u32 = 1
  i32_bits_u32(fs[i](u32(40)))
}
`},
		{"view and span", `
one: (x: u32): u32 = x + u32(1)

two: (x: u32): u32 = x + u32(2)

through: (v: [](u32) -> u32, s: [*](u32) -> u32, i: u32, j: u32): u32 = v[i](u32(19)) + s[j](u32(21))

main: (): i32 {
  fs: [2](u32) -> u32 = [one, two]
  gs: [2](u32) -> u32 = [two, one]
  i: u32 = 0
  i32_bits_u32(through(view(&fs), span(&gs), i, i + u32(1)))
}
`},
		{"an index that is computed, and one inside another", `
one: (x: u32): u32 = x + u32(1)

two: (x: u32): u32 = x + u32(2)

main: (): i32 {
  table: [2][2](u32) -> u32 = [[one, two], [two, one]]
  i: u32 = 1
  j: u32 = 0
  i32_bits_u32(table[i][j](u32(19)) + table[i - u32(1)][j](u32(20)))
}
`},
		// What is indexed is evaluated once.
		{"the array is the result of a call", `
one: (x: u32): u32 = x + u32(1)

two: (x: u32): u32 = x + u32(2)

count: u32 = 0

table: (): [2](u32) -> u32 {
  count = count + u32(1)
  [one, two]
}

main: (): i32 {
  i: u32 = 1
  r: u32 = table()[i](u32(39))
  i32_bits_u32(r + count)
}
`},
		// The index is evaluated before the argument
		// (docs/spec/90-backend.md section 15).
		{"the index before the argument", `
one: (x: u32): u32 = x + u32(1)

three: (x: u32): u32 = x + u32(3)

turn: u32 = 0

next: (): u32 {
  turn = turn + u32(1)
  turn - u32(1)
}

main: (): i32 {
  fs: [2](u32) -> u32 = [one, three]
  r: u32 = fs[next()](next() + u32(40))
  i32_bits_u32(r)
}
`},
	})
}

const sideWithAMethod = `
Side: type = Left | Right

fn (s: Side) weight(k: u32): u32 = s ? | .Left => k + u32(1) | .Right => k
`

// bracketedMethods name a method in brackets after a value of a sum type
// that declares it. Each main gives 42 where the program runs.
var bracketedMethods = []struct{ name, source string }{
	{"a local", sideWithAMethod + `
main: (): i32 {
  s: Side = .Left
  i32_bits_u32(s[weight](u32(41)))
}
`},
	{"the result of a call", sideWithAMethod + `
pick: (): Side = .Left

main: (): i32 = i32_bits_u32(pick()[weight](u32(41)))
`},
	// The value is evaluated once.
	{"a call with an effect", sideWithAMethod + `
count: u32 = 0

next: (): Side {
  count = count + u32(1)
  .Left
}

main: (): i32 {
  r: u32 = next()[weight](u32(40))
  i32_bits_u32(r + count)
}
`},
	// A binding of the method's name does not make the brackets an
	// index: a sum type has no elements.
	{"beside a binding of that name", sideWithAMethod + `
main: (): i32 {
  s: Side = .Left
  weight: u32 = 0
  i32_bits_u32(s[weight](u32(41)) + weight)
}
`},
}

// The dotted form is the method call (docs/spec/10-syntax.md section 13),
// on every lane.
func TestDottedMethodCallRunsOnEveryLane(t *testing.T) {
	source := strings.TrimSpace(sideWithAMethod+`
main: (): i32 {
  s: Side = .Left
  i32_bits_u32(s.weight(u32(41)))
}
`) + "\n"
	checkOnEveryLane(t, "method_dotted", func() Compilation { return New().WithSource("method_dotted.oak", source) }, 42, false)
}

// A method named in brackets, `s[weight](x)`, is refused where code is
// generated, as the index it is written as (OAK-T1104): no compiled lane
// ever lowered the reading, and a build stopped in the C compiler on a
// marker for a program `oak vet` accepted.
func TestBracketedMethodIsRefusedWhereCodeIsGenerated(t *testing.T) {
	for _, program := range bracketedMethods {
		t.Run(program.name, func(t *testing.T) {
			t.Parallel()
			source := strings.TrimSpace(program.source) + "\n"
			functionValueRefusedWhereCodeIsGenerated(t, func() Compilation { return New().WithSource("method_bracketed.oak", source) }, "OAK-T1104", "index expression not supported for type: Side")
		})
	}
}

// A command that generates no code calls the method, as it did before the
// tree told a dot from a bracket. Whether the bracketed method is a form
// is not settled.
func TestBracketedMethodRunsWhereNoCodeIsGenerated(t *testing.T) {
	for _, program := range bracketedMethods {
		t.Run(program.name, func(t *testing.T) {
			t.Parallel()
			source := strings.TrimSpace(program.source) + "\n"
			if got := interpretCheckedCompilation(t, New().WithSource("method_bracketed.oak", source)); got != 42 {
				t.Errorf("interpreted %d, want 42", got)
			}
		})
	}
}

// A name in brackets that is no method of the receiver's type is an index
// on every lane: of a sum type, which has no elements, it is refused by
// every command.
func TestBracketedNameThatIsNoMethodIsAnIndex(t *testing.T) {
	source := strings.TrimSpace(sideWithAMethod+`
main: (): i32 {
  s: Side = .Left
  i32_bits_u32(s[nosuch](u32(41)))
}
`) + "\n"
	comp := func() Compilation { return New().WithSource("method_bracketed.oak", source) }
	if _, err := comp().Check().Get(); err == nil || !strings.Contains(err.Error(), "index expression not supported for type: Side") {
		t.Errorf("a check: want the index refused, got %v", err)
	}
	functionValueRefusedWhereCodeIsGenerated(t, comp, "OAK-T1104", "index expression not supported for type: Side")
}

// A match on a sum type whose value is a function is called where it
// stands, and passed. The temporary that holds the value had no C
// declaration, and the build stopped on "no statement position", a message
// with a place and no code.
func TestMatchOnASumTypeYieldsAFunctionWhereItStands(t *testing.T) {
	functionValuesRun(t, "match_callee", []struct{ name, source string }{
		{"called", `
one: (v: u32): u32 = v + u32(1)

two: (v: u32): u32 = v + u32(2)

Pick: type = A | B

main: (): i32 {
  k: Pick = .A
  i32_bits_u32((k ? | .A => one | .B => two)(u32(41)))
}
`},
		{"passed", `
one: (v: u32): u32 = v + u32(1)

two: (v: u32): u32 = v + u32(2)

Pick: type = A | B

apply: (f: (u32) -> u32, a: u32): u32 = f(a)

main: (): i32 {
  k: Pick = .B
  i32_bits_u32(apply((k ? | .A => one | .B => two), u32(40)))
}
`},
		{"with a payload that is the function", `
one: (v: u32): u32 = v + u32(1)

Step: type = Has: (u32) -> u32 | No

main: (): i32 {
  s: Step = .Has(one)
  i32_bits_u32((s ? | .Has(f) => f | .No => one)(u32(41)))
}
`},
	})
}

// The table: every place a function value stands, every way to make one
// and every way to use it, as one program each. A maker is a named
// function, a function declared inside the body, a function literal, a
// generic function at a type, a function of another package, a builtin by
// its name, the result of a call. A place is a local, a package-level
// binding, a parameter, a result, a record field, an element of an owned
// array and of a view, the payload of a sum, the argument of a generic
// record and of a generic sum, the value of a match arm and of a
// conditional. A use is a call where the value stands, a call after
// binding it, passing it, returning it, comparing it with itself, and for
// an element a call through an index that is a name.
type functionMaker struct {
	name string
	// functionType is the type of the value, parameterType the type of
	// its parameter, argument the argument made from x: u32, and result
	// what the function gives for x = 41.
	functionType, parameterType, argument, result string
	// declarations stand at package level and statements in the function
	// that makes the value; value is the expression. packageLevel says
	// the expression can stand outside a body.
	declarations, statements []string
	value                    string
	packageLevel             bool
}

func functionMakers() []functionMaker {
	plusOne := functionMaker{functionType: "(u32) -> u32", parameterType: "u32", argument: "x", result: "u32(42)", packageLevel: true}
	named, declared, literal, generic, other, builtin, called := plusOne, plusOne, plusOne, plusOne, plusOne, plusOne, plusOne
	named.name, named.declarations, named.value = "named", []string{"one: (v: u32): u32 = v + u32(1)"}, "one"
	declared.name, declared.statements, declared.value, declared.packageLevel = "declared inside", []string{"inner: (v: u32): u32 = v + u32(1)"}, "inner", false
	literal.name, literal.value = "literal", "fn(v: u32): u32 { v + u32(1) }"
	generic.name, generic.declarations, generic.value, generic.result = "generic", []string{"same[T]: (v: T): T = v"}, "same", "u32(41)"
	other.name, other.declarations, other.value, other.result = "of a package", []string{`bits := import("bits")`}, "bits.count_ones_u32", "u32(3)"
	builtin.name, builtin.value, builtin.result = "builtin", "u32_trunc_u64", "u32(41)"
	builtin.functionType, builtin.parameterType, builtin.argument = "(u64) -> u32", "u64", "u64(x)"
	called.name, called.declarations, called.value = "result of a call", []string{"one: (v: u32): u32 = v + u32(1)", "pick: (): (u32) -> u32 = one"}, "pick()"
	return []functionMaker{named, declared, literal, generic, other, builtin, called}
}

// functionPlace is where the value stands: the declarations and statements
// that put it there and the expression that reads it back. A place whose
// value is reached only inside a match arm names the scrutinee and the
// variants instead (binder), and a parameter is the place of a function
// that takes it (parameter). local says the maker's statements stand with
// the place's; indexed names the container for a call through a name.
type functionPlace struct {
	name                     string
	declarations, statements []string
	value, indexed           string
	binder                   []string
	parameter, makesInPlace  bool
}

func functionPlaceOf(name string, m functionMaker) functionPlace {
	ft, v := m.functionType, m.value
	other := "other: (v: " + m.parameterType + "): u32 = u32(0)"
	switch name {
	case "local":
		return functionPlace{name: name, statements: []string{"f: " + ft + " = " + v}, value: "f"}
	case "package-level binding":
		if m.packageLevel {
			return functionPlace{name: name, declarations: []string{"g: " + ft + " = " + v}, value: "g", makesInPlace: true}
		}
		return functionPlace{name: name, declarations: []string{"seed: (v: " + m.parameterType + "): u32 = u32(0)", "g: " + ft + " = seed"}, statements: []string{"g = " + v}, value: "g"}
	case "parameter":
		return functionPlace{name: name, value: "p", parameter: true}
	case "result":
		if len(m.statements) != 0 {
			return functionPlace{name: name, declarations: []string{"make: (): " + ft + " { " + strings.Join(m.statements, "; ") + "; " + v + " }"}, value: "make()", makesInPlace: true}
		}
		return functionPlace{name: name, declarations: []string{"make: (): " + ft + " = " + v}, value: "make()", makesInPlace: true}
	case "record field":
		return functionPlace{name: name, declarations: []string{"R: type = struct { f: " + ft + ", n: u8 }"}, statements: []string{"r: R = R { f: " + v + ", n: u8(1) }"}, value: "r.f"}
	case "array element":
		return functionPlace{name: name, statements: []string{"fs: [2]" + ft + " = [" + v + ", " + v + "]"}, value: "fs[0]", indexed: "fs"}
	case "view element":
		return functionPlace{name: name, statements: []string{"fs: [2]" + ft + " = [" + v + ", " + v + "]", "vw: []" + ft + " = view(&fs)"}, value: "vw[0]", indexed: "vw"}
	case "sum payload":
		return functionPlace{name: name, declarations: []string{"S: type = Has: " + ft + " | No", other}, statements: []string{"s: S = .Has(" + v + ")"}, binder: []string{"s", "Has", "No"}}
	case "generic record":
		return functionPlace{name: name, declarations: []string{"Box[T]: type = struct { v: T, n: u8 }"}, statements: []string{"b: Box[" + ft + "] = Box { v: " + v + ", n: u8(1) }"}, value: "b.v"}
	case "generic sum":
		return functionPlace{name: name, declarations: []string{"Opt[T]: type = Some: T | None", other}, statements: []string{"o: Opt[" + ft + "] = .Some(" + v + ")"}, binder: []string{"o", "Some", "None"}}
	case "match arm":
		return functionPlace{name: name, declarations: []string{"Pick: type = A | B", other}, statements: []string{"k: Pick = .A"}, value: "(k ? | .A => " + v + " | .B => other)"}
	case "conditional":
		return functionPlace{name: name, declarations: []string{other}, value: "(x < u32(1000) ? " + v + " | other)"}
	}
	panic("no such place: " + name)
}

var (
	functionPlaces = []string{"local", "package-level binding", "parameter", "result", "record field", "array element", "view element", "sum payload", "generic record", "generic sum", "match arm", "conditional"}
	functionUses   = []string{"call", "bind and call", "pass", "return", "compare", "call through a named index"}
)

// functionValueProgram is the program of one cell, and false for a use the
// place has no form for (an index where nothing is indexed).
func functionValueProgram(m functionMaker, placeName, use string) (string, bool) {
	place := functionPlaceOf(placeName, m)
	if use == "call through a named index" && place.indexed == "" {
		return "", false
	}
	ft, pt, argument, result := m.functionType, m.parameterType, m.argument, m.result
	lines := append([]string(nil), m.declarations...)
	for _, declaration := range place.declarations {
		if !slices.Contains(lines, declaration) {
			lines = append(lines, declaration)
		}
	}
	var made []string
	if !place.makesInPlace {
		made = m.statements
	}
	body := func(statements []string, value string) string {
		if len(statements) == 0 {
			return "= " + value
		}
		return "{ " + strings.Join(append(append([]string(nil), statements...), value), "; ") + " }"
	}
	// used is the statements and the u32 expression that use the value v
	// with the argument a.
	used := func(v, a string) ([]string, string) {
		switch use {
		case "call":
			return nil, v + "(" + a + ")"
		case "bind and call":
			return []string{"h: " + ft + " = " + v}, "h(" + a + ")"
		case "pass":
			return nil, "apply(" + v + ", " + a + ")"
		case "compare":
			if v == "p" || v == "q" {
				return nil, v + " == " + v + " ? u32(7) | u32(0)"
			}
			return []string{"c: " + ft + " = " + v}, "c == c ? u32(7) | u32(0)"
		case "call through a named index":
			return []string{"i: u32 = x & u32(1)"}, place.indexed + "[i](" + a + ")"
		}
		panic("no such use: " + use)
	}
	if use == "pass" {
		lines = append(lines, "apply: (f: "+ft+", a: "+pt+"): u32 = f(a)")
	}
	if use == "compare" {
		result = "u32(7)"
	}
	setup := append(append([]string(nil), made...), place.statements...)
	switch {
	case place.parameter && use == "return":
		lines = append(lines, "take: (p: "+ft+"): "+ft+" = p")
		lines = append(lines, "probe: (x: u32): u32 "+body(append(append([]string(nil), made...), "r: "+ft+" = take("+m.value+")"), "r("+argument+")"))
	case place.parameter:
		statements, value := used("p", "a")
		lines = append(lines, "take: (p: "+ft+", a: "+pt+"): u32 "+body(statements, value))
		lines = append(lines, "probe: (x: u32): u32 "+body(made, "take("+m.value+", "+argument+")"))
	case place.binder != nil && use == "return":
		lines = append(lines, "ret: (x: u32): "+ft+" "+body(setup, place.binder[0]+" ? | ."+place.binder[1]+"(h) => h | ."+place.binder[2]+" => other"))
		lines = append(lines, "probe: (x: u32): u32 { r: "+ft+" = ret(x); r("+argument+") }")
	case place.binder != nil && use == "bind and call":
		lines = append(lines, "probe: (x: u32): u32 "+body(setup, place.binder[0]+" ? | ."+place.binder[1]+"(q) => { h: "+ft+" = q; h("+argument+") } | ."+place.binder[2]+" => u32(0)"))
	case place.binder != nil:
		statements, value := used("q", argument)
		if use == "compare" {
			value = "(" + value + ")"
		}
		lines = append(lines, "probe: (x: u32): u32 "+body(append(setup, statements...), place.binder[0]+" ? | ."+place.binder[1]+"(q) => "+value+" | ."+place.binder[2]+" => u32(0)"))
	case use == "return":
		lines = append(lines, "ret: (x: u32): "+ft+" "+body(setup, place.value))
		lines = append(lines, "probe: (x: u32): u32 { r: "+ft+" = ret(x); r("+argument+") }")
	default:
		statements, value := used(place.value, argument)
		lines = append(lines, "probe: (x: u32): u32 "+body(append(setup, statements...), value))
	}
	lines = append(lines, "main: (): i32 = probe(u32(41)) == "+result+" ? 42 | 1")
	return strings.Join(lines, "\n") + "\n", true
}

// functionValueRefusal is the code a cell is refused with where code is
// generated, and by a check that generates none; "" for a cell that runs,
// and "" for the check where it accepts the program. Each is another
// rule's:
//
//   - a builtin is no value: its name is not a binding (OAK-T1001);
//   - a package-level binding is static storage, and a function's name is
//     no constant initializer (OAK-T0501, docs/spec/60-effects-allocation.md
//     section 10a): a compilation held to the code generator refuses it,
//     `oak vet` as a build, and a check that generates no code warns;
//   - `r.f(x)` never reads a field (OAK-T1202, docs/spec/10-syntax.md
//     section 13);
//   - a generic function in the arm of a match or a conditional that is
//     called where it stands has no position to give it a type (OAK-T1005,
//     docs/spec/20-types.md section 11.2).
func functionValueRefusal(maker, place, use string) (compiled, checked string) {
	switch {
	case maker == "builtin":
		return "OAK-T1001", "OAK-T1001"
	case use == "call" && (place == "record field" || place == "generic record"):
		return "OAK-T1202", "OAK-T1202"
	case place == "package-level binding":
		return "OAK-T0501", ""
	case maker == "generic" && use == "call" && (place == "match arm" || place == "conditional"):
		return "OAK-T1005", "OAK-T1005"
	}
	return "", ""
}

func TestFunctionValueInEveryPlace(t *testing.T) {
	ran, refused := 0, 0
	for _, maker := range functionMakers() {
		for _, place := range functionPlaces {
			for _, use := range functionUses {
				source, exists := functionValueProgram(maker, place, use)
				if !exists {
					continue
				}
				compiled, checked := functionValueRefusal(maker.name, place, use)
				if compiled != "" {
					refused++
				} else {
					ran++
				}
				t.Run(maker.name+"/"+place+"/"+use, func(t *testing.T) {
					t.Parallel()
					name := "function_value_" + strings.NewReplacer(" ", "_", "-", "_").Replace(maker.name+"_"+place+"_"+use)
					comp := functionValueCompilation(t, name, source)
					if compiled != "" {
						if _, err := comp().EmitC().Get(); err == nil || !strings.Contains(err.Error(), compiled) {
							t.Errorf("a build: want the refusal %s, got %v\n%s", compiled, err, source)
						}
						_, err := comp().Check().Get()
						switch {
						case checked == "" && err != nil:
							t.Errorf("a check: %v\n%s", err, source)
						case checked != "" && (err == nil || !strings.Contains(err.Error(), checked)):
							t.Errorf("a check: want the refusal %s, got %v\n%s", checked, err, source)
						}
						return
					}
					if got := interpretCheckedCompilation(t, comp()); got != 42 {
						t.Errorf("interpreted %d, want 42\n%s", got, source)
					}
					if _, code, abnormal := buildAndRunFrom(t, name, comp()); abnormal || code != 42 {
						t.Errorf("compiled exit=(%d, abnormal=%v), want 42\n%s", code, abnormal, source)
					}
				})
			}
		}
	}
	// 434 cells: 7 makers by 12 places by 5 uses, and the call through a
	// named index for the two places that have an element.
	if ran != 328 || refused != 106 {
		t.Errorf("the table ran %d programs and pinned %d refusals, want 328 and 106", ran, refused)
	}
}
