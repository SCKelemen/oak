package compiler

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/target"
)

// A generic function instantiates at an instance of a generic type
// (docs/spec/20-types.md §11.2: "a nested type argument retains its full
// type application through substitution"). The review found the call
// rejected with "expected Box_u8, got Box_u8" (compiler-pipeline F3): the
// type argument was substituted as an identifier spelled with the
// instance's symbol, and that identifier resolved to a different type.

// interpretCheckedCompilation evaluates the checked tree of comp in the
// interpreter with the checker's types installed (SetCheckedTypes), so a
// constructor of a generic instance resolves, and calls main(), as
// interpretChecked does for one source.
func interpretCheckedCompilation(t *testing.T, comp Compilation) int64 {
	t.Helper()
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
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

// checkOnEveryLane runs one compilation through the interpreter, the C
// backend and the native backend (as oak build --native lowers an
// executable: the bodies main reaches), and requires main's result on
// each. compiledOnly leaves the interpreter out, for programs that use
// size_of.
func checkOnEveryLane(t *testing.T, name string, comp func() Compilation, want int64, compiledOnly bool) {
	t.Helper()
	checkOnEveryLaneForTarget(t, name, comp, want, compiledOnly, target.Target{})
}

// checkOnEveryLaneForTarget is checkOnEveryLane for a program whose C
// lane needs one architecture. On a host of another architecture the C
// lane compiles for the target and does not run the result.
func checkOnEveryLaneForTarget(t *testing.T, name string, comp func() Compilation, want int64, compiledOnly bool, tgt target.Target) {
	t.Helper()
	if !compiledOnly {
		t.Run("interpreter", func(t *testing.T) {
			if got := interpretCheckedCompilation(t, comp()); got != want {
				t.Errorf("interpreted %d, want %d", got, want)
			}
		})
	}
	t.Run("c", func(t *testing.T) {
		if tgt.Arch != "" && tgt.Arch != runtime.GOARCH {
			if _, err := comp().WithTarget(tgt).EmitC().Get(); err != nil {
				t.Errorf("cross-compile for %s: %v", tgt, err)
			}
			return
		}
		if _, code, abnormal := buildAndRunFrom(t, name, comp()); abnormal || int64(code) != want {
			t.Errorf("compiled exit=(%d, abnormal=%v), want %d", code, abnormal, want)
		}
	})
	t.Run("native", func(t *testing.T) {
		if code, abnormal := buildNativeAndRun(t, name+"_native", comp()); abnormal || int64(code) != want {
			t.Errorf("native exit=(%d, abnormal=%v), want %d", code, abnormal, want)
		}
	})
}

// buildNativeAndRun builds comp as `oak build --native` builds an
// executable and runs it: the bodies main reaches go through the native
// backend, and their companion object is linked when there is one (a
// program whose every body stays with the C backend has none).
func buildNativeAndRun(t *testing.T, name string, comp Compilation) (exitCode int, abnormal bool) {
	t.Helper()
	requireArm64Host(t)
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	native, err := comp.WithNativeBodies().WithNativeAsm().WithEntryReachable().EmitNative(HostObjectFormat()).Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	dir := t.TempDir()
	cPath := filepath.Join(dir, name+".c")
	binPath := filepath.Join(dir, name)
	if err := os.WriteFile(cPath, []byte(native.C), 0o644); err != nil {
		t.Fatal(err)
	}
	args := []string{"-std=c99", "-O1", "-ffp-contract=off", "-o", binPath, cPath}
	if len(native.Object) != 0 {
		objPath := filepath.Join(dir, name+"_asm.o")
		if err := os.WriteFile(objPath, native.Object, 0o644); err != nil {
			t.Fatal(err)
		}
		args = append(args, objPath)
	}
	args = append(args, "-lm")
	if combined, err := exec.Command(cc, args...).CombinedOutput(); err != nil {
		t.Fatalf("cc failed: %v\n%s\n--- generated C ---\n%s", err, combined, native.C)
	}
	ctx, cancel := context.WithTimeout(context.Background(), runDeadline)
	defer cancel()
	err = exec.CommandContext(ctx, binPath).Run()
	if ctx.Err() == context.DeadlineExceeded {
		t.Fatalf("compiled program %s did not finish within %s (killed)", name, runDeadline)
	}
	if err == nil {
		return 0, false
	}
	if exitErr, ok := err.(*exec.ExitError); ok {
		return exitErr.ExitCode(), exitErr.ExitCode() < 0
	}
	t.Fatalf("failed to run binary: %v", err)
	return 0, false
}

func TestGenericFunctionAtGenericTypeInstance(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		want         int64
		compiledOnly bool
	}{
		// The review's reduction (regressions corpus, compiler-pipeline f03).
		{name: "size of a record instance", compiledOnly: true, want: 0, source: `
Box[A]: type = struct { a: A }

f1[T]: (x: T): u32 = size_of[T]()

main: (): i32 {
  p: Box[u8]
  p.a = u8(1)
  r: u32 = f1(p)
  r == u32(1) ? i32(0) | i32(1)
}`},
		{name: "inferred", want: 42, source: `
Box[A]: type = struct { a: A }

keep[T]: (x: T): T = x

main: (): i32 {
  p: Box[u8]
  p.a = u8(42)
  k: Box[u8] = keep(p)
  i32(k.a)
}`},
		{name: "explicit", want: 42, source: `
Box[A]: type = struct { a: A }

keep[T]: (x: T): T = x

main: (): i32 {
  p: Box[u8]
  p.a = u8(42)
  k: Box[u8] = keep[Box[u8]](p)
  i32(k.a)
}`},
		{name: "nested instance", want: 42, source: `
Box[A]: type = struct { a: A }

keep[T]: (x: T): T = x

main: (): i32 {
  p: Box[u8]
  p.a = u8(42)
  q: Box[Box[u8]]
  q.a = p
  k: Box[Box[u8]] = keep(q)
  inner: Box[u8] = keep(k.a)
  i32(inner.a)
}`},
		{name: "two instances", want: 42, source: `
Box[A]: type = struct { a: A }

keep[T]: (x: T): T = x

main: (): i32 {
  p: Box[u8]
  p.a = u8(40)
  q: Box[u16]
  q.a = u16(2)
  small: Box[u8] = keep(p)
  wide: Box[u16] = keep(q)
  i32(small.a) + i32(wide.a)
}`},
		{name: "two sizes", compiledOnly: true, want: 42, source: `
Box[A]: type = struct { a: A }

f1[T]: (x: T): u32 = size_of[T]()

main: (): i32 {
  p: Box[u8]
  p.a = u8(1)
  q: Box[u32]
  q.a = u32(2)
  f1(p) == u32(1) && f1(q) == u32(4) && f1(u16(3)) == u32(2) ? i32(42) | i32(1)
}`},
		{name: "two parameters", want: 42, source: `
Pair[A, B]: type = struct { a: A, b: B }

swap[T, U]: (x: T, y: U): U = y

main: (): i32 {
  p: Pair[u8, u16]
  p.a = u8(2)
  p.b = u16(40)
  q: Pair[u16, u8]
  q.a = u16(40)
  q.b = u8(2)
  r: Pair[u16, u8] = swap(p, q)
  s: Pair[u8, u16] = swap(q, p)
  i32(r.a) + i32(s.a)
}`},
		{name: "argument of an instance", want: 42, source: `
Box[A]: type = struct { a: A }

unbox[T]: (b: Box[T]): T = b.a

main: (): i32 {
  p: Box[u8]
  p.a = u8(42)
  q: Box[Box[u8]]
  q.a = p
  inner: Box[u8] = unbox(q)
  i32(unbox(inner))
}`},
		{name: "template calls template", want: 42, source: `
Pair[A, B]: type = struct { a: A, b: B }

first[T]: (x: T): T = x

twice[T]: (x: T): Pair[T, T] {
  p: Pair[T, T]
  p.a = x
  p.b = x
  first(p)
}

main: (): i32 {
  p: Pair[u8, u8] = twice(u8(21))
  q: Pair[Pair[u8, u8], Pair[u8, u8]] = twice(p)
  i32(q.a.a) + i32(q.b.b)
}`},
		{name: "sum instance", want: 42, source: `
Maybe[T]: type = Just: T | Nothing

keep[T]: (x: T): T = x

main: (): i32 {
  o: Maybe[u8] = .Just(u8(42))
  k: Maybe[u8] = keep(o)
  e: Maybe[u8] = keep[Maybe[u8]](.Nothing)
  a: i32 = k ? | .Just(n) => i32(n) | .Nothing => i32(1)
  b: i32 = e ? | .Just(n) => i32(n) | .Nothing => i32(0)
  a + b
}`},
		{name: "library sums", want: 42, source: `
import(std)

Fault: type = Bad | Worse

keep[T]: (x: T): T = x

main: (): i32 {
  o: Optional[u8] = .Some(u8(40))
  r: Result[u8, Fault] = .Ok(u8(2))
  ko: Optional[u8] = keep(o)
  kr: Result[u8, Fault] = keep(r)
  a: i32 = ko ? | .Some(n) => i32(n) | .None => i32(0)
  b: i32 = kr ? | .Ok(n) => i32(n) | .Err(e) => i32(0)
  a + b
}`},
		{name: "sum of a record instance", want: 42, source: `
Box[A]: type = struct { a: A }
Maybe[T]: type = Just: T | Nothing

keep[T]: (x: T): T = x

main: (): i32 {
  p: Box[u8]
  p.a = u8(42)
  o: Maybe[Box[u8]] = .Just(p)
  k: Maybe[Box[u8]] = keep(o)
  k ? | .Just(b) => i32(keep(b).a) | .Nothing => i32(1)
}`},
		{name: "record of a sum instance", want: 42, source: `
Box[A]: type = struct { a: A }
Maybe[T]: type = Just: T | Nothing

keep[T]: (x: T): T = x

main: (): i32 {
  p: Box[Maybe[u8]] = Box { a: .Just(u8(42)) }
  k: Box[Maybe[u8]] = keep(p)
  keep(k.a) ? | .Just(n) => i32(n) | .Nothing => i32(1)
}`},
		{name: "const parameter", want: 42, source: `
Ring[T, N: u32]: type = struct { buffer: [N]T, count: u32 }

keep[T]: (x: T): T = x
capacity[T, N: u32]: (r: Ring[T, N]): u32 = N

main: (): i32 {
  r: Ring[u8, 4]
  r.buffer[3] = u8(42)
  r.count = u32(4)
  k: Ring[u8, 4] = keep(r)
  capacity(k) == k.count ? i32(k.buffer[3]) | i32(1)
}`},
		{name: "uniform call", want: 42, source: `
Box[A]: type = struct { a: A }

get[T]: (b: Box[T]): T = b.a
keep[T]: (x: T): T = x

main: (): i32 {
  p: Box[u8]
  p.a = u8(42)
  q: Box[Box[u8]]
  q.a = p
  i32(q.keep().get().get())
}`},
		{name: "field accessor", want: 42, source: `
Box[A]: type = struct { a: A }

project[T, U]: (f: (T) -> U, x: T): U = f(x)

main: (): i32 {
  p: Box[u8]
  p.a = u8(42)
  q: Box[Box[u8]]
  q.a = p
  inner: Box[u8] = project(.a, q)
  i32(project(.a, inner))
}`},
		// A declared type may own the short spelling of an instance's
		// symbol; the instance then has another symbol, and both types
		// instantiate the template (docs/spec/20-types.md §11.2).
		{name: "declared type spelled like the symbol", want: 42, source: `
Box[A]: type = struct { a: A }
Box_u8: type = struct { b: u8 }

keep[T]: (x: T): T = x

main: (): i32 {
  p: Box[u8]
  p.a = u8(40)
  d: Box_u8 = Box_u8 { b: u8(2) }
  k: Box[u8] = keep(p)
  e: Box_u8 = keep(d)
  i32(k.a) + i32(e.b)
}`},
		// A canonicalized operand (ok == true, + 0) sends the specialized
		// program through a second, independent check
		// (compiler/compilation.go): the specializations must read there
		// as they did where they were made.
		{name: "checked again after canonicalization", want: 42, source: `
Box[A]: type = struct { a: A }

keep[T]: (x: T): T = x

main: (): i32 {
  p: Box[u8]
  p.a = u8(42)
  q: Box[Box[u8]]
  q.a = keep(p)
  ok: Bool = keep(q).a.a == u8(42)
  ok == true ? i32(keep(p).a) + i32(0) | i32(1)
}`},
		{name: "open record parameter", want: 42, source: `
Tagged[A]: type = struct { tag: u8, a: A }

tag_of: (r: { rest | tag: u8 }): u8 = r.tag

main: (): i32 {
  p: Tagged[u16]
  p.tag = u8(40)
  q: Tagged[Tagged[u16]]
  q.tag = u8(2)
  q.a = p
  i32(tag_of(p)) + i32(tag_of(q))
}`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := strings.TrimSpace(tc.source) + "\n"
			name := "generic_instance_" + strings.ReplaceAll(tc.name, " ", "_")
			checkOnEveryLane(t, name, func() Compilation { return New().WithSource(name+".oak", src) }, tc.want, tc.compiledOnly)
		})
	}
}

// An explicit and an inferred call at one instance are one specialization:
// the instance has one identity however the call names it.
func TestGenericFunctionAtInstanceSpecializesOnce(t *testing.T) {
	const source = `
Box[A]: type = struct { a: A }

keep[T]: (x: T): T = x
again[T]: (x: T): T = keep(x)

main: (): i32 {
  p: Box[u8]
  p.a = u8(14)
  a: Box[u8] = keep(p)
  b: Box[u8] = keep[Box[u8]](p)
  c: Box[u8] = again(p)
  i32(a.a) + i32(b.a) + i32(c.a)
}
`
	model, err := New().WithSource("generic_instance_once.oak", source).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	var names []string
	for _, instance := range model.TypeChecker.InstantiatedFunctions() {
		// An instance is named by its spelling behind a prefix no program
		// writes (ast.InstanceName).
		names = append(names, ast.SourceSpelling(instance.Name.Value))
	}
	if got := strings.Join(names, " "); got != "keep_Box_u8 again_Box_u8" {
		t.Fatalf("specializations %q, want keep_Box_u8 and again_Box_u8, each once", got)
	}
	checkOnEveryLane(t, "generic_instance_once", func() Compilation { return New().WithSource("generic_instance_once.oak", source) }, 42, false)
}

// The instance and the generic function may come from different packages,
// and uniform call syntax (docs/spec/10-syntax.md §13) finds the exported
// functions of the package that declares the instance's generic type.
func TestGenericFunctionAtInstanceOfImportedType(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": helloManifest,
		"shapes/shapes.oak": `package shapes

pub Box[A]: type = struct { a: A }
pub Maybe[T]: type = Just: T | Nothing

pub keep[T]: (x: T): T = x
pub get[T]: (b: Box[T]): T = b.a
pub signed: (b: Box[i32]): i32 = b.a
pub or_zero: (o: Maybe[u8]): u8 = o ? | .Just(n) => n | .Nothing => u8(0)

pub boxed: (v: u8): Box[u8] {
  b: Box[u8]
  b.a = v
  keep(b)
}
`,
		"main.oak": `package main

import("example.com/hello/shapes")

mine[T]: (x: T): T = x

main: (): i32 = {
  p: shapes.Box[u8] = shapes.boxed(u8(10))
  q: shapes.Box[shapes.Box[u8]]
  q.a = mine(p)
  r: shapes.Box[shapes.Box[u8]] = shapes.keep(q)
  o: shapes.Maybe[shapes.Box[u8]] = .Just(r.a)
  n: i32 = shapes.keep(mine(o)) ? | .Just(b) => i32(b.a) | .Nothing => i32(0)
  s: shapes.Box[i32]
  s.a = i32(2)
  m: shapes.Maybe[u8] = .Just(u8(10))
  n + i32(mine(r).a.a) + i32(r.get().get()) + s.signed() + i32(m.or_zero())
}
`,
	})
	checkOnEveryLane(t, "generic_instance_imported", func() Compilation { return New().WithPackageDir(root) }, 42, false)
}
