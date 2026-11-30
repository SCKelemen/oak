package compiler

import (
	"errors"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// Effect clauses on generic functions and on methods
// (docs/spec/60-effects-allocation.md section 2). A generic function is
// checked as its specializations, each of which carries the declaration's
// clauses; a method is a function of the call graph like any other. The
// review found both kinds of clause dropped, so they checked nothing
// (effects-discipline-memory F3). 15f8e3ea keeps the clauses of a generic
// function; the cases here that it already rejects guard it.

// effectDiagnostics returns the diagnostics of a program the effects phase
// must reject.
func effectDiagnostics(t *testing.T, name, src string) []*diagnostic.Diagnostic {
	t.Helper()
	_, err := New().WithSource(name+".oak", src).Check().Get()
	if err == nil {
		t.Fatalf("%s: checked; want an effect diagnostic", name)
	}
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) || rejected.Phase != "effects" {
		t.Fatalf("%s: want a rejection in the effects phase, got %v", name, err)
	}
	return rejected.Diagnostics
}

// The reproduction of F3: the clause of `ghot[T]` is checked on the
// specialization for u32, and the diagnostic names it and points at the
// clause.
func TestGenericForbidsIsCheckedOnEveryInstantiation(t *testing.T) {
	src := effectCalleePrelude + `ghot[T]: (x: T): i32 forbids { Os.Syscall } = i32(sys(c.Int(33)))
main: (): i32 = ghot(u32(1)) == i32(33) ? i32(0) | i32(1)
`
	found := effectDiagnostics(t, "generic_forbids", src)
	if len(found) != 1 || found[0].Code != CodeEffectForbidden {
		t.Fatalf("want one %s, got %v", CodeEffectForbidden, found)
	}
	d := found[0]
	if d.Message != "ghot[u32] forbids Os.Syscall, which sys performs: ghot[u32] -> sys" {
		t.Fatalf("message: %s", d.Message)
	}
	// The clause is the declaration's: the diagnostic points at its name
	// there, line 3, `ghot[T]: (x: T): i32 forbids { Os.Syscall }`.
	if line, column := d.Range.Start.Line+1, d.Range.Start.Character+1; line != 3 || column != 32 {
		t.Fatalf("reported at %d:%d, want 3:32", line, column)
	}

	// Every instantiation is checked, by inference and by explicit type
	// argument alike.
	twice := effectCalleePrelude + `ghot[T]: (x: T): i32 forbids { Os.Syscall } = i32(sys(c.Int(33)))
main: (): i32 = ghot(u32(1)) + ghot[u64](u64(1))
`
	found = effectDiagnostics(t, "generic_forbids_twice", twice)
	if len(found) != 2 {
		t.Fatalf("want one diagnostic for each instantiation, got %v", found)
	}
	for i, want := range []string{"ghot[u32] forbids Os.Syscall", "ghot[u64] forbids Os.Syscall"} {
		if found[i].Code != CodeEffectForbidden || !strings.HasPrefix(found[i].Message, want) {
			t.Fatalf("diagnostic %d: want %s starting %q, got %s", i, CodeEffectForbidden, want, found[i].PlainText())
		}
	}
}

// Each specialization carries its own copy of the clause, so the
// diagnostic of every one keeps the declaration's file and position. A
// clause shared between specializations is stamped for the last one only,
// and with 15f8e3ea alone the diagnostics of a function instantiated more
// than once have no file in a package build.
func TestGenericForbidsDiagnosticKeepsItsFile(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": "module example.com/gen\noak 0.1.0\n",
		"main.oak": `package main

sys: (ch: c.Int): c.Int effects { Os.Syscall } = c.extern("putchar")

ghot[T]: (x: T): i32 forbids { Os.Syscall } = i32(sys(c.Int(33)))

main: (): i32 = ghot(u32(1)) + ghot(u64(1)) + ghot(u8(1))
`,
	})
	_, err := New().WithPackageDir(root).Check().Get()
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) || rejected.Phase != "effects" {
		t.Fatalf("want a rejection in the effects phase, got %v", err)
	}
	if len(rejected.Diagnostics) != 3 {
		t.Fatalf("want one diagnostic for each of three instantiations, got %v", rejected.Diagnostics)
	}
	for _, d := range rejected.Diagnostics {
		line, column := d.Range.Start.Line+1, d.Range.Start.Character+1
		if d.Code != CodeEffectForbidden || filepath.Base(d.File) != "main.oak" || line != 5 || column != 32 {
			t.Fatalf("want %s at main.oak:5:32, got %s at %q:%d:%d: %s", CodeEffectForbidden, d.Code, d.File, line, column, d.Message)
		}
	}
}

// The clauses behave on an instantiation as on any function: a path
// through another generic function, the static contradiction, an unknown
// callee, and the row of a parameter.
func TestGenericClausesAreTheDeclarations(t *testing.T) {
	for _, tt := range []struct{ name, body, code, want string }{
		{
			name: "path through a generic callee",
			body: `inner[T]: (x: T): i32 = i32(sys(c.Int(33)))
outer[T]: (x: T): i32 forbids { Os.Syscall } = inner(x)
main: (): i32 = outer(u32(1))
`,
			code: CodeEffectForbidden,
			want: "outer[u32] forbids Os.Syscall, which sys performs: outer[u32] -> inner[u32] -> sys",
		},
		{
			// The effects clause is kept too: the caller of an
			// instantiation sees what the generic function declares.
			name: "declared effect reaches the caller",
			body: `gdecl[T]: (x: T, ch: c.Int): c.Int effects { Os.Syscall } = ch
hot: (): i32 forbids { Os.Syscall } = i32(gdecl(u32(1), c.Int(33)))
main: (): i32 = hot()
`,
			code: CodeEffectForbidden,
			want: "hot forbids Os.Syscall, which gdecl[u32] performs: hot -> gdecl[u32]",
		},
		{
			name: "contradiction",
			body: `gboth[T]: (x: T): T effects { Os.Syscall } forbids { Os.Syscall } = x
main: (): i32 = gboth(i32(0))
`,
			code: CodeEffectContradiction,
			want: "gboth[i32] declares Os.Syscall and forbids it",
		},
		{
			name: "unknown callee",
			body: `gcall[T]: (x: T, f: (T) -> T): T forbids { Os.Syscall } = f(x)
id32: (x: u32): u32 = x
main: (): i32 = i32_bits_u32(gcall(u32(0), id32))
`,
			code: CodeEffectUnknown,
			want: "gcall[u32] forbids effects, but the compiler cannot know the effects of a call through the function value f (gcall[u32])",
		},
		{
			name: "extensible record parameter",
			body: `P: type = struct { x: i32, y: i32 }
getx: (p: { r | x: i32 }): i32 forbids { Os.Syscall } = p.x + i32(sys(c.Int(33)))
main: (): i32 {
  p: P = P { x: i32(1), y: i32(2) }
  getx(p)
}
`,
			code: CodeEffectForbidden,
			want: "getx[P] forbids Os.Syscall, which sys performs: getx[P] -> sys",
		},
		{
			name: "constrained type parameter",
			body: `Position: type = { x: i32, y: i32 }
P: type = struct { x: i32, y: i32 }
sumxy[T: Position]: (p: T): i32 forbids { Os.Syscall } = p.x + p.y + i32(sys(c.Int(33)))
main: (): i32 {
  p: P = P { x: i32(1), y: i32(2) }
  sumxy(p)
}
`,
			code: CodeEffectForbidden,
			want: "sumxy[P] forbids Os.Syscall, which sys performs: sumxy[P] -> sys",
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			msg := checkError(t, "generic", effectCalleePrelude+tt.body, tt.code)
			if !strings.Contains(msg, tt.want) {
				t.Fatalf("want %q in the diagnostic: %s", tt.want, msg)
			}
		})
	}
	// A clause that holds is no obstacle: the instantiation compiles and
	// runs, with a rowed parameter as well.
	clean := `gapply[T]: (x: T, f: (T) -> T effects { }): T forbids { Os.Syscall, Memory.Allocate } = f(x)
inc: (x: u32): u32 = x + u32(1)
main: (): i32 = gapply(u32(41), inc) == u32(42) ? i32(42) | i32(1)
`
	code, abnormal := buildAndRun(t, "generic_forbids_clean", clean)
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}

const effectMethodPrelude = effectCalleePrelude + "Dev: type = Uart | Null\n"

// A method's clauses are checked, and a call to a method is a call to that
// method: its effects reach the caller by a named path.
func TestMethodClausesAndCallsAreChecked(t *testing.T) {
	for _, tt := range []struct{ name, body, code, want string }{
		{
			name: "forbids on a method",
			body: `fn (d: Dev) emit(ch: c.Int): c.Int forbids { Os.Syscall } = sys(ch)
main: (): i32 {
  d: Dev = Dev.Uart
  i32(d.emit(c.Int(33)))
}
`,
			code: CodeEffectForbidden,
			want: "Dev::emit forbids Os.Syscall, which sys performs: Dev::emit -> sys",
		},
		{
			name: "contradiction on a method",
			body: `fn (d: Dev) emit(ch: c.Int): c.Int effects { Os.Syscall } forbids { Os.Syscall } = ch
main: (): i32 {
  d: Dev = Dev.Uart
  i32(d.emit(c.Int(33)))
}
`,
			code: CodeEffectContradiction,
			want: "Dev::emit declares Os.Syscall and forbids it",
		},
		{
			name: "call to a method that reaches the effect",
			body: `fn (d: Dev) emit(ch: c.Int): c.Int = sys(ch)
hot: (): i32 forbids { Os.Syscall } = {
  d: Dev = Dev.Uart
  i32(d.emit(c.Int(33)))
}
main: (): i32 = hot()
`,
			code: CodeEffectForbidden,
			want: "hot forbids Os.Syscall, which sys performs: hot -> Dev::emit -> sys",
		},
		{
			name: "call to a method that declares the effect",
			body: `fn (d: Dev) emit(ch: c.Int): c.Int effects { Os.Syscall } = ch
hot: (): i32 forbids { Os.Syscall } = {
  d: Dev = Dev.Uart
  i32(d.emit(c.Int(33)))
}
main: (): i32 = hot()
`,
			code: CodeEffectForbidden,
			want: "hot forbids Os.Syscall, which Dev::emit performs: hot -> Dev::emit",
		},
		{
			name: "method reached through a method",
			body: `fn (d: Dev) raw(ch: c.Int): c.Int = sys(ch)
fn (d: Dev) emit(ch: c.Int): c.Int = d.raw(ch)
hot: (): i32 forbids { Os.Syscall } = {
  d: Dev = Dev.Uart
  i32(d.emit(c.Int(33)))
}
main: (): i32 = hot()
`,
			code: CodeEffectForbidden,
			want: "hot -> Dev::emit -> Dev::raw -> sys",
		},
		{
			// The receiver's type selects the method, not the name: a
			// function emit is not what d.emit calls.
			name: "method beside a function of its name",
			body: `emit: (ch: c.Int): c.Int = ch
fn (d: Dev) emit(ch: c.Int): c.Int = sys(ch)
hot: (): i32 forbids { Os.Syscall } = {
  d: Dev = Dev.Uart
  i32(d.emit(c.Int(33)))
}
main: (): i32 = hot()
`,
			code: CodeEffectForbidden,
			want: "hot -> Dev::emit -> sys",
		},
		{
			name: "argument for a rowed parameter of a method",
			body: `fn (d: Dev) each(f: (c.Int) -> c.Int effects { }, ch: c.Int): c.Int = f(ch)
hot: (): i32 forbids { Os.Syscall } = {
  d: Dev = Dev.Uart
  i32(d.each(sys, c.Int(33)))
}
main: (): i32 = hot()
`,
			code: CodeEffectRow,
			want: "hot: the value for parameter f of Dev::each, whose type allows effects {  }, performs Os.Syscall: sys",
		},
		{
			name: "row checked inside a method body",
			body: `apply: (f: (c.Int) -> c.Int effects { }, ch: c.Int): c.Int = f(ch)
fn (d: Dev) emit(ch: c.Int): c.Int = apply(sys, ch)
main: (): i32 {
  d: Dev = Dev.Uart
  i32(d.emit(c.Int(33)))
}
`,
			code: CodeEffectRow,
			want: "Dev::emit: the value for parameter f of apply, whose type allows effects {  }, performs Os.Syscall: sys",
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			msg := checkError(t, "method", effectMethodPrelude+tt.body, tt.code)
			if !strings.Contains(msg, tt.want) {
				t.Fatalf("want %q in the diagnostic: %s", tt.want, msg)
			}
		})
	}
}

// A forbidding function may call methods: one that performs nothing
// forbidden is accepted, by the receiver's type, and a rowed parameter of a
// method takes a value that fits.
func TestForbidsHoldsThroughMethods(t *testing.T) {
	for name, body := range map[string]string{
		"method without effects": `fn (d: Dev) emit(ch: c.Int): c.Int = ch
hot: (): i32 forbids { Os.Syscall } = {
  d: Dev = Dev.Uart
  i32(d.emit(c.Int(33)))
}
main: (): i32 = hot()
`,
		"method of another type performs the effect": `Log: type = File | Mem
fn (d: Dev) emit(ch: c.Int): c.Int = sys(ch)
fn (l: Log) emit(ch: c.Int): c.Int = ch
hot: (): i32 forbids { Os.Syscall } = {
  l: Log = Log.Mem
  i32(l.emit(c.Int(33)))
}
main: (): i32 = hot()
`,
		"rowed parameter of a method": `fn (d: Dev) each(f: (c.Int) -> c.Int effects { }, ch: c.Int): c.Int = f(ch)
hot: (): i32 forbids { Os.Syscall } = {
  d: Dev = Dev.Uart
  i32(d.each(pure, c.Int(33)))
}
main: (): i32 = hot()
`,
		"forbids on a method that holds": `fn (d: Dev) emit(ch: c.Int): c.Int forbids { Os.Syscall, Memory.Allocate } = pure(ch)
main: (): i32 {
  d: Dev = Dev.Uart
  i32(d.emit(c.Int(33)))
}
`,
	} {
		t.Run(name, func(t *testing.T) {
			if _, err := New().WithSource("methods.oak", effectMethodPrelude+body).Check().Get(); err != nil {
				t.Fatalf("the forbids holds and the program must check: %v", err)
			}
		})
	}
}
