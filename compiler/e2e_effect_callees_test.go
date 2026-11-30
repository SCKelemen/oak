package compiler

import (
	"strings"
	"testing"
)

// Callee resolution in the effect analysis
// (docs/spec/60-effects-allocation.md section 2): every call is resolved to
// a top-level function, is a call through a function value known by its row,
// or is unknown, and an unknown call violates any forbids that reaches it.
// The review found a function value bound without a type annotation called
// as if it were a builtin (effects-discipline-memory F2).

const effectCalleePrelude = `sys: (ch: c.Int): c.Int effects { Os.Syscall } = c.extern("putchar")
pure: (ch: c.Int): c.Int = ch
`

// checkError is effectError for a program judged by the check alone: a
// package-level binding that holds a function is not a constant C
// initializer, so such a program never reaches C emission.
func checkError(t *testing.T, name, src, code string) string {
	t.Helper()
	_, err := New().WithSource(name+".oak", src).Check().Get()
	if err == nil {
		t.Fatalf("%s: checked; want %s", name, code)
	}
	if !strings.Contains(err.Error(), code) {
		t.Fatalf("%s: want %s, got %v", name, code, err)
	}
	return err.Error()
}

// Each program performs Os.Syscall, or could, through a function value under
// a function that forbids it. None names the callee where it is called, so
// each fails closed and names the value.
func TestForbidsFailsClosedOnEveryFunctionValue(t *testing.T) {
	for _, tt := range []struct{ name, body, want string }{
		{
			name: "local bound without an annotation",
			body: `hot: (): i32 forbids { Os.Syscall } = {
  f := sys
  i32(f(c.Int(33)))
}
main: (): i32 = hot()
`,
			want: "a call through the function value f (hot)",
		},
		{
			// Nothing is guessed from the initializer: the binding is a
			// value, and a later assignment could replace it.
			name: "local bound to a function without effects",
			body: `hot: (): i32 forbids { Os.Syscall } = {
  f := pure
  i32(f(c.Int(33)))
}
main: (): i32 = hot()
`,
			want: "a call through the function value f (hot)",
		},
		{
			name: "record field read into a local",
			body: `S: type = struct { run: (c.Int) -> c.Int }
hot: (): i32 forbids { Os.Syscall } = {
  s: S = S { run: sys }
  r := s.run
  i32(r(c.Int(33)))
}
main: (): i32 = hot()
`,
			want: "a call through the function value r (hot)",
		},
		{
			name: "conditional value",
			body: `hot: (flag: Bool): i32 forbids { Os.Syscall } = {
  f := flag ? sys | pure
  i32(f(c.Int(33)))
}
main: (): i32 = hot(true)
`,
			want: "a call through the function value f (hot)",
		},
		{
			name: "copy of a rowed parameter",
			body: `apply: (f: (c.Int) -> c.Int effects { Os.Syscall }, x: c.Int): c.Int forbids { Os.Syscall } = {
  g := f
  g(x)
}
main: (): i32 = i32(apply(sys, c.Int(33)))
`,
			want: "a call through the function value g (apply)",
		},
		{
			name: "parameter of a function literal",
			body: `hot: (): i32 forbids { Os.Syscall } = {
  i32((fn(g: (c.Int) -> c.Int): c.Int = g(c.Int(33)))(sys))
}
main: (): i32 = hot()
`,
			want: "a call through the function value g (hot)",
		},
		{
			name: "pattern binder",
			body: `Holder: type = Has: ((c.Int) -> c.Int) | Nope
hot: (): i32 forbids { Os.Syscall } = {
  h: Holder = Holder.Has(sys)
  h ?
    | .Has(f) => i32(f(c.Int(33)))
    | .Nope => i32(0)
}
main: (): i32 = hot()
`,
			want: "a call through the function value f (hot)",
		},
		{
			// A pattern binder may share the name of a function of the
			// program: the call goes through the binder.
			name: "pattern binder named like a function",
			body: `Holder: type = Has: ((c.Int) -> c.Int) | Nope
hot: (): i32 forbids { Os.Syscall } = {
  h: Holder = Holder.Has(sys)
  h ?
    | .Has(pure) => i32(pure(c.Int(33)))
    | .Nope => i32(0)
}
main: (): i32 = hot()
`,
			want: "a call through the function value pure (hot)",
		},
		{
			name: "parameter of a function literal named like a function",
			body: `hot: (): i32 forbids { Os.Syscall } = {
  i32((fn(pure: (c.Int) -> c.Int): c.Int = pure(c.Int(33)))(sys))
}
main: (): i32 = hot()
`,
			want: "a call through the function value pure (hot)",
		},
		{
			// The checker types the copy as a foreign function pointer
			// (docs/spec/92-ffi.md section 2.10), which is a function
			// value as much as an Oak one.
			name: "copy of a foreign function pointer",
			body: `quiet: (p: c.Ptr): i32 forbids { Os.Syscall } {
  r: i32 = 0
  unsafe {
    f: c.Fn[(c.Int) -> c.Int] = c.fn_at(p)
    g := f
    r = i32(g(c.Int(i32(1))))
  }
  r
}
main: (): i32 { quiet(c.null()) }
`,
			want: "a call through the function value g (quiet)",
		},
		{
			name: "result of a call bound to a local",
			body: `get: (): ((c.Int) -> c.Int) = sys
hot: (): i32 forbids { Os.Syscall } = {
  f := get()
  i32(f(c.Int(33)))
}
main: (): i32 = hot()
`,
			want: "a call through the function value f (hot)",
		},
		{
			name: "deferred call",
			body: `hot: (): i32 forbids { Os.Syscall } = {
  f := sys
  defer f(c.Int(33))
  i32(0)
}
main: (): i32 = hot()
`,
			want: "a call through the function value f (hot)",
		},
		{
			name: "pipeline",
			body: `hot: (): i32 forbids { Os.Syscall } = {
  f := sys
  i32(c.Int(33) |> f)
}
main: (): i32 = hot()
`,
			want: "a call through the function value f (hot)",
		},
		{
			name: "reached through a callee",
			body: `mid: (x: c.Int): c.Int = {
  f := sys
  f(x)
}
hot: (): i32 forbids { Os.Syscall } = i32(mid(c.Int(33)))
main: (): i32 = hot()
`,
			want: "a call through the function value f (hot -> mid)",
		},
		{
			name: "function declared inside the body",
			body: `hot: (): i32 forbids { Os.Syscall } = {
  inner: (ch: c.Int): c.Int effects { Os.Syscall } = ch
  i32(inner(c.Int(33)))
}
main: (): i32 = hot()
`,
			want: "a call through the function value inner (hot)",
		},
		{
			name: "function parameter of a function declared inside the body",
			body: `hot: (): i32 forbids { Os.Syscall } = {
  inner: (g: (c.Int) -> c.Int effects { }, x: c.Int): c.Int = g(x)
  i32(inner(sys, c.Int(33)))
}
main: (): i32 = hot()
`,
			want: "a call through the function value g (hot)",
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			msg := checkError(t, "value", effectCalleePrelude+tt.body, CodeEffectUnknown)
			if !strings.Contains(msg, tt.want) {
				t.Fatalf("want %q in the diagnostic: %s", tt.want, msg)
			}
		})
	}
}

// A package-level binding that holds a function is a function value like a
// local one: a call through it is unknown without a row.
func TestForbidsFailsClosedOnAPackageLevelFunctionValue(t *testing.T) {
	msg := checkError(t, "global_value", effectCalleePrelude+`G: (c.Int) -> c.Int = sys
hot: (): i32 forbids { Os.Syscall } = i32(G(c.Int(33)))
main: (): i32 = hot()
`, CodeEffectUnknown)
	if !strings.Contains(msg, "a call through the function value G (hot)") {
		t.Fatalf("the binding is not named: %s", msg)
	}
	msg = checkError(t, "global_record", effectCalleePrelude+`S: type = struct { run: (c.Int) -> c.Int }
G: S = S { run: sys }
hot: (): i32 forbids { Os.Syscall } = {
  r := G.run
  i32(r(c.Int(33)))
}
main: (): i32 = hot()
`, CodeEffectUnknown)
	if !strings.Contains(msg, "a call through the function value r (hot)") {
		t.Fatalf("the binding is not named: %s", msg)
	}
}

// The same holds across packages: a function of another package bound to a
// local is a value.
func TestForbidsFailsClosedOnAnImportedFunctionValue(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": "module example.com/m\noak 0.1.0\n",
		"lib/lib.oak": `package lib

sys: (ch: c.Int): c.Int effects { Os.Syscall } = c.extern("putchar")
pub emit: (ch: c.Int): c.Int = sys(ch)
`,
		"main.oak": `package main
import("example.com/m/lib")
hot: (): i32 forbids { Os.Syscall } = {
  f := lib.emit
  i32(f(c.Int(33)))
}
main: (): i32 = hot()
`,
	})
	_, err := New().WithPackageDir(root).EmitC().Get()
	if err == nil || !strings.Contains(err.Error(), CodeEffectUnknown) || !strings.Contains(err.Error(), "a call through the function value f (hot)") {
		t.Fatalf("want %s naming f, got %v", CodeEffectUnknown, err)
	}
}

// A method call is a call to the method whatever its receiver is called:
// `c` is also the name of the foreign library, whose members carry no
// effect, and a receiver of that name was read as the library.
func TestForbidsSeesAMethodOfAReceiverNamedLikeALibrary(t *testing.T) {
	for _, receiver := range []string{"c", "simd", "arm64", "d"} {
		t.Run(receiver, func(t *testing.T) {
			src := `sys: (ch: i32): i32 effects { Os.Syscall } = ch
Dev: type = Uart | Null
fn (d: Dev) emit(ch: i32): i32 = sys(ch)
hot: (` + receiver + `: Dev): i32 forbids { Os.Syscall } = ` + receiver + `.emit(i32(33))
main: (): i32 = hot(Dev.Uart)
`
			msg := checkError(t, "method_"+receiver, src, CodeEffectForbidden)
			if !strings.Contains(msg, "hot forbids Os.Syscall, which sys performs: hot -> Dev::emit -> sys") {
				t.Fatalf("the path through the method is not named: %s", msg)
			}
		})
	}
}

// What the checker does not type as a function value is not one: builtins,
// conversions and a local that shares a builtin's name stay effect-free, and
// a call through a rowed value is known by its row wherever it is bound.
func TestForbidsHoldsWhereTheCalleeIsKnown(t *testing.T) {
	for name, body := range map[string]string{
		"builtins and conversions": `hot: (v: []u8): u32 forbids { Os.Syscall, Memory.Allocate } = {
  assert(len(v) > u32(0))
  part: []u8 = subslice(v, u32(0), u32(1))
  u32(part[0]) + u32_trunc_u64(u64(len(v)))
}
main: (): i32 {
  bytes: [2]u8 = [2]u8{ u8(1), u8(2) }
  hot(view(&bytes)) == u32(3) ? i32(0) | i32(1)
}
`,
		"local named like a builtin": `hot: (v: []u8): u32 forbids { Os.Syscall } = {
  len: u32 = len(v)
  len
}
main: (): i32 = i32(0)
`,
		"rowed local": `hot: (): i32 forbids { Os.Syscall } = {
  f: (c.Int) -> c.Int effects { } = pure
  i32(f(c.Int(33)))
}
main: (): i32 = hot()
`,
		"rowed parameter": `apply: (f: (c.Int) -> c.Int effects { }, x: c.Int): c.Int forbids { Os.Syscall } = f(x)
main: (): i32 = i32(apply(pure, c.Int(33)))
`,
		"rowed parameter of a literal called where it is written": `hot: (): i32 forbids { Os.Syscall } = {
  i32((fn(g: (c.Int) -> c.Int effects { }): c.Int = g(c.Int(33)))(pure))
}
main: (): i32 = hot()
`,
		"rowed package-level binding": `G: (c.Int) -> c.Int effects { } = pure
hot: (): i32 forbids { Os.Syscall } = i32(G(c.Int(33)))
main: (): i32 = hot()
`,
	} {
		t.Run(name, func(t *testing.T) {
			if _, err := New().WithSource("known.oak", effectCalleePrelude+body).Check().Get(); err != nil {
				t.Fatalf("the forbids holds and the program must check: %v", err)
			}
		})
	}
}

// A value enters a rowed type in the initializer of a package-level binding
// and in the argument of a literal called where it is written, as it does in
// a local declaration and in an argument of a named function.
func TestEffectRowIsCheckedAtEveryEntry(t *testing.T) {
	for _, tt := range []struct{ name, body, want string }{
		{
			name: "package-level declaration",
			body: `G: (c.Int) -> c.Int effects { } = sys
hot: (): i32 forbids { Os.Syscall } = i32(G(c.Int(33)))
main: (): i32 = hot()
`,
			want: "G: the value for the declaration of G, whose type allows effects {  }, performs Os.Syscall: sys",
		},
		{
			name: "record literal in a package-level initializer",
			body: `Step: type = struct { run: (c.Int) -> c.Int effects { } }
G: Step = Step { run: sys }
hot: (): i32 forbids { Os.Syscall } = {
  r: (c.Int) -> c.Int effects { } = G.run
  i32(r(c.Int(33)))
}
main: (): i32 = hot()
`,
			want: "G: the value for field run of Step, whose type allows effects {  }, performs Os.Syscall: sys",
		},
		{
			// Assignment is checked against the row of the binding
			// written, and a package-level binding is one.
			name: "assignment to a package-level binding",
			body: `G: (c.Int) -> c.Int effects { } = pure
set: (): () {
  G = sys
}
hot: (): i32 forbids { Os.Syscall } = i32(G(c.Int(33)))
main: (): i32 {
  set()
  hot()
}
`,
			want: "set: the value for the assignment to G, whose type allows effects {  }, performs Os.Syscall: sys",
		},
		{
			// A pattern binder that shares a function's name is the
			// binder where a value enters a row, not the function.
			name: "pattern binder named like a function",
			body: `Holder: type = Has: ((c.Int) -> c.Int) | Nope
hot: (): i32 forbids { Os.Syscall } = {
  h: Holder = Holder.Has(sys)
  h ?
    | .Has(pure) => {
        k: (c.Int) -> c.Int effects { } = pure
        i32(k(c.Int(33)))
      }
    | .Nope => i32(0)
}
main: (): i32 = hot()
`,
			want: "hot: the value for the declaration of k, whose type allows effects {  }, has effects the compiler cannot know: the function value pure has no effect row",
		},
		{
			name: "argument of a literal called where it is written",
			body: `hot: (): i32 forbids { Os.Syscall } = {
  i32((fn(g: (c.Int) -> c.Int effects { }): c.Int = g(c.Int(33)))(sys))
}
main: (): i32 = hot()
`,
			want: "hot: the value for parameter g of the function literal, whose type allows effects {  }, performs Os.Syscall: sys",
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			msg := checkError(t, "entry", effectCalleePrelude+tt.body, CodeEffectRow)
			if !strings.Contains(msg, tt.want) {
				t.Fatalf("want %q in the diagnostic: %s", tt.want, msg)
			}
		})
	}
}

// Every entry of a value into a rowed type is reported at a place in the
// source. The re-run of the review found the field assignment reported
// without one ("error[OAK-E0105]: main: the value for field run of Step,
// ..."): the statement is a node the position projection had no case for.
// It is reported at the value, as a field of a record literal is.
func TestEffectRowDiagnosticsNameAPlace(t *testing.T) {
	const step = "Step: type = struct { run: (c.Int) -> c.Int effects { } }\n"
	for _, tt := range []struct{ name, body, at string }{
		{
			name: "field assignment",
			body: step + `hot: (): i32 forbids { Os.Syscall } = {
  s: Step = Step { run: pure }
  s.run = sys
  r: (c.Int) -> c.Int effects { } = s.run
  i32(r(c.Int(33)))
}
main: (): i32 = hot()
`,
			at: "6:11",
		},
		{
			name: "field of a record literal",
			body: step + `hot: (): i32 forbids { Os.Syscall } = {
  s: Step = Step { run: sys }
  r: (c.Int) -> c.Int effects { } = s.run
  i32(r(c.Int(33)))
}
main: (): i32 = hot()
`,
			at: "5:25",
		},
		{
			name: "assignment to a local",
			body: `hot: (): i32 forbids { Os.Syscall } = {
  r: (c.Int) -> c.Int effects { } = pure
  r = sys
  i32(r(c.Int(33)))
}
main: (): i32 = hot()
`,
			at: "5:3",
		},
		{
			name: "declaration of a local",
			body: `hot: (): i32 forbids { Os.Syscall } = {
  r: (c.Int) -> c.Int effects { } = sys
  i32(r(c.Int(33)))
}
main: (): i32 = hot()
`,
			at: "4:3",
		},
		{
			name: "argument",
			body: `apply: (f: (c.Int) -> c.Int effects { }, x: c.Int): c.Int = f(x)
hot: (): i32 forbids { Os.Syscall } = i32(apply(sys, c.Int(33)))
main: (): i32 = hot()
`,
			at: "4:49",
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			msg := checkError(t, "place", effectCalleePrelude+tt.body, CodeEffectRow)
			if want := "error[" + CodeEffectRow + "]: " + tt.at + ": "; !strings.Contains(msg, want) {
				t.Fatalf("want the diagnostic at %s (%q): %s", tt.at, want, msg)
			}
		})
	}
}

// A function whose own parameter is rowed is known on the condition that
// its argument fits the row, which is checked where it is called by name. A
// call through a value of its type passes an argument nothing checks, so the
// function does not enter a row as a value.
func TestEffectRowIsNotLaunderedThroughAValue(t *testing.T) {
	const apply = "apply: (f: (c.Int) -> c.Int effects { }, x: c.Int): c.Int = f(x)\n"
	for _, tt := range []struct{ name, body, want string }{
		{
			name: "local",
			body: apply + `hot: (): i32 forbids { Os.Syscall } = {
  k: ((c.Int) -> c.Int, c.Int) -> c.Int effects { } = apply
  i32(k(sys, c.Int(33)))
}
main: (): i32 = hot()
`,
			want: "apply takes the function value f under an effect row",
		},
		{
			name: "parameter",
			body: apply + `run: (k: ((c.Int) -> c.Int, c.Int) -> c.Int effects { }): c.Int forbids { Os.Syscall } = k(sys, c.Int(33))
main: (): i32 = i32(run(apply))
`,
			want: "apply takes the function value f under an effect row",
		},
		{
			name: "literal",
			body: `hot: (): i32 forbids { Os.Syscall } = {
  k: ((c.Int) -> c.Int) -> c.Int effects { } = fn(g: (c.Int) -> c.Int effects { }): c.Int = g(c.Int(33))
  i32(k(sys))
}
main: (): i32 = hot()
`,
			want: "the function literal takes the function value g under an effect row",
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			msg := effectError(t, "launder", effectCalleePrelude+tt.body, CodeEffectRow)
			if !strings.Contains(msg, tt.want) {
				t.Fatalf("want %q in the diagnostic: %s", tt.want, msg)
			}
		})
	}
	// Called by name, the argument is checked and the call is known.
	named := effectCalleePrelude + apply + `hot: (): i32 forbids { Os.Syscall } = i32(apply(pure, c.Int(33)))
main: (): i32 = hot() == i32(33) ? i32(42) | i32(1)
`
	code, abnormal := buildAndRun(t, "launder_named", named)
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}
