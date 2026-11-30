package compiler

import (
	"errors"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/semir"
)

// The effect vocabulary (docs/spec/60-effects-allocation.md section 2c): a
// forbids clause and an effect row name declared effects only. The review
// found a misspelled name accepted, so the clause checked nothing
// (diagnostics finding 15, effects-discipline-memory F5).

// undeclaredEffects compiles a program that must be rejected in the effects
// phase and returns its OAK-E0106 diagnostics.
func undeclaredEffects(t *testing.T, comp Compilation) []*diagnostic.Diagnostic {
	t.Helper()
	_, err := comp.EmitC().Get()
	if err == nil {
		t.Fatalf("compiled; want %s", CodeEffectUndeclared)
	}
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) {
		t.Fatalf("want a DiagnosticError, got %T: %v", err, err)
	}
	if rejected.Phase != "effects" {
		t.Fatalf("phase = %q, want effects: %v", rejected.Phase, err)
	}
	var undeclared []*diagnostic.Diagnostic
	for _, d := range rejected.Diagnostics {
		if d.Code == CodeEffectUndeclared {
			undeclared = append(undeclared, d)
		}
	}
	return undeclared
}

// The reproduction of diagnostics finding 15: `Host.Wirte` for `Host.Write`
// in a function that writes to the host. One diagnostic, at the name, that
// names the effect that was meant.
func TestUndeclaredEffectNameIsAnErrorAtTheName(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": "module example.com/typo\noak 0.1.0\n",
		"main.oak": `package main

import("host")

log: (): () = {
  _ = host.host_write_all(host.host_stdout(), text_literal("x\n"))
}

step: (n: u32): u32 forbids { Host.Wirte } = {
  log()
  n + 1
}

main: (): i32 = step(u32(1)) == u32(2) ? 0 | 1
`,
	})
	found := undeclaredEffects(t, New().WithPackageDir(root))
	if len(found) != 1 {
		t.Fatalf("want one %s, got %d: %v", CodeEffectUndeclared, len(found), found)
	}
	d := found[0]
	// `step: (n: u32): u32 forbids { Host.Wirte }` is line 9; the name
	// starts at column 31.
	if line, column := d.Range.Start.Line+1, d.Range.Start.Character+1; line != 9 || column != 31 {
		t.Fatalf("reported at %d:%d, want 9:31 (the name): %s", line, column, d.PlainText())
	}
	if filepath.Base(d.File) != "main.oak" {
		t.Fatalf("file = %q, want main.oak", d.File)
	}
	for _, want := range []string{"step forbids Host.Wirte", "not a declared effect", "did you mean Host.Write?"} {
		if !strings.Contains(d.Message, want) {
			t.Fatalf("message lacks %q: %s", want, d.Message)
		}
	}
	// Spelled correctly, the clause is checked and names the writer.
	fixed := writeModule(t, map[string]string{
		"oak.mod": "module example.com/typo\noak 0.1.0\n",
		"main.oak": `package main

import("host")

log: (): () = {
  _ = host.host_write_all(host.host_stdout(), text_literal("x\n"))
}

step: (n: u32): u32 forbids { Host.Write } = {
  log()
  n + 1
}

main: (): i32 = step(u32(1)) == u32(2) ? 0 | 1
`,
	})
	_, err := New().WithPackageDir(fixed).EmitC().Get()
	if err == nil || !strings.Contains(err.Error(), CodeEffectForbidden) || !strings.Contains(err.Error(), "host_write_all") {
		t.Fatalf("the corrected clause must be enforced with %s, got %v", CodeEffectForbidden, err)
	}
}

// Every place a name is used: a forbids clause on a function, a method, an
// extern and a generic function nothing instantiates, and an effect row on
// a parameter, a record field and a local.
func TestUndeclaredEffectNamePositions(t *testing.T) {
	const sys = `sys: (ch: c.Int): c.Int effects { Os.Syscall } = c.extern("putchar")` + "\n"
	for _, tt := range []struct {
		name, src    string
		line, column int
		want         string
	}{
		{
			name:   "function",
			src:    sys + "hot: (): i32 forbids { Os.Sycall } = i32(sys(c.Int(33)))\nmain: (): i32 = hot()\n",
			line:   2,
			column: 24,
			want:   "hot forbids Os.Sycall, which is not a declared effect; did you mean Os.Syscall?",
		},
		{
			name: "method",
			src: sys + "Dev: type = Uart | Null\n" +
				"fn (d: Dev) emit(ch: c.Int): c.Int forbids { Os.Sycall } = sys(ch)\n" +
				"main: (): i32 {\n  d: Dev = Dev.Uart\n  i32(d.emit(c.Int(33)))\n}\n",
			line:   3,
			column: 46,
			want:   "Dev::emit forbids Os.Sycall, which is not a declared effect; did you mean Os.Syscall?",
		},
		{
			name:   "extern",
			src:    `sys: (ch: c.Int): c.Int effects { Os.Syscall } forbids { Thread.Blok } = c.extern("putchar")` + "\nmain: (): i32 = i32(sys(c.Int(33)))\n",
			line:   1,
			column: 58,
			want:   "sys forbids Thread.Blok, which is not a declared effect; did you mean Thread.Block?",
		},
		{
			name:   "generic function never instantiated",
			src:    "never[T]: (x: T): T forbids { Os.Sycall } = x\nmain: (): i32 = i32(0)\n",
			line:   1,
			column: 31,
			want:   "never forbids Os.Sycall, which is not a declared effect; did you mean Os.Syscall?",
		},
		{
			name: "letter case",
			src:  sys + "hot: (): i32 forbids { os.syscall } = i32(sys(c.Int(33)))\nmain: (): i32 = hot()\n",
			line: 2, column: 24,
			want: "hot forbids os.syscall, which is not a declared effect; did you mean Os.Syscall?",
		},
		{
			name: "row on a parameter",
			src: "inc: (x: u32): u32 = x + u32(1)\n" +
				"launch: (step: (u32) -> u32 effects { Host.Raed }, x: u32): u32 = step(x)\n" +
				"main: (): i32 = launch(inc, u32(41)) == u32(42) ? i32(0) | i32(1)\n",
			line:   2,
			column: 39,
			want:   "the effect row of a function type names Host.Raed, which is not a declared effect; did you mean Host.Read?",
		},
		{
			name: "row on a record field",
			src: "Step: type = struct { run: (u32) -> u32 effects { Memory.Alocate } }\n" +
				"inc: (x: u32): u32 = x + u32(1)\n" +
				"main: (): i32 {\n  s: Step = Step { run: inc }\n  i32(0)\n}\n",
			line:   1,
			column: 51,
			want:   "the effect row of a function type names Memory.Alocate, which is not a declared effect; did you mean Memory.Allocate?",
		},
		{
			name: "row on a local",
			src: "inc: (x: u32): u32 = x + u32(1)\n" +
				"main: (): i32 {\n  f: (u32) -> u32 effects { Thread.Blcok } = inc\n  f(u32(41)) == u32(42) ? i32(0) | i32(1)\n}\n",
			line:   3,
			column: 29,
			want:   "the effect row of a function type names Thread.Blcok, which is not a declared effect; did you mean Thread.Block?",
		},
		{
			name: "nothing near",
			src:  "hot: (): i32 forbids { Network.Send } = i32(0)\nmain: (): i32 = hot()\n",
			line: 1, column: 24,
			want: "hot forbids Network.Send, which is not a declared effect",
		},
	} {
		t.Run(tt.name, func(t *testing.T) {
			found := undeclaredEffects(t, New().WithSource("names.oak", tt.src))
			if len(found) != 1 {
				t.Fatalf("want one %s, got %d: %v", CodeEffectUndeclared, len(found), found)
			}
			d := found[0]
			if line, column := d.Range.Start.Line+1, d.Range.Start.Character+1; line != tt.line || column != tt.column {
				t.Fatalf("reported at %d:%d, want %d:%d: %s", line, column, tt.line, tt.column, d.PlainText())
			}
			if d.Message != tt.want {
				t.Fatalf("message:\n got %s\nwant %s", d.Message, tt.want)
			}
		})
	}
	// Each misspelled name is one diagnostic; a declared name beside it is
	// none.
	two := "hot: (x: u32): u32 forbids { Memory.Allocate, Thraed.Block, Os.Sycall } = x\nmain: (): i32 = i32_bits_u32(hot(u32(0)))\n"
	if found := undeclaredEffects(t, New().WithSource("two.oak", two)); len(found) != 2 {
		t.Fatalf("want two %s, got %d: %v", CodeEffectUndeclared, len(found), found)
	}
}

// An asm-backed declaration is checked like any other.
func TestUndeclaredEffectNameOnAnAsmDeclaration(t *testing.T) {
	requireArm64Host(t)
	comp := New().WithSource("asmnames.oak", `
add_asm: (left, right: u32): u32 effects { } forbids { Os.Sycall }

main: (): i32 {
  assert(add_asm(u32(40), u32(2)) == u32(42))
  42
}
`).WithAsmUnit("add.arm64.oakasm", `
add_asm: (left, right: u32) -> u32 = {
  bind w0 = left
  bind w1 = right
  add w0, w0, w1
  ret
}
`)
	found := undeclaredEffects(t, comp)
	if len(found) != 1 || !strings.Contains(found[0].Message, "add_asm forbids Os.Sycall") || !strings.Contains(found[0].Message, "did you mean Os.Syscall?") {
		t.Fatalf("want one %s on add_asm naming Os.Syscall, got %v", CodeEffectUndeclared, found)
	}
	if line, column := found[0].Range.Start.Line+1, found[0].Range.Start.Character+1; line != 2 || column != 56 {
		t.Fatalf("reported at %d:%d, want 2:56", line, column)
	}
}

// An effects clause declares the names it lists, on a function with a body,
// a method, an extern and a generic function, so a class of the program's
// own is forbidden like a well-known one.
func TestEffectsClauseDeclaresAnEffect(t *testing.T) {
	for name, src := range map[string]string{
		"extern": `launch: (kernel: c.UInt32): () effects { Device.Launch } = c.extern("ml_launch")
readback: (slot: c.UInt32): c.UInt32 effects { Device.Readback } = c.extern("ml_readback")
replay: (n: u32): () forbids { Device.Readback } = launch(c.UInt32(n))
main: (): i32 = i32(0)
`,
		"function with a body": `uart_put: (b: u8): () effects { Mmio.Uart } = { }
isr: (): () forbids { Mmio.Uart } = { }
main: (): i32 = i32(0)
`,
		"method": `Dev: type = Uart | Null
fn (d: Dev) put(b: u8): () effects { Mmio.Uart } = { }
isr: (): () forbids { Mmio.Uart } = { }
main: (): i32 = i32(0)
`,
		"generic function": `gput[T]: (x: T): T effects { Mmio.Uart } = x
isr: (): () forbids { Mmio.Uart } = { }
main: (): i32 = i32(0)
`,
		"row": `uart_put: (b: u8): () effects { Mmio.Uart } = { }
each: (f: (u8) -> () effects { Mmio.Uart }, b: u8): () = f(b)
main: (): i32 {
  each(uart_put, u8(1))
  i32(0)
}
`,
	} {
		t.Run(name, func(t *testing.T) {
			if _, err := New().WithSource("declared.oak", src).EmitC().Get(); err != nil {
				t.Fatalf("a name an effects clause declares must be usable: %v", err)
			}
		})
	}
}

// The declarations of a build are those of its packages: an effect of a
// package the program does not import is undeclared, and importing the
// package declares it.
func TestEffectOfAPackageThatIsNotImported(t *testing.T) {
	const manifest = "module example.com/v\noak 0.1.0\n"
	const lib = `package lib

emit_raw: (ch: c.Int): c.Int effects { Lib.Emit } = c.extern("putchar")
pub emit: (ch: c.Int): c.Int = emit_raw(ch)
pub quiet: (ch: c.Int): c.Int = ch
`
	missing := writeModule(t, map[string]string{
		"oak.mod":     manifest,
		"lib/lib.oak": lib,
		"main.oak":    "package main\nhot: (): i32 forbids { Lib.Emit } = i32(33)\nmain: (): i32 = hot()\n",
	})
	found := undeclaredEffects(t, New().WithPackageDir(missing))
	if len(found) != 1 || !strings.Contains(found[0].Message, "hot forbids Lib.Emit, which is not a declared effect") {
		t.Fatalf("want one %s for Lib.Emit, got %v", CodeEffectUndeclared, found)
	}
	imported := writeModule(t, map[string]string{
		"oak.mod":     manifest,
		"lib/lib.oak": lib,
		"main.oak":    "package main\nimport(\"example.com/v/lib\")\nhot: (): i32 forbids { Lib.Emit } = i32(lib.quiet(c.Int(33)))\nmain: (): i32 = hot()\n",
	})
	if _, err := New().WithPackageDir(imported).EmitC().Get(); err != nil {
		t.Fatalf("the importing program declares Lib.Emit through lib: %v", err)
	}
	reaching := writeModule(t, map[string]string{
		"oak.mod":     manifest,
		"lib/lib.oak": lib,
		"main.oak":    "package main\nimport(\"example.com/v/lib\")\nhot: (): i32 forbids { Lib.Emit } = i32(lib.emit(c.Int(33)))\nmain: (): i32 = hot()\n",
	})
	if _, err := New().WithPackageDir(reaching).EmitC().Get(); err == nil || !strings.Contains(err.Error(), CodeEffectForbidden) {
		t.Fatalf("the declared effect must be enforced with %s, got %v", CodeEffectForbidden, err)
	}
}

// The well-known classes are declared in every build, so a core that
// imports no native edge of the standard library still forbids them
// (docs/notes/host-capabilities-2026-11.md).
func TestWellKnownEffectsAreDeclaredInEveryBuild(t *testing.T) {
	src := "hot: (x: u32): u32 forbids { " + strings.Join(wellKnownEffects, ", ") + " } = x + u32(1)\n" +
		"main: (): i32 = hot(u32(1)) == u32(2) ? i32(0) | i32(1)\n"
	if _, err := New().WithSource("wellknown.oak", src).EmitC().Get(); err != nil {
		t.Fatalf("well-known effects need no declaration: %v", err)
	}
}

// The well-known list holds the standard library's vocabulary: every effect
// a library source names is on it, and every entry the language does not
// define is declared by a library source. A new class in the library is
// added to libraryEffects and to its table in section 2c.
func TestWellKnownEffectsCoverTheStandardLibrary(t *testing.T) {
	wellKnown := map[string]bool{}
	for _, name := range wellKnownEffects {
		if wellKnown[name] {
			t.Errorf("%s is listed twice", name)
		}
		wellKnown[name] = true
	}
	if !sort.StringsAreSorted(wellKnownEffects) {
		t.Errorf("wellKnownEffects is not sorted: %v", wellKnownEffects)
	}
	declared := map[string]string{}
	sources := 0
	err := filepath.WalkDir(filepath.Join("..", "stdlib"), func(path string, entry fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if entry.IsDir() || !strings.HasSuffix(path, ".oak") {
			return nil
		}
		text, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		tree, err := New().WithSource(filepath.ToSlash(path), string(text)).Parse().Get()
		if err != nil {
			t.Errorf("%s: %v", path, err)
			return nil
		}
		sources++
		walkNodes(tree.Root, func(n ast.Node) {
			var used []*ast.EffectName
			switch v := n.(type) {
			case *ast.FunctionStatement:
				for _, e := range v.Effects {
					if _, seen := declared[effectKey(e)]; !seen {
						declared[effectKey(e)] = path
					}
				}
				used = append(append(used, v.Effects...), v.Forbids...)
			case *ast.FunctionTypeExpression:
				used = v.Effects
			}
			for _, e := range used {
				if !wellKnown[effectKey(e)] {
					t.Errorf("%s:%d: the standard library names %s, which is not in wellKnownEffects", path, e.Token.Line, effectKey(e))
				}
			}
		})
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	if sources == 0 {
		t.Fatal("no standard library sources found")
	}
	// A class is declared in every build because the language defines it
	// (semir.EffectClasses) or because a standard library source declares
	// it. The second kind is listed by hand, so it is held to the sources.
	language := map[string]bool{}
	for _, class := range semir.EffectClasses() {
		language[class.String()] = true
	}
	for _, name := range wellKnownEffects {
		if _, inLibrary := declared[name]; !inLibrary && !language[name] {
			t.Errorf("%s is well-known, but the language does not define it and no standard library source declares it", name)
		}
	}
	for _, name := range libraryEffects {
		if _, inLibrary := declared[name]; !inLibrary {
			t.Errorf("%s is listed as a library class, but no standard library source declares it", name)
		}
	}
}

func TestNearestEffectName(t *testing.T) {
	declared := []string{"Device.Launch", "Host.Read", "Host.Write", "Memory.Allocate", "Os.Syscall", "Thread.Block"}
	for name, want := range map[string]string{
		"Host.Wirte":      "Host.Write",      // one transposition
		"Os.Sycall":       "Os.Syscall",      // one deletion
		"os.syscall":      "Os.Syscall",      // letter case alone
		"MEMORY.ALLOCATE": "Memory.Allocate", // letter case alone, at any distance
		"Memory.Alocat":   "Memory.Allocate", // two edits
		"Host.Reed":       "Host.Read",       // one substitution; Host.Write is farther
		"Thread.Lock":     "Thread.Block",    // one insertion
		"Memory.Alloc":    "",                // three edits
		"Network.Send":    "",
		"Device.Readback": "",
		"Host.Write":      "", // declared: nothing to suggest
	} {
		if got := nearestEffectName(name, declared); got != want {
			t.Errorf("nearestEffectName(%q) = %q, want %q", name, got, want)
		}
	}
	// A short name tolerates one edit, and a tie goes to the first name in
	// sorted order.
	short := []string{"A.B", "A.C", "Ab.C"}
	for name, want := range map[string]string{"A.D": "A.B", "B.C": "A.C", "X.Y": ""} {
		if got := nearestEffectName(name, short); got != want {
			t.Errorf("nearestEffectName(%q) = %q, want %q", name, got, want)
		}
	}
}
