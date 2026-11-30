package compiler

// The entry point of an executable (docs/spec/90-backend.md §3a,
// compiler/entry_point.go): a build that links an executable reports a
// missing main, or a main its entry code cannot serve, as a coded diagnostic
// with a position before any backend runs, and a build without entry code
// accepts the same programs as before. The review that found the raw linker
// and C compiler output is docs/notes/v1-review-2026-11/diagnostics.md,
// finding 4.

import (
	"bytes"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/typechecker"
)

// entryWant is one expected entry-point diagnostic: its code, its 1-based
// position, and text its title and its advice must contain.
type entryWant struct {
	code         string
	line, column int
	title, help  string
}

// entryRejection asserts that err is the entry phase's rejection carrying
// exactly the wanted diagnostics, each one well formed and located in file.
func entryRejection(t *testing.T, err error, file string, wants ...entryWant) {
	t.Helper()
	if err == nil {
		t.Fatal("the build was accepted")
	}
	var rejection *DiagnosticError
	if !errors.As(err, &rejection) {
		t.Fatalf("expected a DiagnosticError, got %T: %v", err, err)
	}
	if rejection.Phase != "entry" {
		t.Fatalf("phase = %q, want entry: %v", rejection.Phase, err)
	}
	if len(rejection.Diagnostics) != len(wants) {
		t.Fatalf("%d diagnostics, want %d:\n%v", len(rejection.Diagnostics), len(wants), err)
	}
	for i, want := range wants {
		d := rejection.Diagnostics[i]
		if err := d.Validate(); err != nil {
			t.Fatalf("diagnostic %d is malformed: %v", i, err)
		}
		if d.Code != want.code || d.Severity != diagnostic.SeverityError || d.Category != diagnostic.CategoryCompiler {
			t.Errorf("diagnostic %d is %s (%s, %s), want error %s in the compiler category:\n%s", i, d.Code, d.Severity, d.Category, want.code, d.PlainText())
		}
		if d.File != file {
			t.Errorf("diagnostic %d names file %q, want %q", i, d.File, file)
		}
		if line, column := d.Range.Start.Line+1, d.Range.Start.Character+1; line != want.line || column != want.column {
			t.Errorf("diagnostic %d is at %d:%d, want %d:%d:\n%s", i, line, column, want.line, want.column, d.PlainText())
		}
		if !strings.Contains(d.Title, want.title) {
			t.Errorf("diagnostic %d title %q does not contain %q", i, d.Title, want.title)
		}
		// Every entry-point diagnostic says what is allowed.
		advice := ""
		for _, a := range d.Advice {
			advice += a.Message + "\n"
		}
		if advice == "" || !strings.Contains(advice, want.help) {
			t.Errorf("diagnostic %d advice %q does not contain %q", i, advice, want.help)
		}
		// The rendering a command prints carries the code and the position.
		if text := d.PlainText(); !strings.HasPrefix(text, "error["+want.code+"]: "+file+":") {
			t.Errorf("diagnostic %d renders without its code and position: %s", i, text)
		}
	}
}

// executable is the compilation `oak build` and `oak run` make of one file
// when the target's C toolchain links the result.
func executable(source string) Compilation {
	return New().WithSource("probe.oak", source).WithEntryReachable()
}

const entryRecord = "P: type = { x: i32 }\n"

func TestEntryPointRejectedBeforeTheCBackend(t *testing.T) {
	const allowed = "main returns `()` (the exit status is 0), `Bool`, or a fixed-width integer"
	for _, tc := range []struct {
		name, source string
		wants        []entryWant
	}{
		// The four programs of the review: a linker error for the first
		// three, a C compiler error for the fourth.
		{"no main", "helper: (): i32 = 1\n", []entryWant{{CodeEntryPointMissing, 1, 1, "probe.oak declares none", "main: (): i32 = 0"}}},
		{"empty file", "", []entryWant{{CodeEntryPointMissing, 1, 1, "probe.oak is empty", "main: (): i32 = 0"}}},
		{"parameter", "main: (x: i32): i32 = x\n", []entryWant{{CodeEntryPointSignature, 1, 8, "main cannot take parameters", "main: (): i32"}}},
		{"machine-sized result", "main: (): int = 0\n", []entryWant{{CodeEntryPointResult, 1, 11, "main returns int, which the C entry wrapper cannot return", allowed}}},

		{"only a comment", "// nothing yet\n", []entryWant{{CodeEntryPointMissing, 1, 1, "probe.oak declares nothing", "main: (): i32 = 0"}}},
		{"only an import", "import(std)\n", []entryWant{{CodeEntryPointMissing, 1, 1, "probe.oak declares nothing", "an object"}}},
		{"capitalized", "Main: (): i32 = 7\n", []entryWant{{CodeEntryPointMissing, 1, 1, "probe.oak declares none", "rename Main (line 1) to main"}}},
		{"a variable", "limit: i32 = 3\nmain: i32 = 7\n", []entryWant{{CodeEntryPointMissing, 2, 1, "main is a variable here", "main: (): i32 = 0"}}},
		// `main: () { }` is this variable followed by a block, which a file
		// cannot hold: TestBlockAfterAVariableSpellsTheFunction.
		{"a unit variable", "main: ()\n", []entryWant{{CodeEntryPointMissing, 1, 1, "main is a variable here", "main: (): () { ... }"}}},
		{"variadic parameter", "main: (rest: ...i32): i32 = 7\n", []entryWant{{CodeEntryPointSignature, 1, 8, "main cannot take parameters", "processnative"}}},
		{"type parameter", "main[T]: (): i32 = 7\n", []entryWant{{CodeEntryPointSignature, 1, 1, "main cannot take type parameters", "main: (): i32 = 0"}}},
		{"extern binding", "main: (): c.Int = c.extern(\"getpid\")\n", []entryWant{{CodeEntryPointSignature, 1, 1, "main is an extern binding to \"getpid\"", "a body that calls the binding"}}},
		{"parameter and result", entryRecord + "main: (p: P): P = p\n", []entryWant{
			{CodeEntryPointSignature, 2, 8, "main cannot take parameters", "main: (): i32"},
			{CodeEntryPointResult, 2, 15, "main returns P", allowed},
		}},

		{"record result", entryRecord + "main: (): P = P{ x: 1 }\n", []entryWant{{CodeEntryPointResult, 2, 11, "main returns P, which the C entry wrapper cannot return", allowed}}},
		{"string result", "main: (): string = \"hi\"\n", []entryWant{{CodeEntryPointResult, 1, 11, "main returns string", allowed}}},
		{"array result", "main: (): [2]i32 = [2]i32{ 1, 2 }\n", []entryWant{{CodeEntryPointResult, 1, 14, "main returns [2]i32", allowed}}},
		{"enumeration result", "Color: type = Red | Green\nmain: (): Color = .Green\n", []entryWant{{CodeEntryPointResult, 2, 11, "main returns Color", allowed}}},
		{"payload result", "Shape: type =\n  | Circle: i32\n  | Dot\nmain: (): Shape = .Circle(3)\n", []entryWant{{CodeEntryPointResult, 4, 11, "main returns Shape", allowed}}},
		// C's conversion of a floating value to int is undefined outside
		// int's range (docs/spec/90-backend.md §7a).
		{"f32 result", "main: (): f32 = f32(7.5)\n", []entryWant{{CodeEntryPointResult, 1, 11, "main returns f32", allowed}}},
		{"f64 result", "main: (): f64 = 7.5\n", []entryWant{{CodeEntryPointResult, 1, 11, "main returns f64", allowed}}},
		{"c.Double result", "main: (): c.Double = c.Double(7.5)\n", []entryWant{{CodeEntryPointResult, 1, 11, "main returns c.Double", allowed}}},
		{"c.Ptr result", "main: (): c.Ptr = c.null()\n", []entryWant{{CodeEntryPointResult, 1, 11, "main returns c.Ptr", allowed}}},
		// The machine-sized names are not lowered in a C signature
		// (docs/spec/20-types.md §11); what they become is road map Q4.
		{"uint result", "main: (): uint = 0\n", []entryWant{{CodeEntryPointResult, 1, 11, "main returns uint", allowed}}},
		{"ptr result", "main: (): ptr = 0\n", []entryWant{{CodeEntryPointResult, 1, 11, "main returns ptr", allowed}}},
		{"uptr result", "main: (): uptr = 0\n", []entryWant{{CodeEntryPointResult, 1, 11, "main returns uptr", allowed}}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			generated, err := executable(tc.source).EmitC().Get()
			if generated != "" {
				t.Fatalf("the C backend ran:\n%s", generated)
			}
			entryRejection(t, err, "probe.oak", tc.wants...)
		})
	}
}

// Every result the C entry wrapper returns is accepted, and the executable
// exits with it: 0 for a main without a result, the low 8 bits of an
// integer on a POSIX host.
func TestEntryPointAcceptedResults(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		status       int // -1: accepted, not run
	}{
		{"unit", "main: (): () { }\n", 0},
		{"Bool", "main: (): Bool = true\n", 1},
		{"i8", "main: (): i8 = i8(7)\n", -1},
		{"i16", "main: (): i16 = i16(7)\n", -1},
		{"i32", "main: (): i32 = 7\n", -1},
		{"i64 below zero", "main: (): i64 = i64(0) - i64(1)\n", 255},
		{"u8", "main: (): u8 = u8(7)\n", -1},
		{"u16", "main: (): u16 = u16(7)\n", -1},
		{"u32", "main: (): u32 = u32(7)\n", -1},
		{"u64", "main: (): u64 = u64(7)\n", -1},
		{"u128", "main: (): u128 = 7\n", 7},
		{"c.Int", "main: (): c.Int = c.Int(7)\n", 7},
		{"c.Size", "main: (): c.Size = c.Size(7)\n", -1},
		{"a theorem", "main: theorem () { true }\n", -1},
		{"pub", "pub main: (): i32 = 7\n", -1},
		{"fn form", "fn main() -> i32 { 7 }\n", -1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			comp := executable(tc.source)
			if _, err := comp.EmitC().Get(); err != nil {
				t.Fatalf("rejected: %v", err)
			}
			if tc.status < 0 {
				return
			}
			name := "entry_" + strings.NewReplacer(" ", "_", ".", "_").Replace(tc.name)
			if _, status, abnormal := buildAndRunFrom(t, name, comp); abnormal || status != tc.status {
				t.Fatalf("exit = (%d, abnormal=%v), want %d", status, abnormal, tc.status)
			}
		})
	}
}

// The verdict on each result type, including `never`, which no hosted
// program can construct: a main that does not return reaches no conversion.
func TestEntryPointServedResultTypes(t *testing.T) {
	primitive := func(name string) typechecker.Type { return &typechecker.PrimitiveType{Name: name} }
	for _, tc := range []struct {
		result         typechecker.Type
		wrapper, start bool
	}{
		{&typechecker.UnitType{}, true, false},
		{&typechecker.NeverType{}, true, true},
		{&typechecker.BoolType{}, true, true},
		{primitive("i8"), true, true},
		{primitive("i64"), true, true},
		{primitive("u8"), true, true},
		{primitive("u64"), true, true},
		{&typechecker.PrimitiveType{Name: "u16", Refinement: "Small"}, true, true},
		{primitive("u128"), true, false},
		{&typechecker.CType{Name: "Int"}, true, false},
		{&typechecker.CType{Name: "UInt64"}, true, false},
		{&typechecker.CType{Name: "Bool"}, true, false},
		{&typechecker.CType{Name: "Ptr"}, false, false},
		{&typechecker.CType{Name: "String"}, false, false},
		{&typechecker.CType{Name: "Float"}, false, false},
		{primitive("f32"), false, false},
		{primitive("f64"), false, false},
		{primitive("int"), false, false},
		{primitive("uint"), false, false},
		{primitive("ptr"), false, false},
		{primitive("uptr"), false, false},
		{&typechecker.StringType{}, false, false},
		{&typechecker.RecordType{}, false, false},
		{&typechecker.ADTType{Name: "Color"}, false, false},
		{&typechecker.ArrayType{Length: 2, ElementType: primitive("i32")}, false, false},
		{&typechecker.FunctionType{ReturnType: primitive("i32")}, false, false},
	} {
		for code, want := range map[entryCode]bool{entryWrapperLinked: tc.wrapper, entryWrapperCompiled: tc.wrapper, entryOakStart: tc.start} {
			if got := entryServes(code, tc.result); got != want {
				t.Errorf("entry code %d serves %s = %v, want %v", code, tc.result, got, want)
			}
		}
	}
}

// Which entry code a build carries follows from what its driver says:
// WithEntryReachable marks an executable (docs/spec/90-backend.md §3a), and
// the same marker on a freestanding target means the relocatable object its
// C toolchain writes, where the wrapper is compiled but nothing must call
// it.
func TestEntryPointCodeOfABuild(t *testing.T) {
	source := New().WithSource("probe.oak", "main: (): i32 = 0\n")
	freestanding := target.Target{OS: target.OSFreestanding, Arch: target.ArchArm64}
	wasi := target.Target{OS: target.OSWasip1, Arch: target.ArchWasm32}
	linux := target.Target{OS: target.OSLinux, Arch: target.ArchRiscv64}
	for name, tc := range map[string]struct {
		comp Compilation
		want entryCode
	}{
		"a check, emitted C, a Wasm core module":     {source, entryNone},
		"oak build, oak run, oak install":            {source.WithEntryReachable(), entryWrapperLinked},
		"the same for a foreign hosted target":       {source.WithTarget(linux).WithEntryReachable(), entryWrapperLinked},
		"a WASI command module":                      {source.WithTarget(wasi).WithEntryReachable(), entryWrapperLinked},
		"the native backend through the C link":      {source.WithNativeBodies().WithEntryReachable(), entryWrapperLinked},
		"a freestanding object through C":            {source.WithTarget(freestanding).WithEntryReachable(), entryWrapperCompiled},
		"a hosted object, a test binary":             {source.WithEntryWrapper(), entryWrapperCompiled},
		"an executable, whatever else a driver says": {source.WithEntryWrapper().WithEntryReachable(), entryWrapperLinked},
	} {
		if got := tc.comp.entryPoint(); got != tc.want {
			t.Errorf("%s: entry code %d, want %d", name, got, tc.want)
		}
	}
}

// nativeWork records whether the native backend reported anything to the
// compilation's sink: its verdicts and refusals carry the source "native".
func nativeWork(comp Compilation) (Compilation, *bool) {
	ran := new(bool)
	return comp.WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d != nil && d.Source == "native" {
			*ran = true
		}
	}), ran
}

// An executable the Oak assembler links has no C wrapper: its start code
// calls main with no argument and hands the integer result register to the
// exit call. Before the check a main with a parameter linked and ran with
// whatever the argument register held, and a main without a result exited
// with whatever the result register held (1 on darwin/arm64, where the C
// lane exits 0). The refusal comes before the native backend lowers or
// verifies anything.
func TestEntryPointOfAnOakLinkedExecutable(t *testing.T) {
	linux := target.Target{OS: target.OSLinux, Arch: target.ArchArm64}
	const allowed = "main returns `Bool` or a fixed-width integer of at most 64 bits"
	const start = "the start code of an executable linked by the Oak assembler cannot return"
	for _, tc := range []struct {
		name, source string
		want         entryWant
	}{
		{"no main", "helper: (): i32 = 1\n", entryWant{CodeEntryPointMissing, 1, 1, "probe.oak declares none", "main: (): i32 = 0"}},
		{"parameter", "main: (x: i32): i32 = x\n", entryWant{CodeEntryPointSignature, 1, 8, "main cannot take parameters", "main: (): i32"}},
		{"no result", "main: (): () { }\n", entryWant{CodeEntryPointResult, 1, 11, "main returns (), which " + start, allowed}},
		{"f64 result", "main: (): f64 = 7.5\n", entryWant{CodeEntryPointResult, 1, 11, "main returns f64, which " + start, allowed}},
		{"record result", entryRecord + "main: (): P = P{ x: 1 }\n", entryWant{CodeEntryPointResult, 2, 11, "main returns P, which " + start, allowed}},
		{"u128 result", "main: (): u128 = 7\n", entryWant{CodeEntryPointResult, 1, 11, "main returns u128, which " + start, allowed}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			comp, lowered := nativeWork(New().WithSource("probe.oak", tc.source).WithTarget(linux))
			image, err := comp.EmitExecutable().Get()
			if len(image) != 0 {
				t.Fatal("an executable was linked")
			}
			entryRejection(t, err, "probe.oak", tc.want)
			if *lowered {
				t.Fatal("the native backend ran before the entry point was checked")
			}
		})
	}
	for _, source := range []string{"main: (): i32 = 7\n", "main: (): Bool = true\n", "main: (): u8 = u8(7)\n"} {
		comp, lowered := nativeWork(New().WithSource("probe.oak", source).WithTarget(linux))
		image, err := comp.EmitExecutable().Get()
		if err != nil || !bytes.HasPrefix(image, []byte("\x7fELF")) {
			t.Fatalf("%q did not link: %v", source, err)
		}
		// The control for the refusals above: when the native backend runs,
		// the sink sees it.
		if !*lowered {
			t.Fatalf("%q linked, but the sink saw no native lowering", source)
		}
	}
}

// With --native the C toolchain still links the executable, so the C
// wrapper's rule applies, and the native backend lowers nothing for a
// program the check refuses.
func TestEntryPointBeforeNativeLowering(t *testing.T) {
	// A target with a native lane on every host.
	linux := target.Target{OS: target.OSLinux, Arch: target.ArchArm64}
	build := func(source string) (NativeOutput, bool, error) {
		comp, lowered := nativeWork(executable(source).WithTarget(linux).WithNativeBodies())
		native, err := comp.EmitNative(ObjectFormat(linux)).Get()
		return native, *lowered, err
	}
	native, lowered, err := build("helper: (): i32 = 1\n")
	if native.C != "" || len(native.Object) != 0 {
		t.Fatal("a backend ran")
	}
	entryRejection(t, err, "probe.oak", entryWant{CodeEntryPointMissing, 1, 1, "probe.oak declares none", "main: (): i32 = 0"})
	if lowered {
		t.Fatal("the native backend ran before the entry point was checked")
	}
	// The control: the same build of a program with an entry point lowers
	// natively, and the sink sees it.
	if native, lowered, err := build("main: (): i32 = 7\n"); err != nil || native.C == "" || !lowered {
		t.Fatalf("a program with an entry point: lowered=%v, %v", lowered, err)
	}
}

// A stage that links no entry code accepts a program without main, and one
// whose main only an executable would refuse, exactly as before: a check
// (`oak vet`, `oak prove`, the language server), emitted C (`--emit-c`), a
// Wasm core module (docs/spec/91-wasm.md: no start function, every function
// exported), an object of the Oak assembler's code, an object the C
// toolchain compiles for a freestanding target, and a test binary.
func TestEntryPointNotRequiredWithoutAnExecutable(t *testing.T) {
	freestanding := target.Target{OS: target.OSFreestanding, Arch: target.ArchArm64}
	for _, tc := range []struct{ name, source string }{
		{"no main", "pub twice: (x: u32): u32 = x + x\n"},
		{"main with a parameter", "main: (x: u32): u32 = x + x\n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			comp := New().WithSource("probe.oak", tc.source)
			for stage, err := range map[string]error{
				"Check":                            comp.Check().Err(),
				"EmitC":                            comp.EmitC().Err(),
				"EmitHeader":                       comp.EmitHeader().Err(),
				"EmitWasm":                         comp.EmitWasm().Err(),
				"EmitNativeObject":                 comp.WithTarget(freestanding).EmitNativeObject(asm.ELF).Err(),
				"a freestanding object through C":  comp.WithTarget(freestanding).WithEntryReachable().EmitC().Err(),
				"a hosted object or a test binary": comp.WithEntryWrapper().EmitC().Err(),
			} {
				if err != nil {
					t.Errorf("%s needs no entry point, but refused: %v", stage, err)
				}
			}
		})
	}
	// An empty file is no program for the Wasm emitter (it needs a
	// function), and an ordinary compilation for the rest.
	empty := New().WithSource("probe.oak", "")
	for stage, err := range map[string]error{
		"Check":                            empty.Check().Err(),
		"EmitC":                            empty.EmitC().Err(),
		"a hosted object or a test binary": empty.WithEntryWrapper().EmitC().Err(),
	} {
		if err != nil {
			t.Errorf("%s of an empty file refused: %v", stage, err)
		}
	}
	// An executable-only refusal does not leak into these stages either.
	for _, source := range []string{"main: (): f64 = 7.5\n", entryRecord + "main: (): P = P{ x: 1 }\n"} {
		if err := New().WithSource("probe.oak", source).Check().Err(); err != nil {
			t.Errorf("Check refused %q: %v", source, err)
		}
		if err := New().WithSource("probe.oak", source).EmitC().Err(); err != nil {
			t.Errorf("EmitC refused %q: %v", source, err)
		}
	}
}

// Where the C is compiled without being linked as the program's executable
// (an object, a test binary) main is optional, but the C backend emits the
// entry wrapper for a parameterless main all the same. Its result is held
// to the wrapper's rule, where it used to fail in the C compiler; a main
// the backend does not wrap is not judged.
func TestEntryPointWrapperCompiledWithoutAnExecutable(t *testing.T) {
	const allowed = "main returns `()` (the exit status is 0), `Bool`, or a fixed-width integer"
	freestanding := target.Target{OS: target.OSFreestanding, Arch: target.ArchArm64}
	record := entryRecord + "main: (): P = P{ x: 1 }\n"
	want := entryWant{CodeEntryPointResult, 2, 11, "main returns P, which the C entry wrapper cannot return", allowed}
	for name, comp := range map[string]Compilation{
		"a hosted object or a test binary": New().WithSource("probe.oak", record).WithEntryWrapper(),
		"a freestanding object through C":  New().WithSource("probe.oak", record).WithTarget(freestanding).WithEntryReachable(),
	} {
		generated, err := comp.EmitC().Get()
		if generated != "" {
			t.Fatalf("%s: the C backend ran", name)
		}
		t.Run(name, func(t *testing.T) { entryRejection(t, err, "probe.oak", want) })
	}
	extern := New().WithSource("probe.oak", "main: (): c.Int = c.extern(\"getpid\")\n").WithEntryWrapper()
	entryRejection(t, extern.EmitC().Err(), "probe.oak", entryWant{CodeEntryPointSignature, 1, 1, "main is an extern binding", "a body that calls the binding"})
	for _, source := range []string{
		entryRecord + "main: (p: P): P = p\n", // no wrapper: main takes a parameter
		"main[T]: (): i32 = 7\n",              // no wrapper: nothing instantiates it
		"main: (): i32 = 7\n",
	} {
		if err := New().WithSource("probe.oak", source).WithEntryWrapper().EmitC().Err(); err != nil {
			t.Errorf("%q refused: %v", source, err)
		}
	}
	// An executable build is one whatever else a driver says.
	both := New().WithSource("probe.oak", "helper: (): i32 = 1\n").WithEntryWrapper().WithEntryReachable()
	entryRejection(t, both.EmitC().Err(), "probe.oak", entryWant{CodeEntryPointMissing, 1, 1, "probe.oak declares none", "main: (): i32 = 0"})
}

// A package directory: a missing main is reported at the root package's
// first file and names the package, a function named main in a dependency
// is not the program's (its internal name is package-qualified,
// docs/spec/83-modules.md section 7), and a diagnostic at a declaration
// names the file that holds it.
func TestEntryPointOfAPackageDirectory(t *testing.T) {
	files := map[string]string{
		"oak.mod":     "module example.com/app\noak 0.1.0\n",
		"a.oak":       "package main\n\nimport(\"example.com/app/lib\")\n\nhelper: (): i32 = lib.main()\n",
		"b.oak":       "package main\n\nother: (): i32 = helper()\n",
		"lib/lib.oak": "package lib\n\npub main: (): i32 = 42\n",
	}
	root := writeModule(t, files)
	generated, err := New().WithPackageDir(root).WithEntryReachable().EmitC().Get()
	if generated != "" {
		t.Fatal("the C backend ran")
	}
	entryRejection(t, err, filepath.Join(root, "a.oak"), entryWant{CodeEntryPointMissing, 1, 1, "package example.com/app declares none", "main: (): i32 = 0"})
	if err := New().WithPackageDir(root).EmitC().Err(); err != nil {
		t.Fatalf("the package no longer builds as C: %v", err)
	}

	if err := os.WriteFile(filepath.Join(root, "b.oak"), []byte("package main\n\nmain: (code: i32): i32 = helper() + code\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	err = New().WithPackageDir(root).WithEntryReachable().EmitC().Err()
	entryRejection(t, err, filepath.Join(root, "b.oak"), entryWant{CodeEntryPointSignature, 3, 8, "main cannot take parameters", "main: (): i32"})

	if err := os.WriteFile(filepath.Join(root, "b.oak"), []byte("package main\n\nmain: (): i32 = helper()\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if status, abnormal := buildPackageAndRun(t, New().WithPackageDir(root).WithEntryReachable()); abnormal || status != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", status, abnormal)
	}
}

// A file that imports a package by path compiles as a one-file root package
// (internal/pkgargs.Compilation): the diagnostic names the file, not the
// package path the loader gives it.
func TestEntryPointOfAOneFilePackage(t *testing.T) {
	const write = "  _ = host.host_write_all(host.host_stdout(), text_literal(\"hi\\n\"))\n"
	build := func(source string) (string, error) {
		return New().WithSessionSources(t.TempDir(), map[string]string{"hello.oak": source}).WithEntryReachable().EmitC().Get()
	}
	generated, err := build("import(\"host\")\n\nsay: (): () {\n" + write + "}\n")
	if generated != "" {
		t.Fatal("the C backend ran")
	}
	entryRejection(t, err, "hello.oak", entryWant{CodeEntryPointMissing, 1, 1, "hello.oak declares none", "main: (): i32 = 0"})
	_, err = build("import(\"host\")\n\nmain: (count: i32): i32 {\n" + write + "  count\n}\n")
	entryRejection(t, err, "hello.oak", entryWant{CodeEntryPointSignature, 3, 8, "main cannot take parameters", "main: (): i32"})
	if _, err := build("import(\"host\")\n\nmain: (): () {\n" + write + "}\n"); err != nil {
		t.Fatalf("a one-file package with an entry point: %v", err)
	}
}

// The check sees the tree a driver's syntax rewrite produced, as the
// prover's compiled witness needs: it replaces the program's main by its
// own driver (prove/witness.go).
func TestEntryPointAfterSyntaxRewrites(t *testing.T) {
	driver, err := New().WithSource("driver.oak", "main: (): i32 = 0\n").Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	witnessed := executable("main: (argc: i32): i32 = argc\nhelper: (): i32 = 1\n").WithSyntaxRewrite(func(tree *SyntaxTree) error {
		kept := tree.Root.Statements[:0]
		for _, statement := range tree.Root.Statements {
			if fn, ok := statement.(*ast.FunctionStatement); !ok || fn.Name.Value != "main" {
				kept = append(kept, statement)
			}
		}
		tree.Root.Statements = append(kept, driver.Root.Statements...)
		return nil
	})
	if err := witnessed.EmitC().Err(); err != nil {
		t.Fatalf("the rewritten program has an entry point, but: %v", err)
	}
}

// Each entry-point code has one declaration and one meaning: no other
// constant of the packages that declare diagnostics carries its value.
func TestEntryPointCodesAreNotReused(t *testing.T) {
	declared := map[string][]string{}
	for _, declaration := range stableDiagnosticDeclarations(t) {
		declared[declaration.Code] = append(declared[declaration.Code], declaration.Name+" in "+declaration.Path)
	}
	for code, name := range map[string]string{
		CodeEntryPointMissing:   "CodeEntryPointMissing",
		CodeEntryPointSignature: "CodeEntryPointSignature",
		CodeEntryPointResult:    "CodeEntryPointResult",
	} {
		if owners := declared[code]; len(owners) != 1 || !strings.HasPrefix(owners[0], name+" in ") {
			t.Errorf("%s is declared by %v, want %s alone", code, owners, name)
		}
	}
}
