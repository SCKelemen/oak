package compiler

import (
	"errors"
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/typechecker"
)

// The names of the compiler's builtins as declarations
// (docs/spec/83-modules.md section 3.4; review c-backend finding 11). A
// builtin's name is not reserved: a declaration of the package comes before
// a builtin, so a function declared under one is the function a call of
// that name means in its package. The review found such a function
// accepted and every call to it typed as the builtin.

// builtinNameFamilies names every family of builtin a call is recognized
// by, with the whole of the small ones and several of each generated one.
var builtinNameFamilies = []struct {
	family string
	names  []string
}{
	{"fixed names", []string{
		"len", "view", "span", "subslice", "view_as", "span_as", "str_bytes", "str_from_utf8",
		"is_valid_utf8", "assert", "assert_eq", "assert_ne", "static_assert", "volatile_zero",
		"address_of", "test_launch", "lane", "barrier", "simd_shuffle_xor",
	}},
	// Named with a type argument (`size_of[T]()`): a plain call of the name
	// was always the program's function, and stays one.
	{"layout queries", []string{"size_of", "align_of", "offset_of"}},
	{"conversions", []string{"u8_trunc_u32", "u8_checked_u32", "u8_saturating_u32", "u32_bits_f32", "i64_bits_u64", "u16_trunc_u64"}},
	{"checked arithmetic", []string{"u32_checked_add", "u32_saturating_add", "u32_trapping_add", "i64_saturating_mul", "u8_checked_sub"}},
	{"atomics", []string{
		"atomic_load_relaxed", "atomic_load_seq_cst", "atomic_store_release", "atomic_fetch_add_relaxed",
		"atomic_exchange_acq_rel", "atomic_compare_exchange_relaxed_relaxed",
	}},
	{"float intrinsics", []string{
		"fma", "sqrt", "abs", "copysign", "floor", "ceil", "trunc", "round", "round_even", "min", "max",
		"min_num", "max_num", "is_nan", "is_finite", "is_infinite", "is_normal", "total_order",
	}},
}

func builtinNames(t *testing.T) []string {
	t.Helper()
	var names []string
	for _, family := range builtinNameFamilies {
		for _, name := range family.names {
			if !typechecker.CallBuiltinName(name) && !typechecker.FloatIntrinsicName(name) && family.family != "layout queries" {
				t.Fatalf("%s (%s) is not the name of a builtin: the sweep would test nothing", name, family.family)
			}
			names = append(names, name)
		}
	}
	return names
}

// namePrograms writes, for each position a name can be declared in, a
// program that declares every given name there and uses each declaration.
// main returns 42 when every use gave the value its declaration says.
var namePrograms = []struct {
	position string
	// only names the one lane that runs the program, where the other
	// cannot: the interpreter has no body for an extern binding, and the
	// C backend initializes no global with a function
	// (OAK-T0501, docs/spec/90-backend.md section 8a). Empty: both.
	only    string
	program func(names []string) string
}{
	{"function", "", func(names []string) string {
		// The functions take two u32, which no builtin of these names does
		// and return a value none of them would.
		var b strings.Builder
		for i, name := range names {
			fmt.Fprintf(&b, "%s: (a: u32, b: u32): u32 = a + b + u32(%d)\n\n", name, i+1)
		}
		return b.String() + nameMain(names, func(i int, name string) (string, int) {
			return name + "(u32(20), u32(21))", 42 + i
		})
	}},
	{"extern binding", "c", func(names []string) string {
		// An extern binding is a function of the package like any other;
		// each binds the C library's abs, which is not the float intrinsic.
		var b strings.Builder
		for _, name := range names {
			fmt.Fprintf(&b, "%s: (x: c.Int): c.Int = c.extern(\"abs\")\n\n", name)
		}
		return b.String() + nameMain(names, func(i int, name string) (string, int) {
			return "u32_bits_i32(i32(" + name + "(c.Int(i32(0) - i32(41)))))", 41
		})
	}},
	{"function-typed parameter", "", func(names []string) string {
		var b strings.Builder
		b.WriteString("inc: (x: u32): u32 = x + u32(1)\n\n")
		for i, name := range names {
			fmt.Fprintf(&b, "c%d: (%s: (u32) -> u32, x: u32): u32 = %s(x) + u32(1)\n\n", i, name, name)
		}
		return b.String() + nameMain(names, func(i int, name string) (string, int) {
			return fmt.Sprintf("c%d(inc, u32(40))", i), 42
		})
	}},
	{"function-typed local", "", func(names []string) string {
		var b strings.Builder
		b.WriteString("inc: (x: u32): u32 = x + u32(1)\n\n")
		for i, name := range names {
			fmt.Fprintf(&b, "k%d: (x: u32): u32 {\n  %s: (u32) -> u32 = inc\n  %s(x) + u32(1)\n}\n\n", i, name, name)
		}
		return b.String() + nameMain(names, func(i int, name string) (string, int) {
			return fmt.Sprintf("k%d(u32(40))", i), 42
		})
	}},
	{"function-typed top-level binding", "interpreter", func(names []string) string {
		var b strings.Builder
		b.WriteString("inc: (x: u32): u32 = x + u32(1)\n\n")
		for _, name := range names {
			fmt.Fprintf(&b, "%s: (u32) -> u32 = inc\n\n", name)
		}
		return b.String() + nameMain(names, func(i int, name string) (string, int) {
			return name + "(u32(41))", 42
		})
	}},
	{"local", "", func(names []string) string {
		var b strings.Builder
		for i, name := range names {
			fmt.Fprintf(&b, "l%d: (): u32 {\n  %s: u32 = u32(41)\n  %s + u32(1)\n}\n\n", i, name, name)
		}
		return b.String() + nameMain(names, func(i int, name string) (string, int) {
			return fmt.Sprintf("l%d()", i), 42
		})
	}},
	{"parameter", "", func(names []string) string {
		var b strings.Builder
		for i, name := range names {
			fmt.Fprintf(&b, "p%d: (%s: u32): u32 = %s + u32(1)\n\n", i, name, name)
		}
		return b.String() + nameMain(names, func(i int, name string) (string, int) {
			return fmt.Sprintf("p%d(u32(41))", i), 42
		})
	}},
	{"top-level binding", "", func(names []string) string {
		var b strings.Builder
		for _, name := range names {
			fmt.Fprintf(&b, "%s: u32 = 42\n\n", name)
		}
		return b.String() + nameMain(names, func(i int, name string) (string, int) {
			return name, 42
		})
	}},
	{"field", "", func(names []string) string {
		var fields, values []string
		for i, name := range names {
			fields = append(fields, name+": u32")
			values = append(values, fmt.Sprintf("%s: %d", name, i+1))
		}
		head := "Fields: type = struct { " + strings.Join(fields, ", ") + " }\n\n" +
			"fields: (): Fields = Fields { " + strings.Join(values, ", ") + " }\n\n"
		return head + nameMain(names, func(i int, name string) (string, int) {
			return "fields()." + name, i + 1
		})
	}},
	{"type", "", func(names []string) string {
		var b strings.Builder
		for i, name := range names {
			fmt.Fprintf(&b, "%s: type = struct { v: u32 }\n\nt%d: (): u32 {\n  r: %s = %s { v: 42 }\n  r.v\n}\n\n", name, i, name, name)
		}
		return b.String() + nameMain(names, func(i int, name string) (string, int) {
			return fmt.Sprintf("t%d()", i), 42
		})
	}},
}

// nameMain is the main of a sweep program: it counts the uses that did not
// give the wanted value, without a builtin the program may have declared.
func nameMain(names []string, use func(i int, name string) (expression string, want int)) string {
	var b strings.Builder
	b.WriteString("differs: (got: u32, want: u32): u32 = got == want ? u32(0) | u32(1)\n\nmain: (): i32 {\n  bad: u32 = 0\n")
	for i, name := range names {
		expression, want := use(i, name)
		fmt.Fprintf(&b, "  bad = bad + differs(%s, u32(%d))\n", expression, want)
	}
	b.WriteString("  bad == u32(0) ? 42 | 1\n}\n")
	return b.String()
}

// Every builtin name, declared in every position: the declaration is
// accepted and it is what its uses mean, in the checker, in the
// interpreter, in the emitted C and, for functions, in the native lane.
func TestBuiltinNamesAsDeclarations(t *testing.T) {
	names := builtinNames(t)
	for _, position := range namePrograms {
		t.Run(position.position, func(t *testing.T) {
			var accepted []string
			for _, name := range names {
				comp := New().WithSource("names.oak", position.program([]string{name}))
				if _, err := comp.Check().Get(); err != nil {
					t.Errorf("%s as a %s is rejected:\n%v", name, position.position, err)
					continue
				}
				if position.only != "c" {
					if got := interpretCompilation(t, comp); got != 42 {
						t.Errorf("%s as a %s: the interpreter's main() = %d, want 42", name, position.position, got)
						continue
					}
				}
				accepted = append(accepted, name)
			}
			if len(accepted) == 0 || position.only == "interpreter" {
				return
			}
			// One program with every name, through the C compiler.
			source := position.program(accepted)
			code, abnormal := buildAndRun(t, "names", source)
			if abnormal || code != 42 {
				t.Fatalf("the C lane: exit = (%d, abnormal=%v), want 42\n%s", code, abnormal, source)
			}
			if position.position != "function" || !hostAsmArch(target.Host()) {
				return
			}
			_, code, abnormal = buildAndRunFrom(t, "names_native", New().WithSource("names.oak", source).WithNativeBodies().WithNativeAsm())
			if abnormal || code != 42 {
				t.Fatalf("the native lane: exit = (%d, abnormal=%v), want 42", code, abnormal)
			}
		})
	}
}

// The same in a package build: the root package and a library both declare
// functions under builtin names, the root calls its own unqualified and the
// library's qualified, and the library, built as the root, is the same
// program it is when imported.
func TestBuiltinNamesInPackages(t *testing.T) {
	names := builtinNames(t)
	var library, root strings.Builder
	library.WriteString("package lib\n\n")
	root.WriteString("package main\n\nimport(\"example.com/names/lib\")\n\n")
	for i, name := range names {
		fmt.Fprintf(&library, "pub %s: (a: u32, b: u32): u32 = a + b + u32(%d)\n\n", name, i+1)
		fmt.Fprintf(&root, "%s: (a: u32): u32 = a + u32(%d)\n\n", name, i+2)
	}
	// The library calls its own functions unqualified.
	library.WriteString("differs: (got: u32, want: u32): u32 = got == want ? u32(0) | u32(1)\n\npub self_check: (): u32 {\n  bad: u32 = 0\n")
	for i, name := range names {
		fmt.Fprintf(&library, "  bad = bad + differs(%s(u32(20), u32(21)), u32(%d))\n", name, 42+i)
	}
	library.WriteString("  bad\n}\n")
	root.WriteString("differs: (got: u32, want: u32): u32 = got == want ? u32(0) | u32(1)\n\nmain: (): i32 {\n  bad: u32 = lib.self_check()\n")
	for i, name := range names {
		fmt.Fprintf(&root, "  bad = bad + differs(lib.%s(u32(20), u32(21)), u32(%d))\n", name, 42+i)
		fmt.Fprintf(&root, "  bad = bad + differs(%s(u32(40)), u32(%d))\n", name, 42+i)
	}
	root.WriteString("  bad == u32(0) ? 42 | 1\n}\n")
	module := writeModule(t, map[string]string{
		"oak.mod":     "module example.com/names\noak 0.1.0\n",
		"main.oak":    root.String(),
		"lib/lib.oak": library.String(),
	})
	if got := interpretModule(t, module); got != 42 {
		t.Fatalf("the interpreter's main() = %d, want 42", got)
	}
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(module))
	if abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
	// The library as the root of its own build: `oak vet ./lib`, `oak test`.
	if _, err := New().WithPackageDir(filepath.Join(module, "lib")).Check().Get(); err != nil {
		t.Fatalf("the library checks when imported and not when it is the root:\n%v", err)
	}
	// Its public surface names the functions as the package does.
	snapshot, err := New().WithPackageName("example.com/names/lib").WithPackageDir(filepath.Join(module, "lib")).APISnapshot("0.0.0").Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range names {
		if _, listed := snapshot.Exports[name]; !listed {
			t.Errorf("the API snapshot does not list %s: %v", name, snapshot.Exports)
		}
	}
	for name := range snapshot.Exports {
		if strings.HasPrefix(name, "0") {
			t.Errorf("the API snapshot lists the internal spelling %s", name)
		}
	}
}

// A binding that holds no function is not called, so it does not take a
// builtin's call (docs/spec/83-modules.md section 3.4): the binding and
// the builtin are both usable where the binding is in scope.
func TestValueBindingKeepsBuiltinCall(t *testing.T) {
	for _, tc := range []struct{ name, source string }{
		{"local", "main: (): i32 {\n  a: [3]u8 = [3]u8{ 1, 2, 3 }\n  len: u32 = len(view(&a))\n  n: u32 = len(view(&a)) + len\n  i32_bits_u32(n + u32(36))\n}\n"},
		{"parameter", "f: (len: u32, v: []u8): u32 = len + len(v)\n\nmain: (): i32 {\n  a: [3]u8 = [3]u8{ 1, 2, 3 }\n  i32_bits_u32(f(u32(39), view(&a)))\n}\n"},
		{"top-level binding", "len: u32 = 3\n\nmain: (): i32 {\n  a: [3]u8 = [3]u8{ 1, 2, 3 }\n  n: u32 = len(view(&a)) + len\n  i32_bits_u32(n + u32(36))\n}\n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if got := interpretCompilation(t, New().WithSource("value.oak", tc.source)); got != 42 {
				t.Fatalf("the interpreter's main() = %d, want 42", got)
			}
			code, abnormal := buildAndRun(t, "value", tc.source)
			if abnormal || code != 42 {
				t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
			}
		})
	}
}

// A call with the builtin's arguments, where the package declares a
// function of the name, is a wrong call of that function, and the
// diagnostic names it as the program does.
func TestBuiltinNamedFunctionDiagnostics(t *testing.T) {
	source := "assert: (a: u32, b: u32): u32 = a + b\n\nmain: (): i32 {\n  x: u32 = assert(u32(1) == u32(1))\n  42\n}\n"
	_, err := New().WithSource("wrong.oak", source).Check().Get()
	if err == nil {
		t.Fatal("a call with one Bool argument of a function that takes two u32 is accepted")
	}
	if strings.Contains(err.Error(), "assert expects exactly one Bool argument") {
		t.Fatalf("the call is still typed as the builtin:\n%v", err)
	}
	if !strings.Contains(err.Error(), string(typechecker.CodeArgumentCount)) {
		t.Fatalf("want %s for the wrong call of the function, got:\n%v", typechecker.CodeArgumentCount, err)
	}
	if strings.Contains(err.Error(), "0fn_") {
		t.Fatalf("the diagnostic shows the internal spelling:\n%v", err)
	}
	// A second declaration of the name is a redeclaration of `assert`.
	_, err = New().WithSource("twice.oak", "assert: (a: u32): u32 = a\n\nmain: (): i32 {\n  assert: u32 = 1\n  42\n}\n").Check().Get()
	if err == nil || !strings.Contains(err.Error(), "assert") || strings.Contains(err.Error(), "0fn_") {
		t.Fatalf("want a diagnostic about `assert` for the local that repeats the function's name, got:\n%v", err)
	}
}

// The name of a primitive type is a type in scope in every package, and
// its constructor is a call of that name: a function may not take it. The
// declaration is the error.
func TestFunctionNamedLikePrimitiveTypeIsRejected(t *testing.T) {
	for _, name := range []string{"u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "int", "uint", "ptr", "uptr", "byte", "rune", "f32", "f64", "f16", "bf16", "f8e4m3", "f8e5m2", "string"} {
		t.Run(name, func(t *testing.T) {
			if !typechecker.ConstructorTypeName(name) {
				t.Fatalf("%s is not a constructor name", name)
			}
			source := "helper: (x: i64): i64 = x\n\n" + name + ": (a: i64, b: i64): i64 = a + b\n\nmain: (): i32 = 42\n"
			_, err := New().WithSource("primitive.oak", source).Check().Get()
			declaration := requireCodedDiagnostic(t, err, typechecker.CodeRedeclared)
			if declaration.Range.Start.Line != 2 || declaration.Range.Start.Character != 0 {
				t.Fatalf("the diagnostic is at %d:%d, want the declaration at 3:1", declaration.Range.Start.Line+1, declaration.Range.Start.Character+1)
			}
			if !strings.Contains(declaration.Title, name+" names a primitive type") {
				t.Fatalf("the diagnostic does not name the type: %s", declaration.Title)
			}
			// In a package of a module too, the root or not.
			module := writeModule(t, map[string]string{
				"oak.mod":     "module example.com/primitive\noak 0.1.0\n",
				"main.oak":    "package main\n\nimport(\"example.com/primitive/lib\")\n\nmain: (): i32 = i32(lib.one())\n",
				"lib/lib.oak": "package lib\n\npub one: (): i64 = 1\n\npub " + name + ": (a: i64, b: i64): i64 = a + b\n",
			})
			_, err = New().WithPackageDir(module).Check().Get()
			requireCodedDiagnostic(t, err, typechecker.CodeRedeclared)
		})
	}
}

// requireCodedDiagnostic returns the one diagnostic of a failed stage,
// which must carry the code.
func requireCodedDiagnostic(t *testing.T, err error, code string) *diagnostic.Diagnostic {
	t.Helper()
	var failed *DiagnosticError
	if !errors.As(err, &failed) {
		t.Fatalf("want a diagnostic with %s, got: %v", code, err)
	}
	if len(failed.Diagnostics) != 1 || failed.Diagnostics[0].Code != code {
		t.Fatalf("want one diagnostic with %s, got:\n%v", code, err)
	}
	return failed.Diagnostics[0]
}
