package compiler

import (
	"errors"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/typechecker"
)

// refusalOf checks a program as `oak vet` does and returns the rejection.
func refusalOf(t *testing.T, comp Compilation) *DiagnosticError {
	t.Helper()
	_, err := comp.WithCodegenChecks().Check().Get()
	var refusal *DiagnosticError
	if err == nil || !errors.As(err, &refusal) || len(refusal.Diagnostics) == 0 {
		t.Fatalf("want the program refused with a diagnostic, got %v", err)
	}
	return refusal
}

// A nested module binds its name in the package that declares it, as an
// import binds its alias, and neither may take the name of a
// compiler-known library (docs/spec/83-modules.md sections 3.3 and 3.5).
// The loader writes the import of a nested module itself, and the refusal
// was the import's: `import alias "arm64" is a compiler-known library
// name` (OAK-M0107), about an alias the program did not write. The module
// is refused as a module, at its name (OAK-M0116).
func TestANestedModuleMayNotTakeTheNameOfALibrary(t *testing.T) {
	program := func(name string) string {
		return "import(\"cmp\")\n\nmodule " + name + " {\n  pub one: (): u32 = 42\n}\n\nmain: (): i32 = cmp.is_equal(.Equal) ? i32_bits_u32(" + name + ".one()) | 3\n"
	}
	for _, name := range []string{"arm64", "c", "simd", "derive"} {
		t.Run(name, func(t *testing.T) {
			root := writeModule(t, map[string]string{"main.oak": program(name)})
			refusal := refusalOf(t, New().WithPackageDir(root))
			if refusal.Phase != "modules" || len(refusal.Diagnostics) != 1 {
				t.Fatalf("phase %q, %d diagnostics, want one of the modules phase: %v", refusal.Phase, len(refusal.Diagnostics), refusal)
			}
			d := refusal.Diagnostics[0]
			if d.Code != CodeNestedModule || d.File != filepath.Join(root, "main.oak") || d.Range.Start.Line != 2 || d.Range.Start.Character != 7 {
				t.Errorf("%s at %s:%d:%d, want %s at the module's name, main.oak:3:8", d.Code, d.File, d.Range.Start.Line+1, d.Range.Start.Character+1, CodeNestedModule)
			}
			if want := "nested module " + name + " takes the name of a compiler-known library"; !strings.Contains(d.Title, want) || strings.Contains(refusal.Error(), "import alias") {
				t.Errorf("the refusal reads\n%v\nwant it to say %q and nothing of an alias", refusal, want)
			}
		})
	}
	// An alias the program writes is still the alias's to refuse.
	aliased := writeModule(t, map[string]string{
		"oak.mod":     "module example.org/m\noak 0.1.0\n",
		"lib/lib.oak": "package lib\n\npub one: (): u32 = 42\n",
		"main.oak":    "package main\n\narm64 := import(\"example.org/m/lib\")\n\nmain: (): i32 = i32_bits_u32(arm64.one())\n",
	})
	if refusal := refusalOf(t, New().WithPackageDir(aliased)); len(refusal.Diagnostics) != 1 || refusal.Diagnostics[0].Code != CodeImportAlias {
		t.Errorf("an import under the alias arm64: %v, want %s", refusal, CodeImportAlias)
	}
	// A module under a name that is no library's is a module: the
	// floating-point intrinsics are named in call position, and a module is
	// never called.
	named := writeModule(t, map[string]string{"main.oak": program("min")})
	if got := interpretCheckedCompilation(t, New().WithPackageDir(named)); got != 42 {
		t.Errorf("a module named min: the program gives %d, want 42", got)
	}
}

// `recv.f(args)` is the call `f(recv, args)` where the receiver's type has
// no method and no field `f` (docs/spec/10-syntax.md section 13), and a
// label that names no function is what the plain call's callee would be:
// a name with no binding in scope (OAK-T1001). The refusal had the
// fallback code. Under a declaration that takes the name of a
// compiler-known library (docs/spec/92-ffi.md section 2) it read as if the
// library lacked the member, and it says now why the call is not the
// library's.
//
// Where the receiver is the name of a type, a compilation held to the code
// generator refuses that first, with the same code: the name of a type
// stands where a value is evaluated, and no compiled lane has a value for
// it (docs/spec/90-backend.md section 5b). A check that generates no code
// reports the call alone.
func TestAUniformCallThatFindsNoFunctionIsAnUndefinedName(t *testing.T) {
	for _, tc := range []struct {
		name, source, says string
		// library: the receiver is a declaration under a library's name.
		library string
		// typeName: the receiver is the name of a type.
		typeName bool
	}{
		{"a value of a record", "Vec: type = struct { x: u32, y: u32 }\n\nmain: (): i32 {\n  v: Vec = Vec { x: 1, y: 2 }\n  i32_bits_u32(v.norm())\n}\n", "no method or function norm for Vec", "", false},
		{"a record type named arm64", "arm64: type = struct { v: u32 }\n\nf: (x: u32): u32 = arm64.rev32(x)\n\nmain: (): i32 = i32_bits_u32(f(u32(1)))\n", "no method or function rev32 for arm64", "arm64", true},
		{"a record type named c", "c: type = struct { v: u32 }\n\nf: (x: i32): i32 = i32(c.Int(x))\n\nmain: (): i32 = f(42)\n", "no method or function Int for c", "c", true},
		{"a local named simd", "f: (x: u8): Bool {\n  simd: u32 = 1\n  simd.any_u8x16(x)\n}\n\nmain: (): i32 = f(u8(1)) ? 42 | 1\n", "no method or function any_u8x16 for u32", "simd", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			refusal := refusalOf(t, New().WithSource("call.oak", tc.source))
			want := 1
			if tc.typeName {
				want = 2
			}
			if refusal.Phase != "typecheck" || len(refusal.Diagnostics) != want {
				t.Fatalf("phase %q, %d diagnostics, want %d of the typecheck phase: %v", refusal.Phase, len(refusal.Diagnostics), want, refusal)
			}
			if tc.typeName {
				first := refusal.Diagnostics[0]
				if first.Code != typechecker.CodeUndefinedName || !strings.Contains(first.Title, "is a type, and its name stands where a value is evaluated") {
					t.Errorf("%s %q, want %s first, for the name of a type where a value is evaluated", first.Code, first.Title, typechecker.CodeUndefinedName)
				}
				// A check that generates no code reports the call alone.
				_, err := New().WithSource("call.oak", tc.source).Check().Get()
				var plain *DiagnosticError
				if err == nil || !errors.As(err, &plain) || len(plain.Diagnostics) != 1 || !strings.Contains(plain.Diagnostics[0].Title, tc.says) {
					t.Errorf("a check that generates no code: want the one diagnostic of the call, got %v", err)
				}
			}
			d := refusal.Diagnostics[want-1]
			if d.Code != typechecker.CodeUndefinedName || !strings.Contains(d.Title, tc.says) {
				t.Errorf("%s %q, want %s saying %q", d.Code, d.Title, typechecker.CodeUndefinedName, tc.says)
			}
			var notes []string
			for _, advice := range d.Advice {
				if advice.Kind == diagnostic.AdviceNote {
					notes = append(notes, advice.Message)
				}
			}
			text := modules.DemangleText(strings.Join(notes, "\n"))
			switch {
			case tc.library == "" && len(notes) != 0:
				t.Errorf("a note about a library on a call that names none: %s", text)
			case tc.library != "" && (len(notes) != 1 || !strings.Contains(text, "takes the name of the compiler-known library "+tc.library) || !strings.Contains(text, "docs/spec/92-ffi.md section 2")):
				t.Errorf("the notes are %q, want one that says the declaration takes the name of the library %s", notes, tc.library)
			}
		})
	}
}
