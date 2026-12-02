package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/target"
)

// nativeValidatorProgram declares a function under the internal name of the
// standard library's UTF-8 validator. The builtin says that one ASCII byte
// is valid, which is 1; the program's function, called by its name, says
// that it is not, which adds 0.
const nativeValidatorProgram = `utf8__valid: (s: []u8): Bool = false

f: (): u32 {
  a: [1]u8 = [65]
  is_valid_utf8(view(&a)) ? u32(1) | u32(0)
}

main: (): i32 {
  a: [1]u8 = [65]
  own: u32 = utf8__valid(view(&a)) ? u32(10) | u32(0)
  i32_bits_u32(f() + own)
}
`

// nativeNotes compiles the program for a target with the native lane on and
// returns what the lane said.
func nativeNotes(t *testing.T, comp Compilation, tgt target.Target) string {
	t.Helper()
	var notes []string
	comp = comp.WithTarget(tgt).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			notes = append(notes, d.Message)
		}
	})
	if _, err := comp.EmitC().Get(); err != nil {
		t.Fatalf("%s: %v", tgt, err)
	}
	return strings.Join(notes, "\n")
}

// The native lane lowers a call of is_valid_utf8 as a call of the standard
// library's validator when the build carries it (docs/spec/70-strings.md
// section 8). It found that function by its spelling, utf8__valid, so a
// function of the program so spelled was called in the validator's place
// and the built program said that one ASCII byte is not UTF-8
// (docs/notes/library-language-requests-2026-11.md, D39). The build names
// the validator for the lane now, as it does for the C and Wasm lanes
// (compiler/runtime_helpers.go). A file that compiles alone carries no
// package of the library: the body that calls the builtin is left to the C
// backend with the builtin named as the reason, on both lanes, and the
// program's own function keeps its meaning.
func TestE2ENativeNeverTakesAProgramsFunctionForTheValidator(t *testing.T) {
	generated := New().WithSource("generated.oak", nativeValidatorProgram).WithGeneratedSource()
	for _, arch := range []string{target.ArchArm64, target.ArchRiscv64} {
		notes := nativeNotes(t, generated, target.Target{OS: target.OSLinux, Arch: arch})
		if want := "native backend: f left to the C backend (a call to is_valid_utf8)"; !strings.Contains(notes, want) {
			t.Errorf("linux/%s: want %q among the lane's notes:\n%s", arch, want, notes)
		}
	}
	if !hostAsmArch(target.Host()) {
		return
	}
	if _, exit, abnormal := buildAndRunFrom(t, "native_validator", generated.WithNativeBodies().WithNativeAsm().WithEntryReachable()); abnormal || exit != 1 {
		t.Errorf("the native lane: the built program exits %d (abnormal %v), want 1", exit, abnormal)
	}
}

// In a build that carries the library's package the builtin is the
// library's validator on the native lane as before: the body that calls it
// is not left to the C backend for the builtin's name.
func TestE2ENativeCallsTheLibrarysValidatorInAPackage(t *testing.T) {
	const program = `package main

f: (): u32 {
  a: [1]u8 = [65]
  is_valid_utf8(view(&a)) ? u32(1) | u32(0)
}

main: (): i32 = i32_bits_u32(f())
`
	root := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": program})
	packaged := New().WithPackageDir(root)
	for _, arch := range []string{target.ArchArm64, target.ArchRiscv64} {
		notes := nativeNotes(t, packaged, target.Target{OS: target.OSLinux, Arch: arch})
		if strings.Contains(notes, "(a call to is_valid_utf8)") {
			t.Errorf("linux/%s: the builtin is no function of a build that carries the validator:\n%s", arch, notes)
		}
	}
	if !hostAsmArch(target.Host()) {
		return
	}
	if _, exit, abnormal := buildAndRunFrom(t, "native_validator_package", packaged.WithNativeBodies().WithNativeAsm().WithEntryReachable()); abnormal || exit != 1 {
		t.Errorf("the native lane: the built program exits %d (abnormal %v), want 1", exit, abnormal)
	}
}

// A program may declare a function of its own under the builtin's name. An
// unqualified name means a declaration of the package before it means a
// builtin (docs/spec/83-modules.md section 3.4), so the root's function, and
// every parameter, local and function of a body that is called by that
// name, takes an internal spelling before any lane reads the tree
// (compiler/builtin_shadow.go), and a member of another package has its
// package's. The native lane recognizes the builtin by its spelling
// (nativegen, calleeName), which is therefore the builtin's alone: in a
// build that carries the library's validator, a call of the program's
// is_valid_utf8 reaches the program's function on every lane, and the
// library's validator is reached by its own name.
func TestE2ENativeCallsAProgramsOwnIsValidUtf8(t *testing.T) {
	const dependency = `package dep

pub is_valid_utf8: (v: []u8): Bool = false

pub through: (is_valid_utf8: ([]u8) -> Bool, v: []u8): Bool = is_valid_utf8(v)
`
	// Each program also calls utf8.valid, so that the build carries the
	// library's validator, and returns 100: the calls of the program's
	// name give 0 and the library's validator 1.
	for _, tc := range []struct {
		name, program string
		bodies        []string
	}{
		{"a function of the root package", `package main

import("utf8")

is_valid_utf8: (v: []u8): Bool = false

by_function: (): u32 {
  a: [1]u8 = [65]
  is_valid_utf8(view(&a)) ? u32(1) | u32(0)
}

library: (): u32 {
  a: [1]u8 = [65]
  utf8.valid(view(&a)) ? u32(1) | u32(0)
}

main: (): i32 = i32_bits_u32(by_function() + library() * u32(100))
`, []string{"by_function"}},
		{"a parameter, a local and another package's member", `package main

import("utf8")
import("example.com/hello/dep")

no: (v: []u8): Bool = false

by_parameter: (is_valid_utf8: ([]u8) -> Bool): u32 {
  a: [1]u8 = [65]
  is_valid_utf8(view(&a)) ? u32(1) | u32(0)
}

by_local: (): u32 {
  is_valid_utf8: ([]u8) -> Bool = no
  a: [1]u8 = [65]
  is_valid_utf8(view(&a)) ? u32(1) | u32(0)
}

by_member: (): u32 {
  a: [1]u8 = [65]
  dep.is_valid_utf8(view(&a)) ? u32(1) | u32(0)
}

by_dependency: (): u32 {
  a: [1]u8 = [65]
  dep.through(no, view(&a)) ? u32(1) | u32(0)
}

library: (): u32 {
  a: [1]u8 = [65]
  utf8.valid(view(&a)) ? u32(1) | u32(0)
}

main: (): i32 = i32_bits_u32(by_parameter(no) + by_local() + by_member() + by_dependency() + library() * u32(100))
`, []string{"by_parameter", "by_local", "by_member", "by_dependency"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root := writeModule(t, map[string]string{"oak.mod": helloManifest, "dep/dep.oak": dependency, "main.oak": tc.program})
			packaged := New().WithPackageDir(root)
			if got := interpretCheckedCompilation(t, packaged); got != 100 {
				t.Fatalf("the interpreter returned %d, want 100: each call of the name is the program's, and utf8.valid the library's", got)
			}
			if exit, abnormal := buildPackageAndRun(t, packaged); abnormal || exit != 100 {
				t.Errorf("the C lane: the built program exits %d (abnormal %v), want 100", exit, abnormal)
			}
			for _, arch := range []string{target.ArchArm64, target.ArchRiscv64} {
				// No body that calls the program's name reaches the
				// library's validator: what the lane says of each never
				// names it.
				for _, line := range strings.Split(nativeNotes(t, packaged, target.Target{OS: target.OSLinux, Arch: arch}), "\n") {
					for _, body := range tc.bodies {
						if (strings.Contains(line, " "+body+" ") || strings.Contains(line, " "+body+":")) && strings.Contains(line, "utf8__valid") {
							t.Errorf("linux/%s: %s reaches the library's validator: %s", arch, body, line)
						}
					}
				}
			}
			if !hostAsmArch(target.Host()) {
				return
			}
			if _, exit, abnormal := buildAndRunFrom(t, "own_is_valid_utf8", packaged.WithNativeBodies().WithNativeAsm().WithEntryReachable()); abnormal || exit != 100 {
				t.Errorf("the native lane: the built program exits %d (abnormal %v), want 100", exit, abnormal)
			}
		})
	}
}
