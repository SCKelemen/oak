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
