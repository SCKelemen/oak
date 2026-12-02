package compiler

import (
	"errors"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

// reservedNames runs one compilation's check. For a program it refuses, it
// returns the phase, the files the diagnostics name, and the code, the
// title and the place of each diagnostic.
func reservedNames(t *testing.T, comp Compilation) (phase string, files []string, found [][4]any) {
	t.Helper()
	_, err := comp.Check().Get()
	if err == nil {
		return "", nil, nil
	}
	var refusal *DiagnosticError
	if !errors.As(err, &refusal) {
		t.Fatalf("the program was refused without diagnostics: %v", err)
	}
	for _, d := range refusal.Diagnostics {
		found = append(found, [4]any{d.Code, d.Title, int(d.Range.Start.Line) + 1, int(d.Range.Start.Character) + 1})
		if len(files) == 0 || files[len(files)-1] != d.File {
			files = append(files, d.File)
		}
	}
	return refusal.Phase, files, found
}

// No source may write an identifier that contains `__` or ends in a native
// ABI suffix (docs/spec/83-modules.md section 7). The loader asks that of
// every file of a package before it elaborates, and a file that compiles
// alone never reached the loader: it was held to the suffixes only, in a
// phase of its own, so a name with `__` reached every lane. A function
// spelled like the internal name of a library function was then taken for
// it by the C emitter, and a theorem spelled like a generated obligation
// reached the prover (docs/notes/library-language-requests-2026-11.md,
// D39). Each program is given four ways here: as the only file of a
// directory, alone, alone to a compilation held to the code generator, and
// as the files `oak test` joins. The directory's diagnostics are the
// rule's, and the other three give the same ones, in the modules phase,
// naming their file.
func TestSingleFileReservedIdentifierIsTheLoadersRule(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		names        []string // the reserved names, each refused where it is written; none when the program is Oak
	}{
		{"a function", "a__b: (): i32 = 7\nmain: (): i32 = a__b()\n", []string{"a__b"}},
		{"a binding", "a__b: i32 = 7\nmain: (): i32 = a__b\n", []string{"a__b"}},
		{"a type", "A__b: type = struct { x: u8 }\nmain: (): i32 = 0\n", []string{"A__b"}},
		{"a parameter", "f: (a__b: i32): i32 = a__b\nmain: (): i32 = f(7)\n", []string{"a__b"}},
		{"a local", "main: (): i32 {\n  a__b: i32 = 7\n  a__b\n}\n", []string{"a__b"}},
		{"a name that begins with the sequence", "__abstract_inc: (x: u32): u32 = x + u32(1)\nmain: (): i32 = i32_bits_u32(__abstract_inc(u32(6)))\n", []string{"__abstract_inc"}},
		{"a library function's internal name", "utf8__valid: (s: []u8): Bool = false\nmain: (): i32 {\n  a: [1]u8 = [65]\n  is_valid_utf8(view(&a)) ? 1 | 0\n}\n", []string{"utf8__valid"}},
		{"a generated obligation's name", "p: theorem (x: u8) { x == u8(0) }\np__base: theorem () { true }\np__step: theorem () { true }\nmain: (): i32 = 0\n", []string{"p__base", "p__step"}},
		{"the names of a return's lowering", "f: (return__value: i32, return__done: Bool): i32 {\n  while return__done { return return__value }\n  9\n}\nmain: (): i32 = f(0, false)\n", []string{"return__value", "return__done"}},
		{"a name after a return", "main: (): i32 { return 42; bad__after: i32 = 1 }\n", []string{"bad__after"}},
		{"a native ABI suffix", "user_neon_abi: (): u32 = u32(1)\nmain: (): i32 = i32_bits_u32(user_neon_abi())\n", []string{"user_neon_abi"}},
		{"the sequence in a comment and in a string", "// a__b names nothing.\nnote: string = \"a__b\"\nmain: (): i32 = 0\n", nil},
		{"one underscore", "a_b: (): i32 = 7\nmain: (): i32 = a_b()\n", nil},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			file := filepath.Join(dir, "main.oak")
			if err := os.WriteFile(file, []byte(tc.source), 0o644); err != nil {
				t.Fatal(err)
			}
			phase, files, want := reservedNames(t, New().WithPackageDir(dir))
			if len(tc.names) == 0 {
				if phase != "" {
					t.Fatalf("the directory is refused in the %s phase: %v", phase, want)
				}
			} else if phase != "modules" || !reflect.DeepEqual(files, []string{file}) {
				t.Fatalf("the directory: phase %q, files %v, %v; want the modules phase and %s", phase, files, want, file)
			}
			for _, d := range want {
				if d[0] != CodeReservedIdentifier {
					t.Errorf("the directory: %v, want only %s", d, CodeReservedIdentifier)
				}
			}
			for _, name := range tc.names {
				named := false
				for _, d := range want {
					named = named || strings.Contains(d[1].(string), `"`+name+`"`)
				}
				if !named {
					t.Errorf("the directory: no diagnostic names %s as the source wrote it: %v", name, want)
				}
			}
			for _, given := range []struct {
				how  string
				comp Compilation
				file string
			}{
				{"alone", New().WithSource("alone.oak", tc.source), "alone.oak"},
				{"alone, for the code generator", New().WithSource("alone.oak", tc.source).WithCodegenChecks(), "alone.oak"},
				{"joined, as `oak test` joins a package", New().WithSource("joined.oak", tc.source).WithJoinedFiles(), "joined.oak"},
			} {
				gotPhase, gotFiles, got := reservedNames(t, given.comp)
				if gotPhase != phase || !reflect.DeepEqual(got, want) {
					t.Errorf("%s: phase %q, %v; the directory has phase %q, %v", given.how, gotPhase, got, phase, want)
				}
				if len(tc.names) != 0 && !reflect.DeepEqual(gotFiles, []string{given.file}) {
					t.Errorf("%s: the diagnostics name %v, want %s", given.how, gotFiles, given.file)
				}
			}
		})
	}
}

// One kind of file is written by oak itself and compiled alone: the witness
// driver of the prover's shell, which holds a program and, after it, the
// obligations the shell generated for it, under the names the compiler
// gives such declarations (compiler/reserved_names.go). WithGeneratedSource
// is the door for it. The door opens for the sequence `__` and for nothing
// else: every other rule a file alone is held to stays, and a package is
// not behind it.
func TestGeneratedSourceMaySpellTheSequenceAndNothingElse(t *testing.T) {
	driver := "closed: theorem (x: u8) { x == x }\nclosed__base: theorem () { closed(u8(0)) }\nwit_entry0: (): i32 {\n  closed__base() ? { } | { return i32(1) }\n  0\n}\nmain: (): i32 = wit_entry0()\n"
	if phase, _, found := reservedNames(t, New().WithSource("driver.oak", driver)); phase != "modules" || len(found) == 0 {
		t.Fatalf("without the door the driver is taken: phase %q, %v", phase, found)
	}
	generated := New().WithSource("driver.oak", driver).WithGeneratedSource()
	if phase, _, found := reservedNames(t, generated); phase != "" {
		t.Fatalf("with the door the driver is refused in the %s phase: %v", phase, found)
	}
	if got := interpretCheckedCompilation(t, generated); got != 0 {
		t.Errorf("the driver returned %d, want 0", got)
	}
	for _, tc := range []struct{ name, source, code string }{
		{"a native ABI suffix", "user_neon_abi: (): u32 = u32(1)\nmain: (): i32 = i32_bits_u32(user_neon_abi())\n", CodeReservedIdentifier},
		{"a type declared twice", "P: type = struct { x: u8 }\nP: type = struct { x: u32 }\nmain: (): i32 = 0\n", CodePackageClause},
		{"an import after a declaration", "main: (): i32 = 0\nimport(std)\n", CodeImportPlacement},
	} {
		phase, _, found := reservedNames(t, New().WithSource("driver.oak", tc.source).WithGeneratedSource())
		if phase != "modules" || len(found) == 0 {
			t.Errorf("%s, with the door: phase %q, %v; want %s in the modules phase", tc.name, phase, found, tc.code)
		}
		for _, d := range found {
			if d[0] != tc.code {
				t.Errorf("%s, with the door: %v, want only %s", tc.name, d, tc.code)
			}
		}
	}
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(driver), 0o644); err != nil {
		t.Fatal(err)
	}
	if phase, _, found := reservedNames(t, New().WithPackageDir(dir).WithGeneratedSource()); phase != "modules" || len(found) == 0 {
		t.Errorf("a package behind the door: phase %q, %v; want the loader's refusal", phase, found)
	}
}

// The door is no way to give a name the compiler's meaning. A file that
// declares a function under the internal name of the standard library's
// UTF-8 validator, and is let through, keeps a function of its own: the
// builtin is the validator in the built program, as it is in the
// interpreter (docs/notes/library-language-requests-2026-11.md, D39).
func TestGeneratedSourceCannotReplaceTheValidator(t *testing.T) {
	// The builtin says that the byte is valid, which is 1; the program's
	// function, called by its name, says that it is not, which adds 0.
	const source = "utf8__valid: (s: []u8): Bool = false\nf: (): u32 {\n  a: [1]u8 = [65]\n  is_valid_utf8(view(&a)) ? u32(1) | u32(0)\n}\nmain: (): i32 {\n  a: [1]u8 = [65]\n  own: u32 = utf8__valid(view(&a)) ? u32(10) | u32(0)\n  i32_bits_u32(f() + own)\n}\n"
	comp := New().WithSource("generated.oak", source).WithGeneratedSource()
	if got := interpretCheckedCompilation(t, comp); got != 1 {
		t.Fatalf("the interpreter returned %d, want 1", got)
	}
	output, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(output, "oak_is_valid_utf8(oak_view_u8 v) { return oak_utf8__valid") || !strings.Contains(output, "if (b0 == 0xF4)") {
		t.Errorf("the helper behind the builtin calls the program's function")
	}
	if _, exit, abnormal := buildAndRunFrom(t, "generated_validator", comp); abnormal || exit != 1 {
		t.Errorf("the built program exits %d (abnormal %v), want 1", exit, abnormal)
	}
}
