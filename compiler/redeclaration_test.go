package compiler

import (
	"errors"
	"os"
	"path/filepath"
	"testing"
)

// redeclaredOnce runs one compilation's check and returns the phase that
// refused the program and the code, the title and the line of each error.
func redeclaredOnce(t *testing.T, comp Compilation) (phase string, found [][3]any) {
	t.Helper()
	_, err := comp.Check().Get()
	var refusal *DiagnosticError
	if !errors.As(err, &refusal) {
		t.Fatalf("the program was not refused with diagnostics: %v", err)
	}
	for _, d := range refusal.Diagnostics {
		found = append(found, [3]any{d.Code, d.Title, int(d.Range.Start.Line) + 1})
	}
	return refusal.Phase, found
}

// A package declares a name once (docs/spec/83-modules.md section 2), and a
// file given alone is the root package of one file. The loader refused a
// type, an interface or a tag schema declared again in a directory
// (OAK-M0103), and a file that compiles alone never reached the loader, so
// each of these was accepted alone or refused under another code. Each is
// given three ways here: alone, as the only file of a directory, and as two
// files of a directory with the second declaration in the second file. The
// three give the one diagnostic of the one rule (redeclaration.go), at the
// second declaration, naming the file of the first.
func TestSingleFileRedeclarationIsTheLoadersRule(t *testing.T) {
	for _, tc := range []struct{ name, first, second string }{
		{"a record", "P: type = struct { x: u8 }", "P: type = struct { x: u32 }"},
		{"an opaque record", "pub(opaque) P: type = struct { x: u8 }", "pub(opaque) P: type = struct { x: u32 }"},
		{"a record with other fields", "P: type = struct { x: u8 }", "P: type = struct { y: u32 }"},
		{"a sum", "P: type = Some: u8 | None", "P: type = Some: u32 | None"},
		{"an alias", "P: type = u8", "P: type = u32"},
		{"a refinement", "P: type = u8 where value < u8(10)", "P: type = u8 where value < u8(200)"},
		{"a generic type", "P[T]: type = struct { x: u8, t: T }", "P[T]: type = struct { x: u32, t: T }"},
		{"a shape", "P: type = { x: u8 }", "P: type = { x: u32 }"},
		{"an interface", "P: interface = fn (self) one() -> u8", "P: interface = fn (self) two() -> u8"},
		{"a tag schema", "P: tag = { name: string }", "P: tag = { name: string, omit: Bool }"},
		{"a type after a function", "P: (): u8 = 1", "P: type = struct { x: u8 }"},
		{"a type after a binding", "P: u8 = 1", "P: type = struct { x: u8 }"},
		{"an interface after a type", "P: type = struct { x: u8 }", "P: interface = fn (self) one() -> u8"},
		{"a type after an interface", "P: interface = fn (self) one() -> u8", "P: type = struct { x: u8 }"},
		{"a tag schema after a type", "P: type = struct { x: u8 }", "P: tag = { name: string }"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			const rest = "main: (): i32 = 0\n"
			whole := tc.first + "\n" + tc.second + "\n" + rest
			dir := t.TempDir()
			write := func(path, text string) string {
				t.Helper()
				full := filepath.Join(dir, path)
				if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(full, []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
				return full
			}
			one := write("one/main.oak", whole)
			a := write("two/a.oak", tc.first+"\n"+rest)
			write("two/b.oak", tc.second+"\n")
			for _, given := range []struct {
				how   string
				comp  Compilation
				first string
				line  int
			}{
				{"alone", New().WithSource("alone.oak", whole), "alone.oak", 2},
				{"alone, for the code generator", New().WithSource("alone.oak", whole).WithCodegenChecks(), "alone.oak", 2},
				{"joined, as `oak test` joins a package", New().WithSource("joined.oak", whole).WithJoinedFiles(), "joined.oak", 2},
				{"the only file of a directory", New().WithPackageDir(filepath.Join(dir, "one")), one, 2},
				{"two files of a directory", New().WithPackageDir(filepath.Join(dir, "two")), a, 1},
			} {
				phase, found := redeclaredOnce(t, given.comp)
				want := [3]any{CodePackageClause, "P redeclared (first in " + given.first + ")", given.line}
				if phase != "modules" || len(found) != 1 || found[0] != want {
					t.Errorf("%s: phase %q, %v; want the modules phase and %v alone", given.how, phase, found, want)
				}
			}
		})
	}
}

// A second declaration of a value is the checker's to refuse (OAK-T1003),
// for a directory and for a file alike: the loader's table of members
// leaves it there, and so does the rule a file alone is held to. So is a
// value declared under the name of a type.
func TestRedeclaredValueIsTheCheckersBothWays(t *testing.T) {
	for _, tc := range []struct{ name, first, second string }{
		{"a function", "P: (): u8 = 1", "P: (): u8 = 2"},
		{"a generic function", "P[T]: (x: T): u8 = 1", "P[T]: (x: T): u8 = 2"},
		{"a binding with a type", "P: u8 = 1", "P: u8 = 2"},
		{"a binding without one", "P := u8(1)", "P := u8(2)"},
		{"a theorem", "P: theorem () { true }", "P: theorem () { false }"},
		{"a function after a type", "P: type = struct { x: u8 }", "P: (): u8 = 2"},
		{"a binding after a function", "P: (): u8 = 1", "P: u8 = 2"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			whole := tc.first + "\n" + tc.second + "\nmain: (): i32 = 0\n"
			dir := t.TempDir()
			if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(whole), 0o644); err != nil {
				t.Fatal(err)
			}
			for how, comp := range map[string]Compilation{
				"alone":                        New().WithSource("alone.oak", whole),
				"the only file of a directory": New().WithPackageDir(dir),
			} {
				phase, found := redeclaredOnce(t, comp)
				if phase != "typecheck" || len(found) == 0 || found[0][0] != "OAK-T1003" {
					t.Errorf("%s: phase %q, %v; want the checker's OAK-T1003", how, phase, found)
				}
			}
		})
	}
}
