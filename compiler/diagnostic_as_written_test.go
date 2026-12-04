package compiler

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A message shows what the program wrote (docs/spec/15-diagnostics.md
// section 4). A name with two adjacent underscores is the compiler's, and
// a renderer spells it as the source does. Three things a diagnostic
// prints are not the compiler's, read like internal names all the same,
// and were decoded with the rest of the line:
//
//   - the identifier the reservation refuses (OAK-M0108): `utf8__valid`
//     was printed `utf8.valid`, and the sequence itself as `.`;
//   - an import path outside the grammar (OAK-M0101), with the segment
//     that holds the sequence, and a name that is no package name, of a
//     nested module (OAK-M0116) and of a package clause (OAK-M0103);
//   - the name of the file, for every diagnostic of a file or a directory
//     whose name holds the sequence: `a__b.oak` was printed `a.b.oak`, a
//     file that does not exist.
//
// Each program is given as the only file of a directory, as that file
// alone, which is loaded as its directory is (WithFile), and as a bare
// source where one may hold it (a bare source loads no package and holds
// no nested module), and the rejection is read as every command prints it
// (DiagnosticError.Error).
func TestADiagnosticPrintsWhatTheProgramWrote(t *testing.T) {
	for _, tc := range []struct {
		name, file, source string
		// want is what follows the place in the first line of the
		// rejection, and absent what the line must not hold.
		code, want string
		absent     []string
		// packaged: the program imports a package by its path or declares
		// a nested module, which no bare source holds.
		packaged bool
	}{
		{
			name: "a reserved identifier spelled like a member of a library", file: "main.oak",
			source: "utf8__valid: (s: []u8): Bool = false\nmain: (): i32 = 0\n",
			code:   CodeReservedIdentifier, want: `1:1: identifier "utf8__valid" contains the reserved sequence __`,
			absent: []string{"utf8.valid", "sequence ."},
		},
		{
			name: "a reserved identifier that begins with the sequence", file: "main.oak",
			source: "__x: (): u32 = 1\nmain: (): i32 = i32_bits_u32(__x())\n",
			code:   CodeReservedIdentifier, want: `1:1: identifier "__x" contains the reserved sequence __`,
			absent: []string{`".x"`},
		},
		{
			name: "a name that is no package name, for a nested module", file: "main.oak",
			source: "import(\"cmp\")\n\nmodule a__b {\n  pub one: (): u32 = 1\n}\n\nmain: (): i32 = cmp.is_equal(.Equal) ? 0 | 1\n",
			code:   CodeNestedModule, want: `3:8: "a__b" is not a valid package name`,
			absent: []string{"a.b"}, packaged: true,
		},
		{
			name: "a name that is no package name, in a package clause", file: "main.oak",
			source: "package a__b\n\nmain: (): i32 = 0\n",
			code:   CodePackageClause, want: `invalid package name "a__b" (lowercase ASCII identifier, no __)`,
			absent: []string{"a.b", "no ."}, packaged: true,
		},
		{
			name: "a reserved alias", file: "main.oak",
			source: "a__b := import(\"cmp\")\n\nmain: (): i32 = 0\n",
			code:   CodeReservedIdentifier, want: `import alias "a__b" contains the reserved sequence __`,
			absent: []string{"a.b"}, packaged: true,
		},
		{
			name: "an import path with the sequence in a segment", file: "main.oak",
			source: "x := import(\"example.com/a__b\")\n\nmain: (): i32 = 0\n",
			code:   CodeImportPathInvalid, want: `import path "example.com/a__b" segment "a__b" contains the reserved sequence "__"`,
			absent: []string{"a.b"}, packaged: true,
		},
		{
			name: "a file whose name holds the sequence", file: "a__b.oak",
			source: "main: (): i32 = undefined_name\n",
			code:   "OAK-T1001", want: "1:17: [type error] undefined variable: undefined_name",
			absent: []string{"a.b.oak"},
		},
		{
			name: "a reserved identifier in a file whose name holds it", file: "utf8__valid.oak",
			source: "utf8__valid: (s: []u8): Bool = false\nmain: (): i32 = 0\n",
			code:   CodeReservedIdentifier, want: `1:1: identifier "utf8__valid" contains the reserved sequence __`,
			absent: []string{"utf8.valid"},
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := filepath.Join(t.TempDir(), "in__dir")
			if err := os.MkdirAll(dir, 0o755); err != nil {
				t.Fatal(err)
			}
			path := filepath.Join(dir, tc.file)
			if err := os.WriteFile(path, []byte(tc.source), 0o644); err != nil {
				t.Fatal(err)
			}
			type given struct {
				how, file string
				comp      Compilation
			}
			ways := []given{
				{"a directory", path, New().WithPackageDir(dir)},
				{"the file alone", path, New().WithFile(path, tc.source)},
			}
			if !tc.packaged {
				ways = append(ways,
					given{"a bare source", tc.file, New().WithSource(tc.file, tc.source)},
					given{"a bare source, by its path", path, New().WithSource(path, tc.source)})
			}
			for _, given := range ways {
				_, err := given.comp.WithCodegenChecks().Check().Get()
				if err == nil {
					t.Errorf("%s: the program is accepted", given.how)
					continue
				}
				text := err.Error()
				line := ""
				for _, candidate := range strings.Split(text, "\n") {
					if strings.HasPrefix(candidate, "error["+tc.code+"]: ") {
						line = candidate
						break
					}
				}
				if line == "" {
					t.Errorf("%s: no %s among\n%s", given.how, tc.code, text)
					continue
				}
				if !strings.HasSuffix(line, tc.want) {
					t.Errorf("%s: the line is\n%s\nwant it to end in\n%s", given.how, line, tc.want)
				}
				// A bare source under a bare name that the checker reports
				// is placed without a file, as before: the place is held
				// where a file is named.
				if place := "error[" + tc.code + "]: " + given.file + ":"; strings.Contains(line, ".oak:") && !strings.HasPrefix(line, place) {
					t.Errorf("%s: the line is\n%s\nwant the file as it is called, %s", given.how, line, given.file)
				}
				for _, absent := range tc.absent {
					if strings.Contains(text, absent) {
						t.Errorf("%s: the rejection holds %q, which the program did not write:\n%s", given.how, absent, text)
					}
				}
			}
		})
	}
}
