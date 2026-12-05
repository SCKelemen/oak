package vetcmd

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// The lines `oak vet` prints beside the diagnostics name declarations of
// the program: the type of an operator law, a measured constant and the
// environment variable it is supplied by, a generic refinement and its
// instances. A declaration of the root under a name the language means
// stands in the compiled program under an internal spelling
// (ast.GivenUpName, docs/spec/83-modules.md section 3.4), and each line
// names it as the program wrote it.
var linesOfGivenUpNames = []struct {
	name, source string
	lines        []string
}{
	{"the type of an operator law",
		"len: type = struct { v: u32 }\n\njoin: (a: len, b: len): len laws { associative } = len { v: a.v + b.v }\n\nmain: (): i32 = i32_bits_u32(join(len { v: 40 }, len { v: 2 }).v)\n",
		[]string{"law: join on len declares associative"}},
	{"a measured constant under a builtin type's name",
		"u8: u32 (measured: 16, 1024) = 128\n\nmain: (): i32 = i32_bits_u32(u8)\n",
		[]string{"measured: u8: u32 within 16..1024, pinned 128", "supplied at load through OAK_MEASURED_u8 or"}},
	{"a generic refinement under a cast's name",
		"view_as[K: u32]: type = u32 where value < K\n\nmain: (): i32 {\n  x := view_as[50](42)\n  i32_bits_u32(u32(x))\n}\n",
		[]string{"refinement view_as: specialized as view_as_50"}},
	{"a generic refinement under a builtin type's name",
		"u8[K: u32]: type = u32 where value < K\n\nmain: (): i32 {\n  x := u8[50](42)\n  i32_bits_u32(u32(x))\n}\n",
		[]string{"refinement u8: specialized as u8_50"}},
}

// TestTheLinesOfVetNameADeclarationAsTheProgramWroteIt runs the command
// on each module and on each source alone.
func TestTheLinesOfVetNameADeclarationAsTheProgramWroteIt(t *testing.T) {
	internal := ast.GivenUpName("")
	for _, row := range linesOfGivenUpNames {
		row := row
		t.Run(strings.ReplaceAll(row.name, " ", "_"), func(t *testing.T) {
			dir := t.TempDir()
			files := map[string]string{"oak.mod": "module example.com/d94v\noak 0.1.0\n", "main.oak": "package main\n\n" + row.source}
			for name, text := range files {
				if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			alone := filepath.Join(t.TempDir(), "alone.oak")
			if err := os.WriteFile(alone, []byte(row.source), 0o644); err != nil {
				t.Fatal(err)
			}
			for what, target := range map[string]string{"the module": dir, "the source alone": alone} {
				var stdout, stderr bytes.Buffer
				if status := vet(&stdout, &stderr, "", []string{target}); status != 0 {
					t.Fatalf("%s: oak vet gives %d\n%s%s", what, status, stdout.String(), stderr.String())
				}
				printed := stdout.String() + stderr.String()
				for _, line := range row.lines {
					if !strings.Contains(printed, line) {
						t.Errorf("%s: oak vet does not print %q\n%s", what, line, printed)
					}
				}
				if strings.Contains(printed, internal) {
					t.Errorf("%s: oak vet prints the internal spelling %s\n%s", what, internal, printed)
				}
			}
		})
	}
}
