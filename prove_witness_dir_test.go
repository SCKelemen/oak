package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// `oak prove --witness` builds and runs the compiled witness in a
// directory of its own and removes it. What sits at the name the witness
// once had, $TMPDIR/oak-witness-<pid>, a name anyone could predict and
// create first, is neither used nor touched.
func TestProveWitnessUsesPrivateDirectory(t *testing.T) {
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("no C compiler")
	}
	file := filepath.Join(t.TempDir(), "law.oak")
	if err := os.WriteFile(file, []byte("add_commutes: theorem (x: u8, y: u8) { x + y == y + x }\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, kind := range []string{"file", "directory"} {
		t.Run(kind, func(t *testing.T) {
			tmp := t.TempDir()
			t.Setenv("TMPDIR", tmp)
			name := fmt.Sprintf("oak-witness-%d", os.Getpid())
			planted := filepath.Join(tmp, name)
			var err error
			if kind == "file" {
				err = os.WriteFile(planted, []byte("planted\n"), 0o755)
			} else {
				err = os.Mkdir(planted, 0o755)
			}
			if err != nil {
				t.Fatal(err)
			}
			code, out := oak(t, "prove", "--solver", "go", "--witness", file)
			if code != 0 || !strings.Contains(out, "witnessed in the compiled program") {
				t.Fatalf("exit %d:\n%s", code, out)
			}
			left, err := os.ReadDir(tmp)
			if err != nil || len(left) != 1 || left[0].Name() != name {
				t.Fatalf("the temporary directory holds %v (%v), want only the planted %s", left, err, name)
			}
			if kind == "file" {
				if data, err := os.ReadFile(planted); err != nil || string(data) != "planted\n" {
					t.Fatalf("the planted file was replaced: %q, %v", data, err)
				}
			}
		})
	}
}
