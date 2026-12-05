package unitplaces

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestPrograms holds the list to its shape: one row for each position
// and maker, each with the two texts, and a twin that differs from its
// program in the type alone and in how a value of it is spelled.
func TestPrograms(t *testing.T) {
	seen := map[string]bool{}
	positions := map[string]bool{}
	for _, p := range Programs() {
		if seen[p.Name] {
			t.Errorf("%s: two rows have the name", p.Name)
		}
		seen[p.Name] = true
		positions[p.Position] = true
		if p.Unit == "" || p.Twin == "" || p.Unit == p.Twin {
			t.Errorf("%s: the row needs a program and a twin that differs", p.Name)
		}
		// The unit program writes `()` as a type, or as a row with no
		// result; the twin writes neither where the program writes
		// `u8`.
		for _, written := range []string{"u: ()", "[2]()", "[]()", "[*]()", "[()]", "-> ()", "= () ", "): () =", "Some: ()", "A: ()"} {
			if strings.Contains(p.Twin, written) {
				t.Errorf("%s: the twin still holds the type () (%q):\n%s", p.Name, written, p.Twin)
			}
		}
		for _, text := range []string{p.Unit, p.Twin} {
			if !strings.Contains(text, "main: (): i32") || !strings.Contains(text, "gives: theorem") {
				t.Errorf("%s: a program without main or without its theorems", p.Name)
			}
		}
		for _, line := range strings.Split(strings.TrimSuffix(p.Session, "\n"), "\n") {
			if strings.Count(line, "{") != strings.Count(line, "}") {
				t.Errorf("%s: the session input holds a declaration over several lines: %q", p.Name, line)
			}
		}
	}
	if len(positions) < 30 {
		t.Errorf("%d positions, want the thirty and more of the table", len(positions))
	}
	t.Logf("%d rows over %d positions", len(seen), len(positions))
}

// TestWritePrograms writes the programs, the inputs of the session, the
// test directories and the manifest for the runner of the table on the
// commands, when OAK_UNITPLACES_KEEP names a directory.
func TestWritePrograms(t *testing.T) {
	root := os.Getenv("OAK_UNITPLACES_KEEP")
	if root == "" {
		t.Skip("set OAK_UNITPLACES_KEEP to a directory to write the programs")
	}
	type entry struct {
		Name     string    `json:"name"`
		Position string    `json:"position"`
		Maker    string    `json:"maker"`
		Version  string    `json:"version"`
		About    string    `json:"about"`
		Path     string    `json:"path"`
		Pure     string    `json:"pure"`
		Value    int       `json:"value"`
		Theorems []Theorem `json:"theorems"`
		Session  struct {
			Path    string   `json:"path"`
			Answers []string `json:"answers"`
		} `json:"session"`
		Test string `json:"test"`
	}
	write := func(path, text string) {
		t.Helper()
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	var manifest []entry
	for _, p := range Programs() {
		for _, v := range []struct{ version, program, pure, session, test string }{
			{"unit", p.Unit, p.Pure, p.Session, p.Test},
			{"twin", p.Twin, p.TwinPure, p.TwinSession, p.TwinTest},
		} {
			name := p.Name + "." + v.version
			e := entry{Name: name, Position: p.Position, Maker: p.Maker, Version: v.version, About: p.About, Path: name + ".oak", Value: p.Value, Theorems: p.Theorems}
			write(filepath.Join(root, e.Path), v.program)
			e.Pure = name + ".pure.oak"
			write(filepath.Join(root, e.Pure), v.pure)
			e.Session.Path, e.Session.Answers = name+".session", p.Answers
			write(filepath.Join(root, e.Session.Path), v.session)
			// The test directory holds the program without its main and
			// the test file.
			e.Test = filepath.Join("tests", name)
			library := v.program[:strings.Index(v.program, "main: (): i32")]
			write(filepath.Join(root, e.Test, "row.oak"), library)
			write(filepath.Join(root, e.Test, "row_test.oak"), v.test)
			manifest = append(manifest, e)
		}
	}
	data, err := json.MarshalIndent(manifest, "", " ")
	if err != nil {
		t.Fatal(err)
	}
	write(filepath.Join(root, "manifest.json"), string(data)+"\n")
	t.Logf("wrote %d programs under %s", len(manifest), root)
}
