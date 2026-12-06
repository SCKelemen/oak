package copiedbodies

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestProgramsAreDistinct holds the list to one program for each thing a
// helper declares, each way it reaches the helper's caller, each kind of
// caller and each place, with its control in the list, and holds a
// program and its control to one text but for where the declaration
// stands.
func TestProgramsAreDistinct(t *testing.T) {
	programs := Programs()
	if want := len(Declared) * len(Reaches) * len(Callers) * 2; len(programs) != want {
		t.Fatalf("%d programs, want %d", len(programs), want)
	}
	byName := map[string]Program{}
	for _, p := range programs {
		if _, twice := byName[p.Name]; twice {
			t.Errorf("%s: generated twice", p.Name)
		}
		byName[p.Name] = p
		if p.Name != strings.Join([]string{p.Declared, p.Reach, p.Caller, p.Place}, ".") {
			t.Errorf("%s: not named by what it declares %q, how it reaches %q, its caller %q and its place %q", p.Name, p.Declared, p.Reach, p.Caller, p.Place)
		}
		for _, line := range []string{"\nmain: (): i32 ", "\n" + p.Theorem + ": theorem ", "\ncheck: (): u32 ", "\nf: ("} {
			if !strings.Contains(p.Source, line) {
				t.Errorf("%s: no line that begins %q", p.Name, strings.TrimSpace(line))
			}
		}
		if p.Entry != "check()" {
			t.Errorf("%s: the entry is %q, and the program declares check", p.Name, p.Entry)
		}
	}
	for _, p := range programs {
		control, listed := byName[p.Control]
		if !listed {
			t.Errorf("%s: its control %s is not generated", p.Name, p.Control)
			continue
		}
		if control.Control != control.Name || control.Place != PlacePackage {
			t.Errorf("%s: its control %s is no program with the declaration at package level", p.Name, p.Control)
		}
		if control.Declared != p.Declared || control.Reach != p.Reach || control.Caller != p.Caller {
			t.Errorf("%s: its control %s declares another thing, reaches another way or has another caller", p.Name, p.Control)
		}
		if control.Result != p.Result || control.Depth != p.Depth || control.Value != p.Value {
			t.Errorf("%s: its control %s gives another value", p.Name, p.Control)
		}
		// The declaration is indented in a body and begins a line at
		// package level.
		source := "\n" + p.Source
		top := strings.Contains(source, "\ng: (") || strings.Contains(source, "\ng[") || strings.Contains(source, "\nfn (st: Step) g(")
		if top == (p.Place == PlaceBody) {
			t.Errorf("%s: the declaration stands at package level: %v, and the place is %s", p.Name, top, p.Place)
		}
		if p.Place != PlaceBody || p.Declared == DeclaredLiteral {
			// The control of a literal is the function, which is another
			// line.
			continue
		}
		// A program and its control are the same lines, the declaration's
		// moved and indented.
		lines := map[string]int{}
		for _, line := range strings.Split(control.Source, "\n") {
			lines[strings.TrimSpace(line)]++
		}
		for _, line := range strings.Split(p.Source, "\n") {
			lines[strings.TrimSpace(line)]--
		}
		for line, n := range lines {
			if n != 0 {
				t.Errorf("%s: differs from its control %s by the line %q", p.Name, p.Control, line)
			}
		}
	}
}

// TestWritePrograms writes every program under the directory that
// OAK_COPIEDBODIES_KEEP names, each as the one file of a directory of its
// own, with a manifest of what each must give, for a run of the commands
// from outside the tree. It is skipped without the variable.
func TestWritePrograms(t *testing.T) {
	dir := os.Getenv("OAK_COPIEDBODIES_KEEP")
	if dir == "" {
		t.Skip("OAK_COPIEDBODIES_KEEP names no directory")
	}
	type entry struct {
		Name     string `json:"name"`
		Declared string `json:"declared"`
		Reach    string `json:"reach"`
		Caller   string `json:"caller"`
		Place    string `json:"place"`
		Control  string `json:"control"`
		Path     string `json:"path"`
		Value    int    `json:"value"`
		Depth    int    `json:"depth"`
		Theorem  string `json:"theorem"`
	}
	var manifest []entry
	for _, p := range Programs() {
		e := entry{Name: p.Name, Declared: p.Declared, Reach: p.Reach, Caller: p.Caller, Place: p.Place, Control: p.Control,
			Path: filepath.Join(p.Name, "main.oak"), Value: p.Value, Depth: p.Depth, Theorem: p.Theorem}
		if err := os.MkdirAll(filepath.Join(dir, p.Name), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, e.Path), []byte(p.Source), 0o644); err != nil {
			t.Fatal(err)
		}
		manifest = append(manifest, e)
	}
	data, err := json.MarshalIndent(manifest, "", "  ")
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "manifest.json"), append(data, '\n'), 0o644); err != nil {
		t.Fatal(err)
	}
	t.Logf("wrote %d programs to %s", len(manifest), dir)
}
