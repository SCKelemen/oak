package neverflow

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// lists are the three lists by the name of the directory each is written
// under.
func lists() map[string][]Program {
	return map[string][]Program{"never": Places(), "neverwide": Wide(), "neverpasses": Passes()}
}

// TestProgramsAreDistinct holds each list to one program for a name, each
// with a main, a theorem that holds and one that does not, and, where the
// function is called, the two theorems over it and the session's three
// questions.
func TestProgramsAreDistinct(t *testing.T) {
	for list, programs := range lists() {
		if len(programs) == 0 {
			t.Errorf("%s: no programs", list)
		}
		seen := map[string]bool{}
		for _, p := range programs {
			if seen[p.Name] {
				t.Errorf("%s/%s: generated twice", list, p.Name)
			}
			seen[p.Name] = true
			if !strings.Contains(p.Source, "\nmain: (): i32 ") {
				t.Errorf("%s/%s: no main", list, p.Name)
			}
			holds, fails := 0, 0
			for _, theorem := range p.Theorems {
				if !strings.Contains(p.Source, "\n"+theorem.Name+": theorem ") {
					t.Errorf("%s/%s: theorem %s is not in the source", list, p.Name, theorem.Name)
				}
				if theorem.Holds {
					holds++
				} else {
					fails++
				}
			}
			if holds == 0 || fails == 0 {
				t.Errorf("%s/%s: %d true theorems and %d false ones; each program has both", list, p.Name, holds, fails)
			}
			if list == "never" {
				continue
			}
			if p.Called != (p.Session != "") || p.Called != (len(p.Answers) == 3) {
				t.Errorf("%s/%s: called is %v, with a session of %d bytes and %d answers", list, p.Name, p.Called, len(p.Session), len(p.Answers))
			}
			if p.Called && (!strings.Contains(p.Source, "\ngives: theorem ") || !strings.Contains(p.Source, "\nmisses: theorem ")) {
				t.Errorf("%s/%s: the function is called and the program has no theorem over it, true and false", list, p.Name)
			}
			for _, line := range strings.Split(strings.TrimSuffix(p.Session, "\n"), "\n") {
				if strings.HasPrefix(line, " ") || line == "}" {
					t.Errorf("%s/%s: the session input holds a declaration over several lines: %q", list, p.Name, line)
				}
			}
		}
	}
}

// TestWritePrograms writes every program under the directory that
// OAK_NEVERFLOW_KEEP names, each list in a directory of its own with a
// manifest of what each program must give and the input of the session,
// for a run of the commands from outside the tree. It is skipped without
// the variable.
func TestWritePrograms(t *testing.T) {
	dir := os.Getenv("OAK_NEVERFLOW_KEEP")
	if dir == "" {
		t.Skip("OAK_NEVERFLOW_KEEP names no directory")
	}
	type theorem struct {
		Name  string `json:"name"`
		Holds bool   `json:"holds"`
	}
	type session struct {
		Path    string   `json:"path"`
		Answers []string `json:"answers"`
	}
	type entry struct {
		Name     string    `json:"name"`
		Producer string    `json:"producer,omitempty"`
		Place    string    `json:"place"`
		Kind     string    `json:"type"`
		About    string    `json:"about"`
		Path     string    `json:"path"`
		Value    int       `json:"value"`
		Theorems []theorem `json:"theorems"`
		Session  *session  `json:"session,omitempty"`
	}
	for list, programs := range lists() {
		under := filepath.Join(dir, list)
		if err := os.MkdirAll(under, 0o755); err != nil {
			t.Fatal(err)
		}
		manifest := make([]entry, 0, len(programs))
		for _, p := range programs {
			e := entry{Name: p.Name, Producer: p.Producer, Place: p.Place, Kind: p.Kind, About: p.About, Path: p.Name + ".oak", Value: p.Value}
			for _, th := range p.Theorems {
				e.Theorems = append(e.Theorems, theorem{th.Name, th.Holds})
			}
			if err := os.WriteFile(filepath.Join(under, e.Path), []byte(p.Source), 0o644); err != nil {
				t.Fatal(err)
			}
			if p.Session != "" {
				e.Session = &session{Path: p.Name + ".session", Answers: p.Answers}
				if err := os.WriteFile(filepath.Join(under, e.Session.Path), []byte(p.Session), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			manifest = append(manifest, e)
		}
		data, err := json.MarshalIndent(manifest, "", " ")
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(under, "manifest.json"), append(data, '\n'), 0o644); err != nil {
			t.Fatal(err)
		}
		t.Logf("%s: %d programs", list, len(programs))
	}
}
