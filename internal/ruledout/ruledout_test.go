package ruledout

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestProgramsAreDistinct holds the list to one program for each body and
// place, each with its control in the list, and each place but the
// control to an arm the analysis reports.
func TestProgramsAreDistinct(t *testing.T) {
	programs := Programs()
	if len(programs) == 0 {
		t.Fatal("no programs")
	}
	byName := map[string]Program{}
	for _, p := range programs {
		if _, twice := byName[p.Name]; twice {
			t.Errorf("%s: generated twice", p.Name)
		}
		byName[p.Name] = p
		if p.Name != p.Body+"."+p.Place {
			t.Errorf("%s: not named by its body %q and its place %q", p.Name, p.Body, p.Place)
		}
		if !strings.Contains(p.Source, "\nmain: (): i32 ") {
			t.Errorf("%s: no main", p.Name)
		}
		holds, fails := 0, 0
		for _, theorem := range p.Theorems {
			if !strings.Contains(p.Source, "\n"+theorem.Name+": theorem ") {
				t.Errorf("%s: theorem %s is not in the source", p.Name, theorem.Name)
			}
			if theorem.Holds {
				holds++
			} else {
				fails++
			}
		}
		if holds == 0 || fails == 0 {
			t.Errorf("%s: %d true theorems and %d false ones; each program has both", p.Name, holds, fails)
		}
		if (p.Warning == "") != (p.Place == PlaceChecked) {
			t.Errorf("%s: the arm is reported with %q in the place %s", p.Name, p.Warning, p.Place)
		}
		if p.Refused != "" && p.Holds != "" {
			t.Errorf("%s: a body that is refused has no emitted form to hold", p.Name)
		}
	}
	for _, p := range programs {
		control, listed := byName[p.Control]
		if !listed {
			t.Errorf("%s: its control %s is not generated", p.Name, p.Control)
			continue
		}
		if control.Control != control.Name || control.Place != PlaceChecked || control.Body != p.Body {
			t.Errorf("%s: its control %s is no control of the body", p.Name, p.Control)
		}
		if control.Refused != p.Refused {
			t.Errorf("%s: refused with %q and its control with %q", p.Name, p.Refused, control.Refused)
		}
	}
}

// TestWritePrograms writes every program under the directory that
// OAK_RULEDOUT_KEEP names, with a manifest of what each must give, for a
// run of the commands from outside the tree. It is skipped without the
// variable.
func TestWritePrograms(t *testing.T) {
	dir := os.Getenv("OAK_RULEDOUT_KEEP")
	if dir == "" {
		t.Skip("OAK_RULEDOUT_KEEP names no directory")
	}
	type entry struct {
		Name     string    `json:"name"`
		Body     string    `json:"body"`
		About    string    `json:"about"`
		Place    string    `json:"place"`
		Control  string    `json:"control"`
		Warning  string    `json:"warning,omitempty"`
		Refused  string    `json:"refused,omitempty"`
		Holds    string    `json:"holds,omitempty"`
		Path     string    `json:"path"`
		Value    int       `json:"value"`
		Theorems []Theorem `json:"theorems"`
	}
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	var manifest []entry
	for _, p := range Programs() {
		e := entry{Name: p.Name, Body: p.Body, About: p.About, Place: p.Place, Control: p.Control, Warning: p.Warning,
			Refused: p.Refused, Holds: p.Holds, Path: p.Name + ".oak", Value: p.Value, Theorems: p.Theorems}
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
