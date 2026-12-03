package bodytemplates

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestProgramsAreDistinct holds the list to one program for each thing,
// place and state, each with its control in the list.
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
		if p.Name != p.Thing+"."+p.Place+"."+p.State {
			t.Errorf("%s: not named by its thing %q, place %q and state %q", p.Name, p.Thing, p.Place, p.State)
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
	}
	for _, p := range programs {
		control, listed := byName[p.Control]
		if !listed {
			t.Errorf("%s: its control %s is not generated", p.Name, p.Control)
			continue
		}
		if control.Control != control.Name {
			t.Errorf("%s: its control %s has a control of its own", p.Name, p.Control)
		}
		if control.State != p.State || control.Thing != p.Thing {
			t.Errorf("%s: its control %s is another thing or another state", p.Name, p.Control)
		}
		local := p.Place != PlacePackage && p.Place != PlacePackageReads
		// A template of a body is indented; the control's begins a line.
		source := "\n" + p.Source
		if declared := strings.Contains(source, "\ng[") || strings.Contains(source, "\ng: ("); declared == local {
			t.Errorf("%s: the template is declared at package level: %v, and the place is %s", p.Name, declared, p.Place)
		}
	}
}

// TestWritePrograms writes every program under the directory that
// OAK_BODYTEMPLATES_KEEP names, with a manifest of what each must give,
// for a run of the commands from outside the tree. It is skipped without
// the variable.
func TestWritePrograms(t *testing.T) {
	dir := os.Getenv("OAK_BODYTEMPLATES_KEEP")
	if dir == "" {
		t.Skip("OAK_BODYTEMPLATES_KEEP names no directory")
	}
	type entry struct {
		Name      string    `json:"name"`
		Thing     string    `json:"thing"`
		About     string    `json:"about"`
		Place     string    `json:"place"`
		State     string    `json:"state"`
		Control   string    `json:"control"`
		Path      string    `json:"path"`
		Value     int       `json:"value"`
		Instances int       `json:"instances"`
		Theorems  []Theorem `json:"theorems"`
	}
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	var manifest []entry
	for _, p := range Programs() {
		e := entry{Name: p.Name, Thing: p.Thing, About: p.About, Place: p.Place, State: p.State, Control: p.Control,
			Path: p.Name + ".oak", Value: p.Value, Instances: p.Instances, Theorems: p.Theorems}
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
