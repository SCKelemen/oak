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
		at := placeOf(p.Place)
		if p.State == StateAbsent {
			// The program without the declaration is held to nothing.
			if strings.Contains(p.Source, "g[") || strings.Contains(p.Source, "g: (") || strings.Contains(p.Source, "g(") {
				t.Errorf("%s: declares or calls the template", p.Name)
			}
			continue
		}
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
		// A template of a body is indented; the control's begins a line.
		source := "\n" + p.Source
		if top := strings.Contains(source, "\ng[") || strings.Contains(source, "\ng: ("); top == at.local {
			t.Errorf("%s: the template is declared at package level: %v, and the place is %s", p.Name, top, p.Place)
		}
		if at.written && strings.Contains(p.Source, "g[") {
			t.Errorf("%s: the function written at the type declares a type parameter", p.Name)
		}
		if (p.Written != "") != (p.Place == PlaceBound && p.State == StateOnce) {
			t.Errorf("%s: names the program with the function written at the type %q", p.Name, p.Written)
		}
		if p.Written != "" {
			if written, listed := byName[p.Written]; !listed || written.Thing != p.Thing || written.State != p.State {
				t.Errorf("%s: the program with the function written at the type, %s, is not generated for the thing and the state", p.Name, p.Written)
			}
		}
		if (p.Absent != "") != (at.local && !at.written && p.Instances == 0) {
			t.Errorf("%s: names the program without the declaration %q; it has %d instances", p.Name, p.Absent, p.Instances)
		}
		if p.Absent != "" {
			absent, listed := byName[p.Absent]
			if !listed {
				t.Errorf("%s: the program without its declaration, %s, is not generated", p.Name, p.Absent)
				continue
			}
			// The two differ by the lines of the declaration alone.
			kept := map[string]int{}
			for _, line := range strings.Split(absent.Source, "\n") {
				kept[line]++
			}
			extra := 0
			for _, line := range strings.Split(p.Source, "\n") {
				if kept[line] > 0 {
					kept[line]--
				} else {
					extra++
				}
			}
			for line, n := range kept {
				if n != 0 {
					t.Errorf("%s: the program without the declaration has a line this one lacks: %q", p.Name, line)
				}
			}
			if extra == 0 {
				t.Errorf("%s: is the program without the declaration", p.Name)
			}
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
		Absent    string    `json:"absent,omitempty"`
		Written   string    `json:"written,omitempty"`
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
		e := entry{Name: p.Name, Thing: p.Thing, About: p.About, Place: p.Place, State: p.State, Control: p.Control, Absent: p.Absent, Written: p.Written,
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
