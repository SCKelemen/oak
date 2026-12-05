package tryshapes

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestProgramsAreDistinct holds the list to one program for a name, each
// with a `try`, a main, a theorem that holds and one that does not, and
// one verdict: accepted, refused at its `try` with a code and words, or
// refused for another reason.
func TestProgramsAreDistinct(t *testing.T) {
	programs := Programs()
	if len(programs) == 0 {
		t.Fatal("no programs")
	}
	seen := map[string]bool{}
	verdicts := map[string]int{}
	for _, p := range programs {
		if seen[p.Name] {
			t.Errorf("%s: generated twice", p.Name)
		}
		seen[p.Name] = true
		if p.Name != p.Shape+"."+p.Site {
			t.Errorf("%s: not named by its shape %q and its site %q", p.Name, p.Shape, p.Site)
		}
		if strings.Count(p.Source, "try ") != 1 {
			t.Errorf("%s: %d tries, want one", p.Name, strings.Count(p.Source, "try "))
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
		switch {
		case p.Other != "" && (p.Refused != "" || p.Says != ""):
			t.Errorf("%s: refused for another reason and at its try", p.Name)
		case (p.Refused == "") != (p.Says == ""):
			t.Errorf("%s: a refusal has a code and words: %q, %q", p.Name, p.Refused, p.Says)
		case p.Refused != "" && p.Refused != "OAK-M0401" && p.Refused != "OAK-M0402":
			t.Errorf("%s: refused with %s, which is no code of a try", p.Name, p.Refused)
		}
		verdicts[p.Refused+p.Other]++
	}
	for _, verdict := range []string{"", "OAK-M0401", "OAK-M0402"} {
		if verdicts[verdict] == 0 {
			t.Errorf("no program has the verdict %q", verdict)
		}
	}
}

// TestWritePrograms writes every program under the directory that
// OAK_TRYSHAPES_KEEP names, with a manifest of what each must give, for a
// run of the commands from outside the tree. It is skipped without the
// variable.
func TestWritePrograms(t *testing.T) {
	dir := os.Getenv("OAK_TRYSHAPES_KEEP")
	if dir == "" {
		t.Skip("OAK_TRYSHAPES_KEEP names no directory")
	}
	type theorem struct {
		Name  string `json:"name"`
		Holds bool   `json:"holds"`
	}
	type entry struct {
		Name     string    `json:"name"`
		Shape    string    `json:"shape"`
		Site     string    `json:"site"`
		About    string    `json:"about"`
		Path     string    `json:"path"`
		Value    int       `json:"value"`
		Refused  string    `json:"refused,omitempty"`
		Says     string    `json:"says,omitempty"`
		Other    string    `json:"other,omitempty"`
		Theorems []theorem `json:"theorems"`
	}
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	programs := Programs()
	manifest := make([]entry, 0, len(programs))
	for _, p := range programs {
		e := entry{Name: p.Name, Shape: p.Shape, Site: p.Site, About: p.About, Path: p.Name + ".oak", Value: p.Value, Refused: p.Refused, Says: p.Says, Other: p.Other}
		for _, th := range p.Theorems {
			e.Theorems = append(e.Theorems, theorem{th.Name, th.Holds})
		}
		if err := os.WriteFile(filepath.Join(dir, e.Path), []byte(p.Source), 0o644); err != nil {
			t.Fatal(err)
		}
		manifest = append(manifest, e)
	}
	data, err := json.MarshalIndent(manifest, "", " ")
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "manifest.json"), append(data, '\n'), 0o644); err != nil {
		t.Fatal(err)
	}
	t.Logf("%d programs", len(programs))
}
