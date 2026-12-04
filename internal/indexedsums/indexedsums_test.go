package indexedsums

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestProgramsAreDistinct holds the list to one program for each shape
// and kind of match, each with a value and its theorems.
func TestProgramsAreDistinct(t *testing.T) {
	programs := Programs()
	if len(programs) == 0 {
		t.Fatal("no programs")
	}
	seen := map[string]bool{}
	for _, p := range programs {
		if seen[p.Name] {
			t.Errorf("%s: generated twice", p.Name)
		}
		seen[p.Name] = true
		if p.Name != p.Shape+"."+p.Match {
			t.Errorf("%s: not named by its shape %q and match %q", p.Name, p.Shape, p.Match)
		}
		source := p.Source()
		if source == "" || !strings.Contains(source, "main: (): i32") {
			t.Errorf("%s: no main", p.Name)
		}
		if p.Module != (p.Files["oak.mod"] != "") {
			t.Errorf("%s: a module directory has an oak.mod, and nothing else has", p.Name)
		}
		if p.Value <= 40 || p.Value > 255 {
			t.Errorf("%s: value %d is not an exit status that says how many values were built", p.Name, p.Value)
		}
		holds, fails := 0, 0
		for _, theorem := range p.Theorems {
			if !strings.Contains(source, "\n"+theorem.Name+": theorem ") {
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
		if len(p.Instances) == 0 {
			t.Errorf("%s: names no instance", p.Name)
		}
	}
}

// TestInstancesExcludeByTheirResults pins the generator's reading of
// docs/spec/30-adts-patterns.md section 9 on the declarations it writes.
func TestInstancesExcludeByTheirResults(t *testing.T) {
	excluded := func(inst Instance) string {
		var names []string
		for _, v := range inst.Variants {
			if v.Excluded {
				names = append(names, v.Name)
			}
		}
		return strings.Join(names, " ")
	}
	for _, c := range []struct {
		inst Instance
		want string
	}{
		{two.instance("", "i64"), "Flag"},
		{three.instance("", "i64"), "Flag"},
		{three.instance("", "Bool"), "Int"},
		{three.instance("", "u8"), "Int Flag"},
		{rel.instance("", "i64", "i64"), "Mixed Left"},
		{rel.instance("", "i64", "Bool"), "Same Twice"},
		{rel.instance("", "u8", "i64"), "Same Mixed Left Twice"},
	} {
		if got := excluded(c.inst); got != c.want {
			t.Errorf("%s excludes %q, want %q", c.inst.Type, got, c.want)
		}
	}
}

// TestWritePrograms writes every program under the directory that
// OAK_INDEXEDSUMS_KEEP names, with a manifest of what each must give, for
// a run of the lanes from outside the tree. It is skipped without the
// variable.
func TestWritePrograms(t *testing.T) {
	dir := os.Getenv("OAK_INDEXEDSUMS_KEEP")
	if dir == "" {
		t.Skip("OAK_INDEXEDSUMS_KEEP names no directory")
	}
	type entry struct {
		Name      string     `json:"name"`
		Shape     string     `json:"shape"`
		Match     string     `json:"match"`
		Path      string     `json:"path"`
		Module    bool       `json:"module"`
		Value     int        `json:"value"`
		Theorems  []Theorem  `json:"theorems"`
		Instances []Instance `json:"instances"`
	}
	var manifest []entry
	for _, p := range Programs() {
		e := entry{Name: p.Name, Shape: p.Shape, Match: p.Match, Module: p.Module, Value: p.Value, Theorems: p.Theorems, Instances: p.Instances}
		if p.Module {
			e.Path = p.Name
			for name, text := range p.Files {
				path := filepath.Join(dir, p.Name, name)
				if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
		} else {
			e.Path = p.Name + ".oak"
			if err := os.MkdirAll(dir, 0o755); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(filepath.Join(dir, e.Path), []byte(p.Source()), 0o644); err != nil {
				t.Fatal(err)
			}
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
