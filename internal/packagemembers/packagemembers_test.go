package packagemembers

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestModulesHoldTheirRows holds every module to its row: a manifest, a
// root with a main, the declaration in the package the row says, with
// `pub` where the row says, and the rule's verdict for the way. Every
// thing stands every way, with `pub` and without, with the package as a
// directory and as a nested module, once as one file, and declared twice.
func TestModulesHoldTheirRows(t *testing.T) {
	modules := Modules()
	seen := map[string]bool{}
	byWay := map[string]int{}
	byThing := map[string]int{}
	for _, m := range modules {
		if seen[m.Name] {
			t.Errorf("%s: generated twice", m.Name)
		}
		seen[m.Name] = true
		byWay[m.Way]++
		byThing[m.Thing]++
		if !strings.HasPrefix(m.Files["oak.mod"], "module ") {
			t.Errorf("%s: no oak.mod", m.Name)
		}
		root := m.Files["main.oak"]
		if !strings.HasPrefix(root, "package main\n") || !strings.Contains(root, "\nmain: (): i32 = ") {
			t.Errorf("%s: the root is not a package main with a main", m.Name)
		}
		var all strings.Builder
		for path, text := range m.Files {
			if strings.HasSuffix(path, ".oak") {
				all.WriteString(text)
			}
		}
		text := all.String()
		if m.Way != Twice && m.Way != RootsOwn && m.Placement != OneFile {
			if pub := strings.Contains(text, "pub answer:") || strings.Contains(text, "pub Answer:") || strings.Contains(text, "pub VirtualIrq:") || strings.Contains(text, "pub Http:"); pub != m.Pub {
				t.Errorf("%s: the declaration is pub: %v, and the row says %v", m.Name, pub, m.Pub)
			}
		}
		want := true
		switch m.Way {
		case Unqualified, RootsOwn:
			want = false
		case Qualified, Selective, Opened:
			want = m.Pub
		}
		if m.Accepted != want || m.Value != 42 {
			t.Errorf("%s: accepted %v, want %v; value %d", m.Name, m.Accepted, want, m.Value)
		}
	}
	// A thing: one file; five ways as a directory, three with the root
	// over its nested module, five with a second nested module, each with
	// `pub` and without; and declared by the root over a package and over
	// a nested module. Five kinds of declaration, each twice in four
	// placements.
	for _, thing := range Things {
		want := 29
		switch thing.Name {
		case "function", "binding", "type", "protocol-function", "literals-function":
			want += 4
		}
		if byThing[thing.Name] != want {
			t.Errorf("%s: %d modules, want %d", thing.Name, byThing[thing.Name], want)
		}
	}
	if len(modules) != 223 || byWay[Twice] != 20 || byWay[RootsOwn] != 14 || byWay[Inside] != 7+7*2*3 {
		t.Errorf("%d modules, by way %v", len(modules), byWay)
	}
	t.Logf("%d modules: %v", len(modules), byWay)
}

// TestWriteModules writes every module under the directory that
// OAK_PACKAGEMEMBERS_DIR names, each under a directory of its name, with
// a manifest of what the rule gives each, for a run of the commands from
// outside the tree. It is skipped without the variable.
func TestWriteModules(t *testing.T) {
	dir := os.Getenv("OAK_PACKAGEMEMBERS_DIR")
	if dir == "" {
		t.Skip("OAK_PACKAGEMEMBERS_DIR names no directory")
	}
	type entry struct {
		Name      string   `json:"name"`
		Thing     string   `json:"thing"`
		Way       string   `json:"way"`
		Placement string   `json:"placement"`
		Pub       bool     `json:"pub"`
		Member    bool     `json:"member"`
		Accepted  bool     `json:"accepted"`
		Path      string   `json:"path"`
		Value     int      `json:"value"`
		Theorems  []string `json:"theorems"`
	}
	modules := Modules()
	manifest := make([]entry, 0, len(modules))
	for _, m := range modules {
		for path, text := range m.Files {
			full := filepath.Join(dir, m.Name, path)
			if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(full, []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		manifest = append(manifest, entry{Name: m.Name, Thing: m.Thing, Way: m.Way, Placement: m.Placement, Pub: m.Pub, Member: m.Member,
			Accepted: m.Accepted, Path: m.Name, Value: m.Value, Theorems: []string{}})
	}
	data, err := json.MarshalIndent(manifest, "", " ")
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "manifest.json"), append(data, '\n'), 0o644); err != nil {
		t.Fatal(err)
	}
	t.Logf("%d modules", len(modules))
}
