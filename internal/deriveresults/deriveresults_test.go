package deriveresults

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// requested is the request each thing's rows hold.
var requested = map[string]string{
	"ordering":  " = derive.compare\n",
	"option":    " = derive.test_decode\n",
	"texterror": " = derive.format\n",
}

// TestModulesHoldTheirRows holds every module to its row: a manifest, a
// root with a main, the packages the row has where the placement puts
// them, and as many requests as the row says. Every row of an Ordering
// and of an Option stands with its packages as directories and as nested
// modules, every row of a TextError in its three placements, and each
// under both module paths.
func TestModulesHoldTheirRows(t *testing.T) {
	modules := Modules()
	seen := map[string]bool{}
	byThing := map[string]int{}
	placements := map[string]map[string]bool{}
	for _, m := range modules {
		if seen[m.Name] {
			t.Errorf("%s: generated twice", m.Name)
		}
		seen[m.Name] = true
		byThing[m.Thing]++
		key := m.Thing + "." + m.Row + "." + m.Sorts
		if placements[key] == nil {
			placements[key] = map[string]bool{}
		}
		placements[key][m.Placement] = true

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
		if got := strings.Count(all.String(), requested[m.Thing]); got != m.Requests || got == 0 {
			t.Errorf("%s: %d requests, and the row has %d", m.Name, got, m.Requests)
		}
		for _, pkg := range []struct{ name, kind string }{{"a", m.A}, {"m", m.M}, {"z", m.Z}} {
			_, directory := m.Files[pkg.name+"/"+pkg.name+".oak"]
			nested := strings.Contains(root, "\nmodule "+pkg.name+" {\n")
			switch {
			case pkg.kind == "":
				if directory || nested {
					t.Errorf("%s: a package %s the row does not have", m.Name, pkg.name)
				}
			case m.Placement == Packages || m.Placement == Directory:
				if !directory || nested {
					t.Errorf("%s: the package %s is no directory", m.Name, pkg.name)
				}
			case m.Placement == NestedModules || m.Placement == NestedModule:
				if directory || !nested {
					t.Errorf("%s: the package %s is no nested module", m.Name, pkg.name)
				}
			default:
				t.Errorf("%s: a package %s in the placement %s", m.Name, pkg.name, m.Placement)
			}
		}
		if m.Value != 42 || m.Refused > m.Requests {
			t.Errorf("%s: value %d, %d of %d requests refused", m.Name, m.Value, m.Refused, m.Requests)
		}
		if refused := m.Thing == "texterror" && m.Row == OwnText; refused != (m.Refused != 0) {
			t.Errorf("%s: %d requests refused", m.Name, m.Refused)
		}
	}
	for key, has := range placements {
		switch {
		case strings.HasPrefix(key, "texterror."):
			if len(has) != 3 || !has[Root] || !has[NestedModule] || !has[Directory] {
				t.Errorf("%s: placements %v, want the root, a nested module and a package", key, has)
			}
		case has[OneFile]:
			if len(has) != 1 {
				t.Errorf("%s: placements %v, want one file alone", key, has)
			}
		default:
			if len(has) != 2 || !has[Packages] || !has[NestedModules] {
				t.Errorf("%s: placements %v, want directories and nested modules", key, has)
			}
		}
	}
	// 19 rows of an Ordering, of which two are one file: 17 twice and 2
	// once, under two paths. An Option has no row of a nested type.
	if byThing["ordering"] != 72 || byThing["option"] != 68 || byThing["texterror"] != 24 {
		t.Errorf("modules by thing: %v", byThing)
	}
	t.Logf("%d modules: %v", len(modules), byThing)
}

// TestWriteModules writes every module under the directory that
// OAK_DERIVERESULTS_DIR names, each under a directory of its name, with a
// manifest of what each must give, for a run of the commands from outside
// the tree. It is skipped without the variable.
func TestWriteModules(t *testing.T) {
	dir := os.Getenv("OAK_DERIVERESULTS_DIR")
	if dir == "" {
		t.Skip("OAK_DERIVERESULTS_DIR names no directory")
	}
	type entry struct {
		Name      string   `json:"name"`
		Thing     string   `json:"thing"`
		Row       string   `json:"row"`
		Placement string   `json:"placement"`
		Sorts     string   `json:"sorts"`
		Path      string   `json:"path"`
		Value     int      `json:"value"`
		Requests  int      `json:"requests"`
		Refused   int      `json:"refused"`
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
		manifest = append(manifest, entry{Name: m.Name, Thing: m.Thing, Row: m.Row, Placement: m.Placement, Sorts: m.Sorts,
			Path: m.Name, Value: m.Value, Requests: m.Requests, Refused: m.Refused, Theorems: []string{}})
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
