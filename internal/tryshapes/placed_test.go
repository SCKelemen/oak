package tryshapes

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// holdsItsProgram holds every module to the program it places: each line
// of the program stands in one file of the module, and the module has its
// manifest and a root with a main. It returns the modules by placement.
func holdsItsProgram(t *testing.T, placed []Module, programs []Program) map[string]int {
	t.Helper()
	sources := map[string]string{}
	for _, p := range programs {
		sources[p.Name] = p.Source
	}
	if len(placed) == 0 {
		t.Fatal("no modules")
	}
	seen := map[string]bool{}
	byPlacement := map[string]int{}
	for _, m := range placed {
		if seen[m.Name] {
			t.Errorf("%s: placed twice", m.Name)
		}
		seen[m.Name] = true
		byPlacement[m.Placement]++
		if m.Files["oak.mod"] == "" {
			t.Errorf("%s: no oak.mod", m.Name)
		}
		root := m.Files["main.oak"]
		if !strings.HasPrefix(root, "package main\n") || !strings.Contains(root, "\nmain: (): i32 ") {
			t.Errorf("%s: the root is not a package main with a main", m.Name)
		}
		var all strings.Builder
		for path, text := range m.Files {
			if strings.HasSuffix(path, ".oak") {
				all.WriteString(text)
			}
		}
		text := all.String()
		source, known := sources[m.Program]
		if !known {
			t.Errorf("%s: no program %s", m.Name, m.Program)
		}
		for _, line := range strings.Split(strings.TrimSuffix(source, "\n"), "\n") {
			want := line
			held := typeDeclaration.MatchString(line) && !strings.HasSuffix(line, besideItsProtocol)
			switch {
			case m.Placement == "package" && strings.HasPrefix(line, "main: (): i32"):
				want = "pub run" + strings.TrimPrefix(line, "main")
			case m.Placement == "nested-module" && strings.HasPrefix(line, "main: (): i32"):
				want = "  pub run" + strings.TrimPrefix(line, "main")
			case m.Placement == "nested-module" && line != "":
				want = "  " + line
			case strings.HasPrefix(m.Placement, "types-") && held:
				want = "pub " + line
			case m.Placement == "types-qualified":
				// The names of the program's types are written through
				// the alias: the line is held without them.
				continue
			}
			if line != "" && !strings.Contains(text, want+"\n") {
				t.Errorf("%s: the module does not hold the program's line %q", m.Name, want)
			}
		}
		if strings.Count(text, "try ") != strings.Count(source, "try ") {
			t.Errorf("%s: %d tries, and the program has %d", m.Name, strings.Count(text, "try "), strings.Count(source, "try "))
		}
	}
	for _, placement := range []string{"root", "root-beside-a-package", "package", "nested-module"} {
		if byPlacement[placement] != len(programs) {
			t.Errorf("every program stands as %s: %d of %d", placement, byPlacement[placement], len(programs))
		}
	}
	return byPlacement
}

// TestPlacedModulesHoldTheProgram holds every placement of the table to
// the program it places, and every way to at least one module.
func TestPlacedModulesHoldTheProgram(t *testing.T) {
	placed := Placed()
	byPlacement := holdsItsProgram(t, placed, Programs())
	for _, placement := range Placements {
		if byPlacement[placement] == 0 {
			t.Errorf("no module is placed as %s", placement)
		}
	}
	t.Logf("%d modules: %v", len(placed), byPlacement)
}

// TestTransitionsHoldTheProgram holds the programs of a fallible
// transition the same way: the program's own Result stands in all seven
// placements, with the protocol's resource beside the protocol, and the
// library's in the four that hold no type of the program apart.
func TestTransitionsHoldTheProgram(t *testing.T) {
	placed := Transitions()
	byPlacement := holdsItsProgram(t, placed, transitions())
	for _, m := range placed {
		own := strings.HasPrefix(m.Program, "transition-own-result.")
		if apart := strings.HasPrefix(m.Placement, "types-"); apart && !own {
			t.Errorf("%s: the library's Result is no type of the program to hold apart", m.Name)
		}
		if held := m.Files["m/m.oak"]; strings.HasPrefix(m.Placement, "types-") && (strings.Contains(held, "Segment") || !strings.Contains(held, "pub Result[A, E]: type = ")) {
			t.Errorf("%s: the package holds %q, want the program's Result alone", m.Name, held)
		}
		if m.Value != 42 || m.Refused != "" || m.Other != "" {
			t.Errorf("%s: a transition gives 42 in every placement", m.Name)
		}
	}
	if len(placed) != 22 || byPlacement["types-qualified"] != 2 {
		t.Errorf("%d modules, %v: want the two programs over the program's own Result seven ways and the two over the library's four ways", len(placed), byPlacement)
	}
}

// TestWritePlaced writes every module, of the table and of the
// transitions, under the directory that OAK_TRYSHAPES_PLACED names, each
// under a directory of its name, with a manifest of what each must give,
// for a run of the commands from outside the tree. It is skipped without
// the variable.
func TestWritePlaced(t *testing.T) {
	dir := os.Getenv("OAK_TRYSHAPES_PLACED")
	if dir == "" {
		t.Skip("OAK_TRYSHAPES_PLACED names no directory")
	}
	type theorem struct {
		Name  string `json:"name"`
		Holds bool   `json:"holds"`
	}
	type entry struct {
		Name      string    `json:"name"`
		Program   string    `json:"program"`
		Shape     string    `json:"shape"`
		Site      string    `json:"site"`
		Placement string    `json:"placement"`
		Path      string    `json:"path"`
		Value     int       `json:"value"`
		Refused   string    `json:"refused,omitempty"`
		Says      string    `json:"says,omitempty"`
		Other     string    `json:"other,omitempty"`
		Theorems  []theorem `json:"theorems"`
	}
	theorems := map[string][]theorem{}
	for _, p := range Programs() {
		for _, th := range p.Theorems {
			theorems[p.Name] = append(theorems[p.Name], theorem{th.Name, th.Holds})
		}
	}
	placed := append(Placed(), Transitions()...)
	manifest := make([]entry, 0, len(placed))
	for _, m := range placed {
		for path, text := range m.Files {
			full := filepath.Join(dir, m.Name, path)
			if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(full, []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		declared := theorems[m.Program]
		if declared == nil {
			// A transition declares none.
			declared = []theorem{}
		}
		manifest = append(manifest, entry{Name: m.Name, Program: m.Program, Shape: m.Shape, Site: m.Site, Placement: m.Placement,
			Path: m.Name, Value: m.Value, Refused: m.Refused, Says: m.Says, Other: m.Other, Theorems: declared})
	}
	data, err := json.MarshalIndent(manifest, "", " ")
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "manifest.json"), append(data, '\n'), 0o644); err != nil {
		t.Fatal(err)
	}
	t.Logf("%d modules", len(placed))
}
