package indexreading

import (
	"os"
	"strings"
	"testing"
)

// The table has a program of the index place for every binder under every
// kind of type, and each program differs from its twin in the one name.
func TestProgramsCoverEveryBinderAndKind(t *testing.T) {
	programs := Programs()
	seen := map[string]bool{}
	indexed := map[string]bool{}
	places := map[string]int{}
	rows := 0
	for _, p := range programs {
		if seen[p.ID] {
			t.Errorf("two programs are named %s", p.ID)
		}
		seen[p.ID] = true
		places[p.Place]++
		rows += len(p.Positions)
		if p.Place == Index {
			indexed[p.Binder+" "+p.Kind] = true
		}
		if KindDescriptions[p.Kind] == "" {
			t.Errorf("%s: the kind %s has no description", p.ID, p.Kind)
		}
		if BinderDescriptions[p.Binder] == "" {
			t.Errorf("%s: the binder %s has no description", p.ID, p.Binder)
		}
		if len(p.Positions) == 0 {
			t.Errorf("%s reads its value in no position", p.ID)
		}
		named, twin := p.Main(false), p.Main(true)
		if named == twin {
			t.Errorf("%s is its own twin", p.ID)
		}
		// The twin is the program but for the one name, in every file.
		for path, text := range p.Files(true) {
			want := p.Files(false)[strings.Replace(path, p.ID+".twin", p.ID, 1)]
			if strings.ReplaceAll(text, p.Apart, p.Shared) != want || p.Shared == "" || p.Apart == p.Shared {
				t.Errorf("%s: %s of the twin is not the program's with %s for %s", p.ID, path, p.Apart, p.Shared)
			}
		}
		for _, position := range p.Positions {
			for _, text := range []string{named, twin} {
				if !strings.Contains(text, "\nt_"+position+": ") || !strings.Contains(text, "\nth_"+position+": theorem ") {
					t.Errorf("%s has no function or no theorem of the position %s", p.ID, position)
				}
			}
		}
		if p.Packaged() != (len(p.Files(false)) == 3) || len(p.Files(false)) != len(p.Files(true)) {
			t.Errorf("%s: %d files, and %d of the twin", p.ID, len(p.Files(false)), len(p.Files(true)))
		}
	}
	for _, binder := range []string{"parameter", "local", "patternbinder", "field", "global"} {
		for _, k := range kinds {
			if !indexed[binder+" "+k.name] {
				t.Errorf("no program reads %s under %s", BinderDescriptions[binder], KindDescriptions[k.name])
			}
		}
	}
	for _, place := range []string{Index, Member, Value, FieldOf, Callee, Variant, Kernel} {
		if places[place] == 0 {
			t.Errorf("no program asks the place %s", place)
		}
	}
	t.Logf("%d programs and their twins, %d positions: %v", len(programs), rows, places)
}

// TestWritePrograms writes the programs of the table and their twins for
// the commands to run, with the list of them (manifest.tsv), to the
// directory OAK_INDEX_READING_WRITE names.
func TestWritePrograms(t *testing.T) {
	dir := os.Getenv("OAK_INDEX_READING_WRITE")
	if dir == "" {
		t.Skip("set OAK_INDEX_READING_WRITE to the directory the programs of the table go to")
	}
	programs := Programs()
	if err := Write(dir, programs); err != nil {
		t.Fatal(err)
	}
	t.Logf("%d programs and their twins written to %s", len(programs), dir)
}
