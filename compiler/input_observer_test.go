package compiler

import (
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"
)

// A compilation tells its observer every file it reads from the disk
// while it loads its program, and what each is to it: the sources of the
// root package and of the packages it imports, the manifest, and the
// object a manifest links (WithInputObserver). A command that writes
// files holds the paths it writes to these, and asks for them this way so
// that it loads its program once (docs/spec/115-tooling.md section 1b).
func TestInputObserverIsToldWhatALoadReads(t *testing.T) {
	dir := t.TempDir()
	if resolved, err := filepath.EvalSymlinks(dir); err == nil {
		dir = resolved
	}
	for name, text := range map[string]string{
		"oak.mod":    "module example.com/over\noak 0.1.0\nlink lib/libx.a\n",
		"p.oak":      "package main\n\nimport(\"example.com/over/util\")\n\nmain: (): i32 = util.zero()\n",
		"q.oak":      "package main\n\nhelper: (): i32 = 1\n",
		"util/u.oak": "package util\n\npub zero: (): i32 = 0\n",
		"lib/libx.a": "!<arch>\n",
		"notes.txt":  "no file of the program\n",
		"p_test.oak": "import(testing)\n",
	} {
		file := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	told := map[string]InputKind{}
	observe := func(kind InputKind, path string) {
		if !filepath.IsAbs(path) {
			t.Errorf("the observer was told %q, which is not an absolute path", path)
		}
		told[path] = kind
	}
	tree, err := New().WithPackageDir(dir).WithInputObserver(observe).Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]InputKind{
		filepath.Join(dir, "oak.mod"):    InputManifest,
		filepath.Join(dir, "p.oak"):      InputSource,
		filepath.Join(dir, "q.oak"):      InputSource,
		filepath.Join(dir, "util/u.oak"): InputSource,
		filepath.Join(dir, "lib/libx.a"): InputLinked,
	}
	for path, kind := range want {
		if got, ok := told[path]; !ok || got != kind {
			t.Errorf("%s: told %v (%v), want kind %d", path, got, ok, kind)
		}
	}
	for path := range told {
		if _, ok := want[path]; !ok {
			t.Errorf("the observer was told %s, which the program does not read", path)
		}
	}
	// What it is told while it loads is what the loaded program records.
	var files []string
	for path, kind := range told {
		if kind != InputLinked {
			files = append(files, path)
		}
	}
	sort.Strings(files)
	if got := strings.Join(tree.Modules.SourceFiles, "\n"); got != strings.Join(files, "\n") {
		t.Errorf("the loader records\n%s\nand the observer was told\n%s", got, strings.Join(files, "\n"))
	}

	// One file given alone is the root package of that file: the file,
	// and the manifest above it, not the file beside it.
	told = map[string]InputKind{}
	source, err := os.ReadFile(filepath.Join(dir, "q.oak"))
	if err != nil {
		t.Fatal(err)
	}
	if _, err := New().WithFile(filepath.Join(dir, "q.oak"), string(source)).WithInputObserver(observe).Parse().Get(); err != nil {
		t.Fatal(err)
	}
	if _, ok := told[filepath.Join(dir, "q.oak")]; !ok {
		t.Errorf("a file given alone is not among what its load reads: %v", told)
	}
	if _, ok := told[filepath.Join(dir, "p.oak")]; ok {
		t.Errorf("the file beside a file given alone is among what its load reads: %v", told)
	}

	// A compilation of one text loads nothing and tells nothing.
	told = map[string]InputKind{}
	if _, err := New().WithSource(filepath.Join(dir, "q.oak"), string(source)).WithInputObserver(observe).Parse().Get(); err != nil {
		t.Fatal(err)
	}
	if len(told) != 0 {
		t.Errorf("a compilation of one text told its observer of %v", told)
	}
}
