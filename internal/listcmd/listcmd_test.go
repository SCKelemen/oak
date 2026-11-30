package listcmd

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

// `oak list` for the standard library (docs/spec/115-tooling.md section 1,
// the row of `oak list`; review report cli-dx, finding 8: no command
// enumerated the embedded library). The command is run in this process,
// from the directory each case names.

// run runs `oak list` and returns its exit status, standard output and
// standard error.
func run(target string, asJSON, deps bool) (int, string, string) {
	var stdout, stderr bytes.Buffer
	code := list(&stdout, &stderr, target, asJSON, deps)
	return code, stdout.String(), stderr.String()
}

// demoModule writes a module with a root program and one package.
func demoModule(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	for name, text := range map[string]string{
		"oak.mod":            "module example.org/demo\noak 0.1.0\n",
		"main.oak":           "package main\n\nimport(\"example.org/demo/geometry\")\n\nmain: (): i32 = geometry.origin()\n",
		"geometry/point.oak": "package geometry\n\nimport(\"bytes\")\n\npub origin: (): i32 = 0\n\npub same: (a: []u8, b: []u8): Bool = bytes.equal(a, b)\n",
	} {
		path := filepath.Join(root, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return root
}

// libraryPackages is every package of the embedded standard library, in
// order.
func libraryPackages() []string {
	names := make([]string, 0, len(stdlib.Packages))
	for name := range stdlib.Packages {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// `oak list std` names every package of the standard library, once and in
// order, with its imports under it, from any directory: outside a module,
// at a module's root, and in one of its package directories. The re-run of
// the review found it exiting 1.
func TestStandardLibraryFromAnyDirectory(t *testing.T) {
	module := demoModule(t)
	want := libraryPackages()
	if len(want) < 50 {
		t.Fatalf("the embedded standard library has %d packages", len(want))
	}
	for _, dir := range []struct{ name, path string }{
		{"outside a module", t.TempDir()},
		{"a module's root", module},
		{"a package directory", filepath.Join(module, "geometry")},
	} {
		t.Run(dir.name, func(t *testing.T) {
			t.Chdir(dir.path)
			for _, target := range []string{"std", "std/..."} {
				code, out, errs := run(target, false, false)
				if code != 0 || errs != "" {
					t.Fatalf("oak list %s: exit %d\n%s", target, code, errs)
				}
				var listed []string
				imports := map[string][]string{}
				for _, line := range strings.Split(strings.TrimSuffix(out, "\n"), "\n") {
					if imported, ok := strings.CutPrefix(line, "\t"); ok {
						imports[listed[len(listed)-1]] = append(imports[listed[len(listed)-1]], imported)
						continue
					}
					listed = append(listed, line)
				}
				if strings.Join(listed, " ") != strings.Join(want, " ") {
					t.Errorf("oak list %s lists\n%v\nand the library's packages are\n%v", target, listed, want)
				}
				// bufio is written over bytes and stream; a package that
				// imports nothing has no line under it.
				if got := strings.Join(imports["bufio"], " "); got != "bytes stream" {
					t.Errorf("oak list %s: bufio imports %q, want bytes and stream", target, got)
				}
				if len(imports["bytes"]) != 0 {
					t.Errorf("oak list %s: bytes imports %v, want nothing", target, imports["bytes"])
				}
			}

			code, out, errs := run("std", true, false)
			if code != 0 || errs != "" {
				t.Fatalf("oak list --json std: exit %d\n%s", code, errs)
			}
			var entries []map[string]any
			if err := json.Unmarshal([]byte(out), &entries); err != nil {
				t.Fatalf("oak list --json std: %v\n%s", err, out)
			}
			if len(entries) != len(want) {
				t.Fatalf("oak list --json std has %d entries, and the library %d packages", len(entries), len(want))
			}
			for i, entry := range entries {
				if entry["path"] != want[i] || entry["module"] != "std" {
					t.Errorf("entry %d is %v, want the package %s of the module std", i, entry, want[i])
				}
				if _, has := entry["dir"]; has {
					t.Errorf("%s has a directory, and the library is embedded: %v", want[i], entry)
				}
				imported, isList := entry["imports"].([]any)
				if !isList {
					t.Errorf("%s has no list of imports: %v", want[i], entry)
				}
				for _, path := range imported {
					name, _ := path.(string)
					if _, library := stdlib.Packages[name]; !library && name != "std" && name != "testing" {
						t.Errorf("%s imports %q, which is neither a package of the library nor std or testing", want[i], name)
					}
				}
			}
		})
	}
}

// The name of one standard library package lists that package. A directory
// of the same name is a directory: it lists the module's package there.
func TestOneStandardLibraryPackage(t *testing.T) {
	module := demoModule(t)
	t.Chdir(module)
	if code, out, errs := run("bufio", false, false); code != 0 || out != "bufio\n\tbytes\n\tstream\n" {
		t.Errorf("oak list bufio: exit %d\n%s%s", code, out, errs)
	}
	code, out, errs := run("bytes", true, false)
	var entries []map[string]any
	if err := json.Unmarshal([]byte(out), &entries); code != 0 || err != nil || len(entries) != 1 || entries[0]["path"] != "bytes" || entries[0]["module"] != "std" {
		t.Errorf("oak list --json bytes: exit %d, %v\n%s%s", code, err, out, errs)
	}
	if err := os.Mkdir(filepath.Join(module, "bytes"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(module, "bytes", "b.oak"), []byte("package bytes\n\npub mine: (): i32 = 1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if code, out, errs := run("bytes", false, false); code != 0 || out != "example.org/demo/bytes\n" {
		t.Errorf("oak list bytes with a directory bytes: exit %d\n%s%s", code, out, errs)
	}
}

// A module's own listing names the standard library packages it reaches
// only with --deps, as packages of the module std, and `oak list std` is
// the same from inside it.
func TestModuleListingBesideTheStandardLibrary(t *testing.T) {
	module := demoModule(t)
	t.Chdir(module)
	if code, out, errs := run(".", false, false); code != 0 || out != "example.org/demo\n\texample.org/demo/geometry\nexample.org/demo/geometry\n\tbytes\n" {
		t.Errorf("oak list: exit %d\n%s%s", code, out, errs)
	}
	code, out, errs := run(".", true, true)
	var entries []map[string]any
	if err := json.Unmarshal([]byte(out), &entries); code != 0 || err != nil {
		t.Fatalf("oak list --json --deps: exit %d, %v\n%s%s", code, err, out, errs)
	}
	modules := map[string]any{}
	for _, entry := range entries {
		path, _ := entry["path"].(string)
		modules[path] = entry["module"]
	}
	if modules["bytes"] != "std" || modules["example.org/demo/geometry"] != "example.org/demo" {
		t.Errorf("oak list --json --deps: bytes is of the module %v and geometry of %v\n%s", modules["bytes"], modules["example.org/demo/geometry"], out)
	}
}
