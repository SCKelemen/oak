package listcmd

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// `oak list` in a module that holds a generic package
// (docs/spec/115-tooling.md section 1, "Generic packages"). The command
// loads each package of the module as a root to read its imports, and a
// generic package is no root (OAK-M0305): the listing failed for every
// module that holds one. It is listed from its source now, as a standard
// library package is.

// writeModule writes a module and returns its directory.
func writeModule(t *testing.T, files map[string]string) string {
	t.Helper()
	root := t.TempDir()
	for name, text := range files {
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

const genericLeftOut = " is a generic package and is left out: it is built where a package imports it with arguments (docs/spec/83-modules.md section 6.7)\n"

// A generic package is listed with its path, its directory, its module and
// the imports its files write, without the bootstrap imports; the instance
// a package of the module makes is listed under its own path, without a
// directory, with the imports the build gave it.
func TestGenericPackageIsListedFromItsSource(t *testing.T) {
	extra := writeModule(t, map[string]string{
		"oak.mod":         "module example.com/extra\noak 0.1.0\nversion 1.0.0\n",
		"thing/thing.oak": "package thing\n\npub four: (): u32 = u32(4)\n",
	})
	module := writeModule(t, map[string]string{
		"oak.mod":     "module example.com/generic\noak 0.1.0\nrequire example.com/extra 1.0.0\nreplace example.com/extra => " + extra + "\n",
		"main.oak":    "package main\n\nimport(\"example.com/generic/geo\")\nbytes := import(\"example.com/generic/pair\")[u8]\n\nmain: (): i32 = geo.sum(20, 22) - 41 - i32_bits_u32(bytes.one())\n",
		"geo/geo.oak": "package geo\n\npub sum: (x: i32, y: i32): i32 = x + y\n",
		"pair/a.oak":  "package pair[T]\n\nimport(std)\nimport(\"example.com/generic/geo\")\n\npub Pair: type = struct { first: T, second: T }\npub one: (): u32 = u32(1)\npub three: (): i32 = geo.sum(1, 2)\n",
		"pair/b.oak":  "package pair[T]\n\nimport(\"bytes\")\n\npub same: (a: []u8, b: []u8): Bool = bytes.equal(a, b)\n",
		// No package of the module imports this one, so no build reaches
		// what only it imports.
		"lonely/lonely.oak": "package lonely[T]\n\nimport(\"example.com/extra/thing\")\n\npub four: (): u32 = thing.four()\n",
	})
	t.Chdir(module)
	const plain = "example.com/generic\n" +
		"\texample.com/generic/geo\n" +
		"\texample.com/generic/pair@u8\n" +
		"example.com/generic/geo\n" +
		"example.com/generic/lonely\n" +
		"\texample.com/extra/thing\n" +
		"example.com/generic/pair\n" +
		"\tbytes\n" +
		"\texample.com/generic/geo\n" +
		"example.com/generic/pair@u8\n" +
		"\tbytes\n" +
		"\texample.com/generic/geo\n"
	if code, stdout, stderr := run(".", false, false); code != 0 || stdout != plain || stderr != "" {
		t.Errorf("oak list: exit %d\n%s%s\nwant:\n%s", code, stdout, stderr, plain)
	}
	if code, stdout, stderr := run("./...", false, false); code != 0 || stdout != plain || stderr != "" {
		t.Errorf("oak list ./...: exit %d\n%s%s\nwant:\n%s", code, stdout, stderr, plain)
	}
	// With --deps the listing gains what the builds reach: the library
	// package the instance imports. No build reaches the package that only
	// the generic package nothing instantiates imports, so it is named as
	// an import and has no entry.
	code, stdout, stderr := run(".", false, true)
	if code != 0 || stderr != "" || !strings.Contains("\n"+stdout, "\nbytes\n") || !strings.HasSuffix(stdout, plain) || strings.Contains("\n"+stdout, "\nexample.com/extra/thing\n") {
		t.Errorf("oak list --deps: exit %d\n%s%s", code, stdout, stderr)
	}
	for _, target := range []string{"pair", "./pair/..."} {
		if code, stdout, stderr := run(target, false, false); code != 0 || stdout != "example.com/generic/pair\n\tbytes\n\texample.com/generic/geo\n" || stderr != "" {
			t.Errorf("oak list %s: exit %d\n%s%s", target, code, stdout, stderr)
		}
	}
	code, stdout, stderr = run("pair", true, false)
	want := "[\n  {\n    \"path\": \"example.com/generic/pair\",\n    \"dir\": \"" + filepath.Join(module, "pair") + "\",\n    \"module\": \"example.com/generic\",\n    \"imports\": [\n      \"bytes\",\n      \"example.com/generic/geo\"\n    ]\n  }\n]\n"
	if code != 0 || stdout != want || stderr != "" {
		t.Errorf("oak list --json pair: exit %d\n%s%s\nwant:\n%s", code, stdout, stderr, want)
	}
	// The instance has no directory of its own.
	code, stdout, stderr = run(".", true, false)
	instance := "  {\n    \"path\": \"example.com/generic/pair@u8\",\n    \"module\": \"example.com/generic\",\n    \"imports\": [\n      \"bytes\",\n      \"example.com/generic/geo\"\n    ]\n  }\n]\n"
	if code != 0 || stderr != "" || !strings.HasSuffix(stdout, instance) {
		t.Errorf("oak list --json: exit %d\n%s%s\nwant it to end:\n%s", code, stdout, stderr, instance)
	}
}

// Where the source of a generic package does not say what it imports, the
// package is left out of the listing and a line says so: an import with
// arguments names an instance, and a nested module is a package of its
// own, and a build makes both. The rest is listed and the status is 0.
func TestGenericPackageTheSourceDoesNotListIsLeftOut(t *testing.T) {
	module := writeModule(t, map[string]string{
		"oak.mod":           "module example.com/generic\noak 0.1.0\n",
		"main.oak":          "package main\n\nmain: (): i32 = 0\n",
		"pair/pair.oak":     "package pair[T]\n\npub one: (): u32 = u32(1)\n",
		"outer/outer.oak":   "package outer[T]\n\nitems := import(\"example.com/generic/pair\")[u8]\n\npub one: (): u32 = items.one()\n",
		"nested/nested.oak": "package nested[T]\n\nmodule part {\n  pub one: (): u32 = u32(1)\n}\n\npub one: (): u32 = part.one()\n",
	})
	t.Chdir(module)
	code, stdout, stderr := run(".", false, false)
	wantErr := "oak list: example.com/generic/nested (nested)" + genericLeftOut + "oak list: example.com/generic/outer (outer)" + genericLeftOut
	if code != 0 || stdout != "example.com/generic\nexample.com/generic/pair\n" || stderr != wantErr {
		t.Errorf("oak list: exit %d\n%s%s\nwant the two left out:\n%s", code, stdout, stderr, wantErr)
	}
	if code, stdout, stderr := run("outer", false, false); code != 0 || stdout != "" || stderr != "oak list: example.com/generic/outer (outer)"+genericLeftOut {
		t.Errorf("oak list outer: exit %d\n%s%s", code, stdout, stderr)
	}
	if code, stdout, stderr := run("pair", false, false); code != 0 || stdout != "example.com/generic/pair\n" || stderr != "" {
		t.Errorf("oak list pair: exit %d\n%s%s", code, stdout, stderr)
	}
}

// The root package of a module can be the generic one. An instance of it
// is `module@arguments`, which is no path under the module's, and it is a
// package of the module all the same: the plain listing shows it, as it
// shows an instance of any other package of the module.
func TestInstanceOfTheRootPackageIsAPackageOfTheModule(t *testing.T) {
	module := writeModule(t, map[string]string{
		"oak.mod":      "module example.com/rootgen\noak 0.1.0\n",
		"rootgen.oak":  "package rootgen[T]\n\npub one: (): u32 = u32(1)\n",
		"cmd/main.oak": "package main\n\nbytes := import(\"example.com/rootgen\")[u8]\n\nmain: (): i32 = 41 + i32_bits_u32(bytes.one())\n",
	})
	t.Chdir(module)
	const want = "example.com/rootgen\nexample.com/rootgen/cmd\n\texample.com/rootgen@u8\nexample.com/rootgen@u8\n"
	for _, deps := range []bool{false, true} {
		if code, stdout, stderr := run(".", false, deps); code != 0 || stdout != want || stderr != "" {
			t.Errorf("oak list (deps %v): exit %d\n%s%s\nwant:\n%s", deps, code, stdout, stderr, want)
		}
	}
}

// A package that does not parse is no generic package for the listing: it
// is loaded as any other, and the listing fails with its syntax error as
// it did.
func TestGenericPackageThatDoesNotParseFailsTheListing(t *testing.T) {
	module := writeModule(t, map[string]string{
		"oak.mod":       "module example.com/generic\noak 0.1.0\n",
		"main.oak":      "package main\n\nmain: (): i32 = 0\n",
		"pair/pair.oak": "package pair[T]\n\npub one: (): u32 = u32(1\n",
	})
	t.Chdir(module)
	code, stdout, stderr := run(".", false, false)
	if code != 1 || stdout != "" || !strings.HasPrefix(stderr, "oak list: example.com/generic/pair: ") || strings.Contains(stderr, "left out") || strings.Contains(stderr, "OAK-M0305") {
		t.Errorf("oak list: exit %d\n%s%s", code, stdout, stderr)
	}
}
