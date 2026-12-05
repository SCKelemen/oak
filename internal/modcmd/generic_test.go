package modcmd

import (
	"archive/tar"
	"bytes"
	"compress/gzip"
	"io"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"
)

// The `oak mod` subcommands that build each package of a module as a root,
// in a module that holds a generic package (docs/spec/115-tooling.md
// section 1, "Generic packages"; docs/spec/82-package-semver.md sections 6
// and 8). A generic package is a template and no root of a build
// (OAK-M0305), and each of these refused the whole module for holding one.
// The subcommands are run in this process.

// tree writes files under a new directory and returns it.
func tree(t *testing.T, files map[string]string) string {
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

const (
	geoSource  = "package geo\n\npub Point: type = struct { x: i32, y: i32 }\npub sum: (p: Point): i32 = p.x + p.y\n"
	pairSource = "package pair[T]\n\npub Pair: type = struct { first: T, second: T }\npub one: (): u32 = u32(1)\n"
	leftOut    = " is a generic package and is left out: it is built where a package imports it with arguments (docs/spec/83-modules.md section 6.7)\n"
)

// genericModule is a program, a package beside it and a generic package
// the program imports with an argument; plainModule is the same module
// without the generic package.
func genericModule(t *testing.T) string {
	return tree(t, map[string]string{
		"oak.mod":       "module example.com/generic\noak 0.1.0\nversion 0.1.0\n",
		"main.oak":      "package main\n\nimport(\"example.com/generic/geo\")\nbytes := import(\"example.com/generic/pair\")[u8]\n\nmain: (): i32 = geo.sum(geo.Point { x: 20, y: 22 }) - 41 - i32_bits_u32(bytes.one())\n",
		"geo/geo.oak":   geoSource,
		"pair/pair.oak": pairSource,
	})
}

func plainModule(t *testing.T) string {
	return tree(t, map[string]string{
		"oak.mod":     "module example.com/generic\noak 0.1.0\nversion 0.1.0\n",
		"main.oak":    "package main\n\nimport(\"example.com/generic/geo\")\n\nmain: (): i32 = geo.sum(geo.Point { x: 20, y: 22 }) - 42\n",
		"geo/geo.oak": geoSource,
	})
}

// streams runs a subcommand and returns its status and its two streams.
func streams(run func(stdout, stderr io.Writer) int) (int, string, string) {
	var stdout, stderr bytes.Buffer
	code := run(&stdout, &stderr)
	return code, stdout.String(), stderr.String()
}

// The snapshot of a module that holds a generic package is the snapshot of
// the module without it, and each subcommand that makes one names the
// package it left out, under its own name.
func TestSnapshotSubcommandsLeaveAGenericPackageOut(t *testing.T) {
	generic, plain := genericModule(t), plainModule(t)
	t.Chdir(generic)
	line := func(command string) string {
		return command + ": example.com/generic/pair (pair)" + leftOut
	}
	_, want, _ := streams(func(stdout, stderr io.Writer) int { return api(stdout, stderr, plain) })
	code, stdout, stderr := streams(func(stdout, stderr io.Writer) int { return api(stdout, stderr, ".") })
	if code != 0 || stdout != want || stderr != line("oak mod api") {
		t.Errorf("oak mod api: exit %d\n%s%s\nwant the snapshot of the module without the generic package:\n%s", code, stdout, stderr, want)
	}
	if strings.Contains(stdout, "pair") {
		t.Errorf("the snapshot names the generic package or an instance of it:\n%s", stdout)
	}
	previous := filepath.Join(t.TempDir(), "previous.json")
	if err := os.WriteFile(previous, []byte(want), 0o644); err != nil {
		t.Fatal(err)
	}
	code, stdout, stderr = streams(func(stdout, stderr io.Writer) int { return diff(stdout, stderr, previous, ".", false) })
	if code != 0 || stdout != "required change: patch; required version: 0.1.1\n" || stderr != line("oak mod diff") {
		t.Errorf("oak mod diff: exit %d\n%s%s", code, stdout, stderr)
	}
	code, stdout, stderr = streams(func(stdout, stderr io.Writer) int { return diff(stdout, stderr, previous, ".", true) })
	if code != 1 || stdout != "required change: patch; required version: 0.1.1\n" || stderr != line("oak mod bump")+"oak mod bump: patch API change requires version 0.1.1; declared 0.1.0\n" {
		t.Errorf("oak mod bump: exit %d\n%s%s", code, stdout, stderr)
	}
	// Two snapshot files are compared as they are: nothing is built, and
	// nothing is left out.
	code, stdout, stderr = streams(func(stdout, stderr io.Writer) int { return diff(stdout, stderr, previous, previous, false) })
	if code != 0 || stderr != "" {
		t.Errorf("oak mod diff of two snapshot files: exit %d\n%s%s", code, stdout, stderr)
	}
	// From another directory the line names the package's directory whole.
	t.Chdir(t.TempDir())
	code, _, stderr = streams(func(stdout, stderr io.Writer) int { return api(stdout, stderr, generic) })
	if code != 0 || stderr != "oak mod api: example.com/generic/pair ("+filepath.Join(generic, "pair")+")"+leftOut {
		t.Errorf("oak mod api of a module elsewhere: exit %d\n%s", code, stderr)
	}
}

// A snapshot says nothing of a generic package, so a change to one is not
// classified: a package that becomes generic counts as removed, one that
// stops being generic as added, and a change inside one moves no level
// (docs/spec/82-package-semver.md section 6).
func TestGenericPackageIsNotClassified(t *testing.T) {
	const manifest = "module example.com/lib\noak 0.1.0\nversion 1.0.0\n"
	plain := tree(t, map[string]string{"oak.mod": manifest, "pair/pair.oak": "package pair\n\npub one: (): u32 = u32(1)\n"})
	generic := tree(t, map[string]string{"oak.mod": manifest, "pair/pair.oak": pairSource})
	changed := tree(t, map[string]string{"oak.mod": manifest, "pair/pair.oak": "package pair[T, N: u32]\n\npub two: (): u32 = N\n"})
	snapshot := func(dir string) string {
		t.Helper()
		code, stdout, stderr := streams(func(stdout, stderr io.Writer) int { return api(stdout, stderr, dir) })
		if code != 0 {
			t.Fatalf("oak mod api %s: exit %d\n%s", dir, code, stderr)
		}
		file := filepath.Join(t.TempDir(), "api.json")
		if err := os.WriteFile(file, []byte(stdout), 0o644); err != nil {
			t.Fatal(err)
		}
		return file
	}
	for _, c := range []struct {
		name          string
		previous, now string
		want          string
	}{
		{"a package becomes generic", snapshot(plain), generic, "example.com/lib/pair: package removed (major)\nrequired change: major; required version: 2.0.0\n"},
		{"a package stops being generic", snapshot(generic), plain, "example.com/lib/pair: package added (minor)\nrequired change: minor; required version: 1.1.0\n"},
		{"a generic package changes its parameters and its exports", snapshot(generic), changed, "required change: patch; required version: 1.0.1\n"},
	} {
		code, stdout, _ := streams(func(stdout, stderr io.Writer) int { return diff(stdout, stderr, c.previous, c.now, false) })
		if code != 0 || stdout != c.want {
			t.Errorf("%s: exit %d\n%s\nwant:\n%s", c.name, code, stdout, c.want)
		}
	}
}

// `oak mod pack` of a module that holds a generic package writes the
// archive: its api.json is the snapshot without the package, and the
// package's source is in it.
func TestPackCarriesAGenericPackage(t *testing.T) {
	generic := genericModule(t)
	t.Chdir(generic)
	output := filepath.Join(t.TempDir(), "generic.tar.gz")
	code, stdout, stderr := streams(func(stdout, stderr io.Writer) int { return pack(stdout, stderr, ".", output, "", "<url>") })
	if code != 0 || !strings.Contains(stdout, " bytes, 2 packages)\nrequire example.com/generic 0.1.0 <url> sha256:") || stderr != "oak mod pack: example.com/generic/pair (pair)"+leftOut {
		t.Fatalf("oak mod pack: exit %d\n%s%s", code, stdout, stderr)
	}
	members := map[string]string{}
	file, err := os.Open(output)
	if err != nil {
		t.Fatal(err)
	}
	defer file.Close()
	unzipped, err := gzip.NewReader(file)
	if err != nil {
		t.Fatal(err)
	}
	archive := tar.NewReader(unzipped)
	for {
		header, err := archive.Next()
		if err == io.EOF {
			break
		}
		if err != nil {
			t.Fatal(err)
		}
		if header.Typeflag != tar.TypeReg {
			continue
		}
		text, err := io.ReadAll(archive)
		if err != nil {
			t.Fatal(err)
		}
		members[header.Name] = string(text)
	}
	var names []string
	for name := range members {
		names = append(names, name)
	}
	sort.Strings(names)
	if got, want := strings.Join(names, " "), "generic-0.1.0/api.json generic-0.1.0/geo/geo.oak generic-0.1.0/main.oak generic-0.1.0/oak.mod generic-0.1.0/pair/pair.oak"; got != want {
		t.Errorf("the archive holds %s, want %s", got, want)
	}
	if members["generic-0.1.0/pair/pair.oak"] != pairSource {
		t.Errorf("the generic package's source in the archive:\n%s", members["generic-0.1.0/pair/pair.oak"])
	}
	if api := members["generic-0.1.0/api.json"]; strings.Contains(api, "pair") || !strings.Contains(api, `"example.com/generic/geo"`) {
		t.Errorf("api.json of the archive:\n%s", api)
	}
}

// `oak mod why` reads the imports of each package of the module but the
// generic ones, which it names. An import of a generic package with
// arguments is an import of that package: the edge names the instance,
// `path@arguments`, and the command said that no package imports the
// generic package where one imports it with arguments, for a generic
// package of a dependency before this change and for one of the module
// with it.
func TestWhyFindsTheImportOfAGenericPackage(t *testing.T) {
	lib := tree(t, map[string]string{
		"oak.mod":         "module example.com/lib\noak 0.1.0\nversion 1.0.0\n",
		"plain/plain.oak": "package plain\n\npub two: (): u32 = u32(2)\n",
		"pair/pair.oak":   pairSource,
	})
	app := tree(t, map[string]string{
		"oak.mod":       "module example.com/app\noak 0.1.0\nrequire example.com/lib 1.0.0\nreplace example.com/lib => " + lib + "\n",
		"main.oak":      "package main\n\nimport(\"example.com/lib/plain\")\nbytes := import(\"example.com/lib/pair\")[u8]\nown := import(\"example.com/app/own\")[u16]\n\nmain: (): i32 = 38 + i32_bits_u32(bytes.one()) + i32_bits_u32(plain.two()) + i32_bits_u32(own.one())\n",
		"own/own.oak":   "package own[T]\n\npub one: (): u32 = u32(1)\n",
		"idle/idle.oak": "package idle[T]\n\npub one: (): u32 = u32(1)\n",
	})
	t.Chdir(app)
	left := "oak mod why: example.com/app/idle (idle)" + leftOut + "oak mod why: example.com/app/own (own)" + leftOut
	for _, c := range []struct {
		target string
		status int
		stdout string
	}{
		{"example.com/lib/plain", 0, "# example.com/app\nexample.com/app\nexample.com/lib/plain\n"},
		// A generic package of a dependency, imported with an argument.
		{"example.com/lib/pair", 0, "# example.com/app\nexample.com/app\nexample.com/lib/pair@u8\n"},
		// A generic package of the module itself.
		{"example.com/app/own", 0, "# example.com/app\nexample.com/app\nexample.com/app/own@u16\n"},
		// The dependency by its module path, and the instance itself as
		// the listing spells it: both were found before.
		{"example.com/lib", 0, "# example.com/app\nexample.com/app\nexample.com/lib/pair@u8\n"},
		{"example.com/lib/pair@u8", 0, "# example.com/app\nexample.com/app\nexample.com/lib/pair@u8\n"},
		// A generic package that nothing imports, and a path that is the
		// beginning of another's name and no instance of it.
		{"example.com/app/idle", 1, "(no package of example.com/app imports example.com/app/idle)\n"},
		{"example.com/lib/pai", 1, "(no package of example.com/app imports example.com/lib/pai)\n"},
	} {
		code, stdout, stderr := streams(func(stdout, stderr io.Writer) int { return why(stdout, stderr, c.target, ".") })
		if code != c.status || stdout != c.stdout || stderr != left {
			t.Errorf("oak mod why %s: exit %d\n%s%s\nwant: exit %d\n%s%s", c.target, code, stdout, stderr, c.status, c.stdout, left)
		}
	}
	// The root package of a module can be the generic one: its instance is
	// `module@arguments`, which is no path under the module's.
	rootgen := tree(t, map[string]string{
		"oak.mod":      "module example.com/rootgen\noak 0.1.0\n",
		"rootgen.oak":  "package rootgen[T]\n\npub one: (): u32 = u32(1)\n",
		"cmd/main.oak": "package main\n\nbytes := import(\"example.com/rootgen\")[u8]\n\nmain: (): i32 = 41 + i32_bits_u32(bytes.one())\n",
	})
	t.Chdir(rootgen)
	code, stdout, stderr := streams(func(stdout, stderr io.Writer) int { return why(stdout, stderr, "example.com/rootgen", ".") })
	if code != 0 || stdout != "# example.com/rootgen/cmd\nexample.com/rootgen/cmd\nexample.com/rootgen@u8\n" || stderr != "oak mod why: example.com/rootgen (.)"+leftOut {
		t.Errorf("oak mod why of a generic root package: exit %d\n%s%s", code, stdout, stderr)
	}
	// A chain goes on through an instance, and a package whose name only
	// begins like the target is not an instance of it.
	if chain := importChain(map[string][]string{"a": {"b@u8"}, "b@u8": {"c@u8"}}, "a", "c"); strings.Join(chain, " ") != "a b@u8 c@u8" {
		t.Errorf("a chain through an instance to an instance: %q", chain)
	}
	if chain := importChain(map[string][]string{"a": {"bc@u8", "b/c"}}, "a", "b"); strings.Join(chain, " ") != "a b/c" {
		t.Errorf("an instance of a package whose name begins like the target is taken for the target: %q", chain)
	}
}

// `oak mod compat`, `oak mod upgrade` and `oak mod try` in a module that
// holds a generic package: they name it and decide the rest, the instance
// a package of the module makes among it. The dependency is a module of
// test data beside the module, located by a `replace`.
func TestCompatUpgradeAndTryLeaveAGenericPackageOut(t *testing.T) {
	const geometry = "package geometry\n\npub(opaque) Point: type = struct { x: i32, y: i32 }\npub make: (x: i32, y: i32): Point = Point { x: x, y: y }\npub sum: (p: Point): i32 = p.x + p.y\n"
	lib := tree(t, map[string]string{"oak.mod": "module example.com/lib\noak 0.1.0\nversion 1.0.0\n", "geometry/point.oak": geometry})
	next := tree(t, map[string]string{"oak.mod": "module example.com/lib\noak 0.1.0\nversion 2.0.0\n", "geometry/point.oak": strings.Replace(geometry, "pub sum: (p: Point): i32", "pub total: (p: Point): i32", 1)})
	app := tree(t, map[string]string{
		"oak.mod":       "module example.com/app\noak 0.1.0\nrequire example.com/lib 1.0.0\nreplace example.com/lib => " + lib + "\n",
		"main.oak":      "package main\n\ngeo: { Point: type, make: (i32, i32) -> Point, sum: (Point) -> i32 } = import(\"example.com/lib/geometry\")\nbytes := import(\"example.com/app/pair\")[u8]\n\nmain: (): i32 = geo.sum(geo.make(20, 21)) + i32_bits_u32(bytes.one())\n",
		"pair/pair.oak": pairSource,
	})
	work := t.TempDir()
	snapshots := map[string]string{}
	for version, dir := range map[string]string{"1.0.0": lib, "2.0.0": next} {
		code, stdout, stderr := streams(func(stdout, stderr io.Writer) int { return api(stdout, stderr, dir) })
		if code != 0 {
			t.Fatalf("oak mod api of the dependency at %s: exit %d\n%s", version, code, stderr)
		}
		snapshots[version] = filepath.Join(work, "lib-"+version+".json")
		if err := os.WriteFile(snapshots[version], []byte(stdout), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	t.Chdir(app)
	line := func(command string) string {
		return command + ": example.com/app/pair (pair)" + leftOut
	}
	code, stdout, stderr := streams(func(stdout, stderr io.Writer) int { return compat(stdout, stderr, snapshots["1.0.0"], ".") })
	if code != 0 || stdout != "every sealed import of example.com/lib is satisfied by 1.0.0\n" || stderr != line("oak mod compat") {
		t.Errorf("oak mod compat at 1.0.0: exit %d\n%s%s", code, stdout, stderr)
	}
	code, stdout, stderr = streams(func(stdout, stderr io.Writer) int { return compat(stdout, stderr, snapshots["2.0.0"], ".") })
	if code != 1 || stdout != "example.com/app: geo.sum (package example.com/lib/geometry): not exported\n1 sealed member(s) incompatible with example.com/lib 2.0.0\n" || stderr != line("oak mod compat") {
		t.Errorf("oak mod compat at 2.0.0: exit %d\n%s%s", code, stdout, stderr)
	}
	// One line for the command, not one for each candidate.
	code, stdout, stderr = streams(func(stdout, stderr io.Writer) int {
		return upgrade(stdout, stderr, ".", []string{snapshots["2.0.0"], snapshots["1.0.0"]})
	})
	if code != 0 || stdout != "example.com/lib 1.0.0: compatible\nexample.com/lib 2.0.0: 1 incompatible sealed member(s)\n  example.com/app: geo.sum (package example.com/lib/geometry): not exported\nrequire example.com/lib 1.0.0\n" || stderr != line("oak mod upgrade") {
		t.Errorf("oak mod upgrade: exit %d\n%s%s", code, stdout, stderr)
	}
	code, stdout, stderr = streams(func(stdout, stderr io.Writer) int { return try(stdout, stderr, ".", "example.com/lib", lib) })
	if code != 0 || stdout != "example.com/app: compatible\nevery package builds against "+lib+"\n" || stderr != line("oak mod try") {
		t.Errorf("oak mod try against the dependency as it is: exit %d\n%s%s", code, stdout, stderr)
	}
	code, stdout, stderr = streams(func(stdout, stderr io.Writer) int { return try(stdout, stderr, ".", "example.com/lib", next) })
	if code != 1 || !strings.HasPrefix(stdout, "example.com/app: incompatible\n") || !strings.HasSuffix(stdout, "1 of 1 package(s) do not build against "+next+"\n") || stderr != line("oak mod try") {
		t.Errorf("oak mod try against a candidate without the member: exit %d\n%s%s", code, stdout, stderr)
	}
}

// A client of a generic package of its dependency. The dependency's
// snapshot says nothing of the generic package, and `oak mod compat` and
// `oak mod upgrade` do not take that for the package's absence: a sealed
// import of it is listed as one no snapshot verifies, an unsealed one is
// one more unsealed import, and `oak mod try` decides both by a build.
func TestCompatDoesNotCallAGenericPackageAbsent(t *testing.T) {
	lib := tree(t, map[string]string{
		"oak.mod":         "module example.com/lib\noak 0.1.0\nversion 1.0.0\n",
		"plain/plain.oak": "package plain\n\npub two: (): u32 = u32(2)\n",
		"pair/pair.oak":   pairSource,
	})
	code, snapshot, stderr := streams(func(stdout, stderr io.Writer) int { return api(stdout, stderr, lib) })
	if code != 0 || strings.Contains(snapshot, "pair") {
		t.Fatalf("oak mod api of the dependency: exit %d\n%s%s", code, snapshot, stderr)
	}
	file := filepath.Join(t.TempDir(), "lib-1.0.0.json")
	if err := os.WriteFile(file, []byte(snapshot), 0o644); err != nil {
		t.Fatal(err)
	}
	const cannotVerify = "import of a generic package cannot be verified from a snapshot, which says nothing of one; use `oak mod try`"
	client := func(name, imports, result string) string {
		return tree(t, map[string]string{
			"oak.mod":  "module example.com/" + name + "\noak 0.1.0\nrequire example.com/lib 1.0.0\nreplace example.com/lib => " + lib + "\n",
			"main.oak": "package main\n\n" + imports + "\nmain: (): i32 = " + result + "\n",
		})
	}
	for _, c := range []struct {
		name, imports, result string
		status                int
		compat, upgrade       string
		upgradeErr            string
	}{
		{"sealed", "plain: { two: () -> u32 } = import(\"example.com/lib/plain\")\nbytes := import(\"example.com/lib/pair\")[u8]\n", "39 + i32_bits_u32(plain.two()) + i32_bits_u32(bytes.one())",
			0, "every sealed import of example.com/lib is satisfied by 1.0.0\n", "example.com/lib 1.0.0: compatible\nrequire example.com/lib 1.0.0\n", ""},
		{"unsealed", "bytes := import(\"example.com/lib/pair\")[u8]\n", "41 + i32_bits_u32(bytes.one())",
			1, "example.com/unsealed: bytes.* (package example.com/lib/pair@u8): " + cannotVerify + "\n1 sealed member(s) incompatible with example.com/lib 1.0.0\n",
			"example.com/lib 1.0.0: 1 incompatible sealed member(s)\n  example.com/unsealed: bytes.* (package example.com/lib/pair@u8): " + cannotVerify + "\n", "oak mod upgrade: no candidate satisfies the module's sealed imports\n"},
		{"sealedgeneric", "bytes: { one: () -> u32 } = import(\"example.com/lib/pair\")[u8]\n", "41 + i32_bits_u32(bytes.one())",
			1, "example.com/sealedgeneric: bytes.* (package example.com/lib/pair): " + cannotVerify + "\n1 sealed member(s) incompatible with example.com/lib 1.0.0\n",
			"example.com/lib 1.0.0: 1 incompatible sealed member(s)\n  example.com/sealedgeneric: bytes.* (package example.com/lib/pair): " + cannotVerify + "\n", "oak mod upgrade: no candidate satisfies the module's sealed imports\n"},
	} {
		dir := client(c.name, c.imports, c.result)
		code, stdout, stderr := streams(func(stdout, stderr io.Writer) int { return compat(stdout, stderr, file, dir) })
		if code != c.status || stdout != c.compat || stderr != "" {
			t.Errorf("%s: oak mod compat: exit %d\n%s%s\nwant: exit %d\n%s", c.name, code, stdout, stderr, c.status, c.compat)
		}
		code, stdout, stderr = streams(func(stdout, stderr io.Writer) int { return upgrade(stdout, stderr, dir, []string{file}) })
		if code != c.status || stdout != c.upgrade || stderr != c.upgradeErr {
			t.Errorf("%s: oak mod upgrade: exit %d\n%s%s\nwant: exit %d\n%s%s", c.name, code, stdout, stderr, c.status, c.upgrade, c.upgradeErr)
		}
		if strings.Contains(stdout, "absent") {
			t.Errorf("%s: the generic package is called absent:\n%s", c.name, stdout)
		}
		code, stdout, stderr = streams(func(stdout, stderr io.Writer) int { return try(stdout, stderr, dir, "example.com/lib", lib) })
		if code != 0 || stdout != "example.com/"+c.name+": compatible\nevery package builds against "+lib+"\n" || stderr != "" {
			t.Errorf("%s: oak mod try: exit %d\n%s%s", c.name, code, stdout, stderr)
		}
	}
}
