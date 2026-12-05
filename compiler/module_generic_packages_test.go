package compiler

// The generic packages of a module, for the commands that build each
// package of a module as a root (docs/spec/115-tooling.md section 1,
// "Generic packages"; docs/spec/83-modules.md section 6.7). A generic
// package is a template and no root of a build (OAK-M0305): such a command
// used to refuse the whole module for holding one. GenericPackages says
// which packages are generic from their source, and the entry points that
// walk a module leave those out.

import (
	"context"
	"encoding/json"
	"errors"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"reflect"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/packageapi"
)

const genericManifest = "module example.com/generic\noak 0.1.0\nversion 0.1.0\n"

// refusedAsARoot reports whether the loader refuses the package in dir as
// the root of a build with OAK-M0305, and the codes it refuses it with.
func refusedAsARoot(dir string) (bool, []string) {
	_, err := New().WithPackageDir(dir).Parse().Get()
	if err == nil {
		return false, nil
	}
	var diag *DiagnosticError
	if !errors.As(err, &diag) {
		return false, []string{err.Error()}
	}
	arity := false
	var codes []string
	for _, d := range diag.Diagnostics {
		codes = append(codes, d.Code)
		arity = arity || d.Code == CodeGenericPackageArity
	}
	return arity, codes
}

// GenericPackages lists exactly the packages that the loader refuses as a
// root with OAK-M0305, and reads it from the package clause: a package
// that does not parse is not listed, whatever its clause declares, so it is
// refused with its syntax errors as it was.
func TestGenericPackagesAreReadFromTheClause(t *testing.T) {
	const body = "\n\npub one: (): u32 = u32(1)\n"
	// comment is a comment line of n bytes, its newline among them: only
	// the head of a file is read to see how it begins, and these put the
	// clause after it or across its end.
	comment := func(n int) string {
		return "//" + strings.Repeat("-", n-3) + "\n"
	}
	rows := []struct {
		dir     string
		files   map[string]string
		generic bool
		why     string
	}{
		{"plain", map[string]string{"plain.oak": "package plain" + body}, false, "a clause without parameters"},
		{"pair", map[string]string{"pair.oak": "package pair[T]\n\npub Pair: type = struct { first: T, second: T }\npub one: (): u32 = u32(1)\n"}, true, "a clause with a type parameter"},
		{"counted", map[string]string{"counted.oak": "package counted[T, N: u32]\n\npub capacity: (): u32 = N\n"}, true, "a clause with a type and a value parameter"},
		{"commented", map[string]string{"commented.oak": "// The clause follows a comment.\n\npackage commented[T]" + body}, true, "a comment before the clause"},
		{"twofiles", map[string]string{"a.oak": "package twofiles[T]" + body, "b.oak": "package twofiles[T]\n\npub two: (): u32 = u32(2)\n"}, true, "every file declares the parameter"},
		{"onefile", map[string]string{"a.oak": "package onefile[T]" + body, "b.oak": "package onefile\n\npub two: (): u32 = u32(2)\n"}, true, "one file of two declares the parameter"},
		{"disagree", map[string]string{"a.oak": "package disagree[T]" + body, "b.oak": "package disagree[T, U]\n\npub two: (): u32 = u32(2)\n"}, true, "the files disagree on the parameters, which is the same code"},
		{"longcomment", map[string]string{"longcomment.oak": comment(5000) + "\npackage longcomment[T]" + body}, true, "the clause after a comment longer than the head that is read"},
		{"longplain", map[string]string{"longplain.oak": comment(5000) + "\npackage longplain" + body}, false, "a clause without parameters after such a comment"},
		{"keyword", map[string]string{"keyword.oak": comment(clauseHead-3) + "package keyword[T]" + body}, true, "the head ends inside the word package"},
		{"name", map[string]string{"name.oak": comment(clauseHead-len("package na")) + "package name[T]" + body}, true, "the head ends inside the package's name"},
		{"bracket", map[string]string{"bracket.oak": comment(clauseHead-len("package bracket")) + "package bracket[T]" + body}, true, "the head ends before the bracket"},
		{"nobracket", map[string]string{"nobracket.oak": comment(clauseHead-len("package nobracket")) + "package nobracket" + body}, false, "the head ends after the name of a clause without parameters"},
		{"broken", map[string]string{"broken.oak": "package broken[T]\n\npub one: (): u32 = u32(1\n"}, false, "the file does not parse"},
		{"sibling", map[string]string{"a.oak": "package sibling[T]" + body, "b.oak": "package sibling[T]\n\npub two: (): u32 = u32(2\n"}, false, "a sibling file does not parse"},
		{"statement", map[string]string{"statement.oak": "package statement[T]" + body + "\none()\n"}, false, "a statement at the top level of the file"},
		{"testonly", map[string]string{"testonly.oak": "package testonly" + body, "testonly_test.oak": "package testonly[T]\n\nimport(testing)\n\nTestOne: (): () { test_check(true, u32(1)) }\n"}, false, "only a test file declares a parameter"},
		{"hidden", map[string]string{"hidden.oak": "package hidden" + body, ".draft.oak": "package hidden[T]" + body}, false, "only a hidden file declares a parameter"},
	}
	files := map[string]string{"oak.mod": genericManifest}
	for _, row := range rows {
		for name, text := range row.files {
			files[row.dir+"/"+name] = text
		}
	}
	root := writeModule(t, files)
	_, packages, err := ModulePackages(root)
	if err != nil {
		t.Fatal(err)
	}
	generic := GenericPackages(packages)
	listed := 0
	for _, row := range rows {
		path := "example.com/generic/" + row.dir
		dir, got := generic[path]
		if got != row.generic {
			t.Errorf("%s (%s): generic %v, want %v", row.dir, row.why, got, row.generic)
		}
		if got {
			listed++
			if want := filepath.Join(root, row.dir); dir != want {
				t.Errorf("%s: directory %q, want %q", row.dir, dir, want)
			}
		}
		// The loader is the measure: a package is left out exactly where
		// building it as a root is refused for being generic.
		refused, codes := refusedAsARoot(filepath.Join(root, row.dir))
		if refused != got {
			t.Errorf("%s (%s): generic %v, but the loader refuses it as a root with %v", row.dir, row.why, got, codes)
		}
		accepted := map[string]bool{"plain": true, "longplain": true, "nobracket": true, "testonly": true, "hidden": true}
		if !got && !accepted[row.dir] && len(codes) == 0 {
			t.Errorf("%s (%s): the loader accepts the package, so the row holds nothing", row.dir, row.why)
		}
	}
	if len(generic) != listed {
		t.Errorf("GenericPackages lists %d packages, %d of them rows of the table: %v", len(generic), listed, generic)
	}
	if got := GenericPackages(map[string]string{"example.com/generic/gone": filepath.Join(root, "gone")}); len(got) != 0 {
		t.Errorf("a directory that cannot be read is a generic package: %v", got)
	}
}

// The root package of a module can be the generic one.
func TestGenericRootPackage(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod":      "module example.com/rootgen\noak 0.1.0\n",
		"rootgen.oak":  "package rootgen[T]\n\npub one: (): u32 = u32(1)\n",
		"cmd/main.oak": "package main\n\nbytes := import(\"example.com/rootgen\")[u8]\n\nmain: (): i32 = 41 + i32_bits_u32(bytes.one())\n",
	})
	_, packages, err := ModulePackages(root)
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]string{"example.com/rootgen": root}
	if generic := GenericPackages(packages); !reflect.DeepEqual(generic, want) {
		t.Fatalf("generic packages %v, want %v", generic, want)
	}
	snapshot, left, err := ModuleAPISnapshotOf(root, "0.1.0", nil)
	if err != nil {
		t.Fatal(err)
	}
	if got := snapshotPaths(snapshot); !reflect.DeepEqual(got, []string{"example.com/rootgen/cmd"}) {
		t.Errorf("snapshot of %v, want the one package that is not generic", got)
	}
	if !reflect.DeepEqual(left, want) {
		t.Errorf("the snapshot says it left out %v, want %v", left, want)
	}
}

func snapshotPaths(snapshot packageapi.ModuleSnapshot) []string {
	paths := make([]string, 0, len(snapshot.Packages))
	for path := range snapshot.Packages {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	return paths
}

// The imports of a generic package are read from its source for `oak
// list`, where the source says them.
func TestGenericPackageImports(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod":         genericManifest,
		"geo/geo.oak":     "package geo\n\npub sum: (x: i32, y: i32): i32 = x + y\n",
		"plain/a.oak":     "package plain[T]\n\nimport(std)\nimport(\"example.com/generic/geo\")\nimport(\"bytes\")\n\npub one: (): i32 = geo.sum(1, 0)\n",
		"plain/b.oak":     "package plain[T]\n\nmath := import(\"example.com/generic/geo\")\n\npub two: (): i32 = math.sum(1, 1)\n",
		"none/none.oak":   "package none[T]\n\npub one: (): u32 = u32(1)\n",
		"inner/inner.oak": "package inner[T]\n\nitems := import(\"example.com/generic/none\")[u8]\n\npub one: (): u32 = items.one()\n",
		"nested/n.oak":    "package nested[T]\n\nmodule part {\n  pub one: (): u32 = u32(1)\n}\n\npub one: (): u32 = part.one()\n",
	})
	for _, c := range []struct {
		dir     string
		imports []string
		known   bool
	}{
		{"plain", []string{"bytes", "example.com/generic/geo"}, true},
		{"none", []string{}, true},
		{"inner", nil, false},
		{"nested", nil, false},
	} {
		imports, known := GenericPackageImports(filepath.Join(root, c.dir))
		if known != c.known || !reflect.DeepEqual(imports, c.imports) {
			t.Errorf("%s: imports %v, known %v; want %v, %v", c.dir, imports, known, c.imports, c.known)
		}
	}
}

// commandModule writes one of the modules the change was made from: a
// program and a package beside it, and with them nothing (control), a
// generic package, a package that does not check (refused), or a package
// that is a clause alone (empty).
func commandModule(t *testing.T, name string) string {
	t.Helper()
	const geo = "package geo\n\npub Point: type = struct { x: i32, y: i32 }\npub sum: (p: Point): i32 = p.x + p.y\n"
	main := "package main\n\nimport(\"example.com/" + name + "/geo\")\n\nmain: (): i32 = geo.sum(geo.Point { x: 20, y: 22 }) - 42\n"
	files := map[string]string{"oak.mod": "module example.com/" + name + "\noak 0.1.0\nversion 0.1.0\n", "geo/geo.oak": geo, "main.oak": main}
	switch name {
	case "generic":
		files["main.oak"] = "package main\n\nimport(\"example.com/generic/geo\")\nbytes := import(\"example.com/generic/pair\")[u8]\n\nmain: (): i32 = geo.sum(geo.Point { x: 20, y: 22 }) - 41 - i32_bits_u32(bytes.one())\n"
		files["pair/pair.oak"] = "package pair[T]\n\npub Pair: type = struct { first: T, second: T }\npub one: (): u32 = u32(1)\n"
	case "refused":
		files["bad/bad.oak"] = "package bad\n\npub wrong: (n: u32): u32 = missing(n)\n"
	case "empty":
		files["clause/clause.oak"] = "package clause\n"
	}
	return writeModule(t, files)
}

// A module's snapshot holds no generic package and no instance of one, and
// is otherwise the snapshot of the module without it. A package that does
// not check still stops the snapshot of its module, and does not stop the
// snapshot of another package that is asked for alone.
func TestModuleSnapshotLeavesAGenericPackageOut(t *testing.T) {
	control, err := ModuleAPISnapshot(commandModule(t, "control"), "0.1.0")
	if err != nil {
		t.Fatal(err)
	}
	generic, err := ModuleAPISnapshot(commandModule(t, "generic"), "0.1.0")
	if err != nil {
		t.Fatalf("a module that holds a generic package has no snapshot: %v", err)
	}
	if got := snapshotPaths(generic); !reflect.DeepEqual(got, []string{"example.com/generic", "example.com/generic/geo"}) {
		t.Errorf("snapshot of %v: the generic package or an instance of it is in it, or a package is missing", got)
	}
	if !reflect.DeepEqual(generic.Packages["example.com/generic/geo"].Exports, control.Packages["example.com/control/geo"].Exports) {
		t.Errorf("the package beside the generic one is snapshotted otherwise than in the module without it:\n%v\n%v", generic.Packages["example.com/generic/geo"].Exports, control.Packages["example.com/control/geo"].Exports)
	}

	refused := commandModule(t, "refused")
	if _, err := ModuleAPISnapshot(refused, "0.1.0"); err == nil || !strings.Contains(err.Error(), "package example.com/refused/bad:") || !strings.Contains(err.Error(), "OAK-T1001") {
		t.Errorf("a package that does not check: %v", err)
	}
	one, left, err := ModuleAPISnapshotOf(refused, "0.1.0", map[string]bool{"example.com/refused/geo": true})
	if err != nil {
		t.Fatalf("the snapshot of one package was stopped by another: %v", err)
	}
	if got := snapshotPaths(one); !reflect.DeepEqual(got, []string{"example.com/refused/geo"}) || len(left) != 0 {
		t.Errorf("snapshot of %v, with %v left out; want the one package asked for", got, left)
	}
	if _, _, err := ModuleAPISnapshotOf(refused, "0.1.0", map[string]bool{"example.com/refused/bad": true}); err == nil {
		t.Error("the package that does not check has a snapshot when it is asked for alone")
	}
	// Asked for alone, a generic package has no snapshot and is no error;
	// it is named as left out, and is not when another package is asked
	// for. It is named beside the error of a package that does not check.
	module := commandModule(t, "generic")
	pair := map[string]string{"example.com/generic/pair": filepath.Join(module, "pair")}
	none, left, err := ModuleAPISnapshotOf(module, "0.1.0", map[string]bool{"example.com/generic/pair": true})
	if err != nil || len(none.Packages) != 0 || !reflect.DeepEqual(left, pair) {
		t.Errorf("the generic package asked for alone: %v, left out %v, %v", snapshotPaths(none), left, err)
	}
	if _, left, err := ModuleAPISnapshotOf(module, "0.1.0", map[string]bool{"example.com/generic/geo": true}); err != nil || len(left) != 0 {
		t.Errorf("another package asked for alone: left out %v, %v", left, err)
	}
	if err := os.WriteFile(filepath.Join(module, "geo", "geo.oak"), []byte("package geo\n\npub wrong: (n: u32): u32 = missing(n)\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, left, err := ModuleAPISnapshotOf(module, "0.1.0", nil); err == nil || !reflect.DeepEqual(left, pair) {
		t.Errorf("beside a package that does not check: left out %v, %v", left, err)
	}
}

// dependencyModules writes a dependency that holds a plain package and a
// generic one and is generic at its root, and returns its directory with a
// function that writes a client of it.
func dependencyModules(t *testing.T) (lib string, client func(name, main string) string) {
	t.Helper()
	lib = writeModule(t, map[string]string{
		"oak.mod":         "module example.com/lib\noak 0.1.0\nversion 1.0.0\n",
		"lib.oak":         "package lib[T]\n\npub three: (): u32 = u32(3)\n",
		"plain/plain.oak": "package plain\n\npub two: (): u32 = u32(2)\n",
		"pair/pair.oak":   "package pair[T]\n\npub Pair: type = struct { first: T, second: T }\npub one: (): u32 = u32(1)\n",
	})
	return lib, func(name, main string) string {
		return writeModule(t, map[string]string{
			"oak.mod":  "module example.com/" + name + "\noak 0.1.0\nrequire example.com/lib 1.0.0\nreplace example.com/lib => " + lib + "\n",
			"main.oak": "package main\n\n" + main,
		})
	}
}

// The sealed check does not read a snapshot's silence about a generic
// package as the package's absence (docs/spec/82-package-semver.md section
// 8). The snapshot of the dependency holds its plain package alone. A
// client that imports the generic package with arguments was told
// "package absent from the snapshot" at every version; a sealed import of
// one is listed as an import no snapshot verifies, and an unsealed one is
// one more unsealed import.
func TestSealedCheckDoesNotLookAGenericPackageUp(t *testing.T) {
	lib, client := dependencyModules(t)
	snapshot, err := ModuleAPISnapshot(lib, "1.0.0")
	if err != nil {
		t.Fatal(err)
	}
	if got := snapshotPaths(snapshot); !reflect.DeepEqual(got, []string{"example.com/lib/plain"}) {
		t.Fatalf("the dependency's snapshot holds %v, want its plain package alone", got)
	}
	const (
		sealedPlain   = "plain: { two: () -> u32 } = import(\"example.com/lib/plain\")\n"
		unsealedPlain = "import(\"example.com/lib/plain\")\n"
		sealedPair    = "bytes: { one: () -> u32 } = import(\"example.com/lib/pair\")[u8]\n"
		unsealedPair  = "bytes := import(\"example.com/lib/pair\")[u8]\n"
		unsealedRoot  = "whole := import(\"example.com/lib\")[u8]\n"
		sealedRoot    = "whole: { three: () -> u32 } = import(\"example.com/lib\")[u8]\n"
		usePlain      = "i32_bits_u32(plain.two())"
		usePair       = "i32_bits_u32(bytes.one())"
		useRoot       = "i32_bits_u32(whole.three())"
		cannotVerify  = "import of a generic package cannot be verified from a snapshot, which says nothing of one; use `oak mod try`"
		unsealed      = "unsealed import cannot be verified from a snapshot alone; seal the import or use `oak mod try`"
	)
	for _, c := range []struct {
		name string
		main string
		want []string
	}{
		{"sealedplain", sealedPlain + "\nmain: (): i32 = 40 + " + usePlain + "\n", nil},
		{"sealedplainpair", sealedPlain + unsealedPair + "\nmain: (): i32 = 39 + " + usePlain + " + " + usePair + "\n", nil},
		{"sealedplainroot", sealedPlain + unsealedRoot + "\nmain: (): i32 = 37 + " + usePlain + " + " + useRoot + "\n", nil},
		{"unsealedpair", unsealedPair + "\nmain: (): i32 = 41 + " + usePair + "\n",
			[]string{"example.com/unsealedpair: bytes.* (package example.com/lib/pair@u8): " + cannotVerify}},
		{"unsealedroot", unsealedRoot + "\nmain: (): i32 = 39 + " + useRoot + "\n",
			[]string{"example.com/unsealedroot: whole.* (package example.com/lib@u8): " + cannotVerify}},
		{"unsealedboth", unsealedPlain + unsealedPair + "\nmain: (): i32 = 39 + " + usePlain + " + " + usePair + "\n",
			[]string{"example.com/unsealedboth: bytes.* (package example.com/lib/pair@u8): " + cannotVerify, "example.com/unsealedboth: plain.* (package example.com/lib/plain): " + unsealed}},
		{"sealedpair", sealedPair + "\nmain: (): i32 = 41 + " + usePair + "\n",
			[]string{"example.com/sealedpair: bytes.* (package example.com/lib/pair): " + cannotVerify}},
		{"sealedroot", sealedRoot + "\nmain: (): i32 = 39 + " + useRoot + "\n",
			[]string{"example.com/sealedroot: whole.* (package example.com/lib): " + cannotVerify}},
		{"sealedboth", sealedPlain + sealedPair + "\nmain: (): i32 = 39 + " + usePlain + " + " + usePair + "\n",
			[]string{"example.com/sealedboth: bytes.* (package example.com/lib/pair): " + cannotVerify}},
	} {
		t.Run(c.name, func(t *testing.T) {
			dir := client(c.name, c.main)
			// The client builds against the dependency: what the snapshot
			// cannot say, the build says.
			if _, err := New().WithPackageDir(dir).Check().Get(); err != nil {
				t.Fatalf("the client does not check: %v", err)
			}
			problems, err := CheckSealedCompatibility(dir, snapshot)
			if err != nil {
				t.Fatal(err)
			}
			var got []string
			for _, problem := range problems {
				got = append(got, problem.String())
			}
			if !reflect.DeepEqual(got, c.want) {
				t.Errorf("problems:\n  %s\nwant:\n  %s", strings.Join(got, "\n  "), strings.Join(c.want, "\n  "))
			}
			for _, problem := range got {
				if strings.Contains(problem, "package absent from the snapshot") {
					t.Errorf("a generic package the snapshot says nothing of is called absent: %s", problem)
				}
			}
			best, results, err := HighestCompatible(dir, []packageapi.ModuleSnapshot{snapshot})
			if err != nil || len(results) != 1 {
				t.Fatalf("HighestCompatible: %v, %d results", err, len(results))
			}
			if (best != nil) != (len(c.want) == 0) {
				t.Errorf("a candidate is chosen: %v, with %d problems", best != nil, len(c.want))
			}
			tried, err := TryReplacement(dir, "example.com/lib", lib)
			if err != nil || len(tried) != 1 || tried[0].Err != nil {
				t.Errorf("the build against the candidate: %v, %v", tried, err)
			}
		})
	}
	// A package the snapshot lacks and that takes no arguments is absent,
	// as before.
	dir := client("gone", "import(\"example.com/lib/plain\")\n\nmain: (): i32 = 40 + i32_bits_u32(plain.two())\n")
	problems, err := CheckSealedCompatibility(dir, packageapi.ModuleSnapshot{Module: "example.com/lib", Version: "2.0.0", Packages: map[string]packageapi.Snapshot{}})
	if err != nil || len(problems) != 1 || problems[0].Reason != "package absent from the snapshot" {
		t.Errorf("a package without arguments that the snapshot lacks: %v, %v", problems, err)
	}
}

// The module's own generic package does not stop the sealed check, the
// choice of a candidate or the build against one: each used to refuse the
// module (OAK-M0305). The instance a package of the module makes is read
// and built with that package.
func TestSealedCheckAndCandidateBuildLeaveAGenericPackageOut(t *testing.T) {
	lib := writeModule(t, map[string]string{
		"oak.mod":               "module example.com/lib\noak 0.1.0\nversion 1.0.0\n",
		"geometry/geometry.oak": "package geometry\n\npub scale: (n: u32): u32 = n * u32(2)\n",
	})
	app := writeModule(t, map[string]string{
		"oak.mod":       "module example.com/app\noak 0.1.0\nrequire example.com/lib 1.0.0\nreplace example.com/lib => " + lib + "\n",
		"main.oak":      "package main\n\nbytes := import(\"example.com/app/pair\")[u8]\n\nmain: (): i32 = 40 + i32_bits_u32(bytes.twice(u32(1)))\n",
		"pair/pair.oak": "package pair[T]\n\ngeo: { scale: (u32) -> u32 } = import(\"example.com/lib/geometry\")\n\npub Pair: type = struct { first: T, second: T }\npub twice: (n: u32): u32 = geo.scale(n)\n",
	})
	snapshot, err := ModuleAPISnapshot(lib, "1.0.0")
	if err != nil {
		t.Fatal(err)
	}
	problems, err := CheckSealedCompatibility(app, snapshot)
	if err != nil {
		t.Fatalf("the sealed check is stopped by the module's generic package: %v", err)
	}
	if len(problems) != 0 {
		t.Errorf("problems %v, want none: the instance's sealed import is satisfied", problems)
	}
	// The sealed import of the generic package is read through the
	// instance: a snapshot without the member it seals is a problem.
	changed := packageapi.ModuleSnapshot{Module: "example.com/lib", Version: "2.0.0", Packages: map[string]packageapi.Snapshot{
		"example.com/lib/geometry": {Package: "example.com/lib/geometry", Version: "2.0.0", Exports: map[string]packageapi.Export{}},
	}}
	problems, err = CheckSealedCompatibility(app, changed)
	if err != nil || len(problems) != 1 || problems[0].Importer != "example.com/app/pair@u8" || problems[0].Member != "scale" || problems[0].Reason != "not exported" {
		t.Errorf("a member the instance seals and the snapshot lacks: %v, %v", problems, err)
	}
	best, _, err := HighestCompatible(app, []packageapi.ModuleSnapshot{snapshot, changed})
	if err != nil || best == nil || best.Version != "1.0.0" {
		t.Errorf("the candidate chosen: %v, %v", best, err)
	}
	results, err := TryReplacement(app, "example.com/lib", lib)
	if err != nil {
		t.Fatalf("the build against a candidate is stopped by the module's generic package: %v", err)
	}
	if len(results) != 1 || results[0].Package != "example.com/app" || results[0].Err != nil {
		t.Errorf("results %v, want the one package that is no template, built", results)
	}
	// A candidate that lacks what the instance calls fails the package
	// that makes the instance.
	candidate := writeModule(t, map[string]string{
		"oak.mod":               "module example.com/lib\noak 0.1.0\nversion 2.0.0\n",
		"geometry/geometry.oak": "package geometry\n\npub grow: (n: u32): u32 = n * u32(2)\n",
	})
	results, err = TryReplacement(app, "example.com/lib", candidate)
	if err != nil || len(results) != 1 || results[0].Err == nil {
		t.Errorf("a candidate without the member the instance calls: %v, %v", results, err)
	}
}

// A module that holds a generic package is packed, and the archive goes
// through the download's honesty check (docs/spec/82-package-semver.md
// section 7): the snapshot it carries and the snapshot its source produces
// both leave the generic package out. Such a module had no snapshot, and
// an archive of it that carried one was refused. The generic package's
// source is installed, and a client instantiates it.
func TestGenericPackageRoundTripsThroughDownload(t *testing.T) {
	dep := writeModule(t, map[string]string{
		"oak.mod":       "module example.com/dep\nversion 1.2.0\n",
		"math/math.oak": "package math\n\npub square: (v: i32): i32 = v * v\n",
		"pair/pair.oak": "package pair[T]\n\npub Pair: type = struct { first: T, second: T }\npub one: (): u32 = u32(1)\n",
	})
	snapshot, err := ModuleAPISnapshot(dep, "1.2.0")
	if err != nil {
		t.Fatal(err)
	}
	if got := snapshotPaths(snapshot); !reflect.DeepEqual(got, []string{"example.com/dep/math"}) {
		t.Fatalf("the snapshot holds %v, want the plain package alone", got)
	}
	api, err := json.Marshal(snapshot)
	if err != nil {
		t.Fatal(err)
	}
	archive, digest, err := modules.Pack(dep, "dep-1.2.0", api)
	if err != nil {
		t.Fatal(err)
	}
	server := httptest.NewTLSServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { _, _ = w.Write(archive) }))
	t.Cleanup(server.Close)
	cache := t.TempDir()
	fetcher := &modules.Fetcher{Client: server.Client(), Cache: cache, Verify: VerifyArchiveAPI}
	manifest := modules.Manifest{Path: "example.com/app", Requires: []modules.Requirement{{
		Path: "example.com/dep", Version: packageapi.Version{Major: 1, Minor: 2},
		Location: server.URL + "/dep-1.2.0.tar.gz", Digest: digest,
	}}}
	if err := fetcher.Download(context.Background(), manifest); err != nil {
		t.Fatalf("the archive of a module that holds a generic package is refused: %v", err)
	}
	installed := modules.CacheDir(cache, "example.com/dep", packageapi.Version{Major: 1, Minor: 2})
	if _, err := os.Stat(filepath.Join(installed, "pair", "pair.oak")); err != nil {
		t.Fatalf("the generic package's source is not installed: %v", err)
	}
	app := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/app\nrequire example.com/dep 1.2.0\n",
		"main.oak": "package main\n\nm := import(\"example.com/dep/math\")\nbytes := import(\"example.com/dep/pair\")[u8]\n\nmain: (): i32 = m.square(6) + 5 + i32_bits_u32(bytes.one())\n",
	})
	if _, err := New().WithPackageDir(app).WithModuleCache(cache).Check().Get(); err != nil {
		t.Fatalf("a client of the installed generic package does not check: %v", err)
	}
	// The carried snapshot is still held to the source: one that claims
	// the generic package is refused, since the source's snapshot has none.
	lying := packageapi.ModuleSnapshot{Module: snapshot.Module, Version: snapshot.Version, Packages: map[string]packageapi.Snapshot{
		"example.com/dep/math": snapshot.Packages["example.com/dep/math"],
		"example.com/dep/pair": {Package: "example.com/dep/pair", Version: "1.2.0", Exports: map[string]packageapi.Export{"one": {Kind: "function", Type: "fn()->u32"}}},
	}}
	data, err := json.Marshal(lying)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dep, modules.APIFile), data, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := VerifyArchiveAPI(dep, packageapi.Version{Major: 1, Minor: 2}); err == nil || !strings.Contains(err.Error(), "does not match") {
		t.Errorf("a carried snapshot that claims the generic package: %v", err)
	}
}
