package doccmd

import (
	"bytes"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

// `oak doc` for the standard library and for the packages of a module
// (docs/spec/115-tooling.md section 1, the row of `oak doc`; review report
// cli-dx, finding 8). The command is run in this process, from the
// directory each case names.

// doc runs `oak doc` and returns its exit status, standard output and
// standard error.
func doc(packageName string, args ...string) (int, string, string) {
	var stdout, stderr bytes.Buffer
	code := document(&stdout, &stderr, packageName, args)
	return code, stdout.String(), stderr.String()
}

// demoModule writes a module with a root program and two packages, one of
// which declares a function named after a standard library package.
func demoModule(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	for name, text := range map[string]string{
		"oak.mod":            "module example.org/demo\noak 0.1.0\n",
		"main.oak":           "package main\n\nimport(\"example.org/demo/geometry\")\n\nmain: (): i32 = geometry.origin()\n",
		"geometry/point.oak": "package geometry\n\npub origin: (): i32 = 0\n\npub Point: type = { x: i32, y: i32 }\n",
		"shapes/shapes.oak":  "package shapes\n\npub sides: (): i32 = 4\n\npub endian: (): i32 = 1\n",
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

// signature is how the library's source spells a public function of one
// line: the text from `pub` to the body.
func signature(t *testing.T, library, name string) string {
	t.Helper()
	for _, line := range strings.Split(stdlib.Packages[library], "\n") {
		if !strings.HasPrefix(line, "pub "+name+":") {
			continue
		}
		if cut := strings.Index(line, " = "); cut >= 0 {
			line = line[:cut]
		}
		return strings.TrimSuffix(line, " {")
	}
	t.Fatalf("the standard library package %s declares no public %s on one line", library, name)
	return ""
}

// A standard library package is documented from any directory: outside a
// module, at a module's root, and in one of its package directories. Each
// way of naming it prints the declaration as the library's source spells
// it, parameter names included. The re-run of the review found `oak doc
// bytes` failing on a missing oak.mod and `oak doc --package bytes`
// printing "(no public declarations)" inside a module.
func TestStandardLibraryPackageFromAnyDirectory(t *testing.T) {
	module := demoModule(t)
	equal := "    " + signature(t, "bytes", "equal") + "\n"
	for _, dir := range []struct{ name, path string }{
		{"outside a module", t.TempDir()},
		{"a module's root", module},
		{"a package directory", filepath.Join(module, "geometry")},
	} {
		t.Run(dir.name, func(t *testing.T) {
			t.Chdir(dir.path)
			for _, c := range []struct {
				spelling    string
				packageName string
				args        []string
				whole       bool
			}{
				{"oak doc bytes", "", []string{"bytes"}, true},
				{"oak doc --package bytes", "bytes", nil, true},
				{"oak doc bytes equal", "", []string{"bytes", "equal"}, false},
				{"oak doc --package bytes equal", "bytes", []string{"equal"}, false},
				{"oak doc bytes.equal", "", []string{"bytes.equal"}, false},
			} {
				code, out, errs := doc(c.packageName, c.args...)
				if code != 0 || errs != "" {
					t.Errorf("%s: exit %d\n%s%s", c.spelling, code, out, errs)
					continue
				}
				if !strings.HasPrefix(out, "package bytes\n") || !strings.Contains(out, equal) {
					t.Errorf("%s does not show %q under package bytes:\n%s", c.spelling, equal, out)
				}
				declared := strings.Count(out, "\n    pub")
				if c.whole && declared < 10 || !c.whole && declared != 1 {
					t.Errorf("%s shows %d declarations:\n%s", c.spelling, declared, out)
				}
				if strings.Contains(out, "bytes__") {
					t.Errorf("%s prints a mangled name:\n%s", c.spelling, out)
				}
			}
			// The prelude, and a name the package does not declare.
			if code, out, _ := doc("", "std"); code != 0 || !strings.HasPrefix(out, "package std\n") || !strings.Contains(out, "    pub Option[T]: type = ") {
				t.Errorf("oak doc std: exit %d\n%s", code, out)
			}
			if code, out, _ := doc("", "std.Option"); code != 0 || strings.Count(out, "\n    pub") != 1 {
				t.Errorf("oak doc std.Option: exit %d\n%s", code, out)
			}
			for _, args := range [][]string{{"bytes", "no_such_name"}, {"bytes.no_such_name"}} {
				code, out, errs := doc("", args...)
				if code != 1 || out != "" || errs != "oak doc: no public declaration named \"no_such_name\" in standard library package bytes\n" {
					t.Errorf("oak doc %s: exit %d\n%s%s", strings.Join(args, " "), code, out, errs)
				}
			}
		})
	}
}

// The comment that precedes a declaration is printed above it, and a
// declaration without one has none: the comment of its neighbor is not
// taken for its own.
func TestStandardLibraryCommentsStayWithTheirDeclarations(t *testing.T) {
	t.Chdir(t.TempDir())
	source := strings.Split(stdlib.Packages["bytes"], "\n")
	name := regexp.MustCompile(`^pub ([A-Za-z_][A-Za-z0-9_]*):`)
	commented, comment, bare := "", "", ""
	for i, line := range source {
		found := name.FindStringSubmatch(line)
		if found == nil || i == 0 {
			continue
		}
		above := source[i-1]
		switch {
		case strings.HasPrefix(above, "//") && (i < 2 || !strings.HasPrefix(source[i-2], "//")) && commented == "":
			commented, comment = found[1], above
		case !strings.HasPrefix(above, "//") && bare == "":
			bare = found[1]
		}
	}
	if commented == "" || bare == "" {
		t.Fatalf("the package bytes has no declaration under a one-line comment (%q) or none without a comment (%q): choose another package for this test", commented, bare)
	}
	code, out, _ := doc("", "bytes", commented)
	lines := strings.Split(out, "\n")
	if code != 0 || len(lines) != 5 || lines[0] != "package bytes" || lines[1] != "    "+comment || !strings.HasPrefix(lines[2], "    pub "+commented) {
		t.Errorf("oak doc bytes %s: exit %d, want the comment %q above the declaration\n%s", commented, code, comment, out)
	}
	code, out, _ = doc("", "bytes", bare)
	lines = strings.Split(out, "\n")
	if code != 0 || len(lines) != 4 || lines[0] != "package bytes" || !strings.HasPrefix(lines[1], "    pub "+bare) {
		t.Errorf("oak doc bytes %s: exit %d, want the declaration alone\n%s", bare, code, out)
	}
}

// Every public declaration of every standard library package is shown, the
// prelude's too: as many as the embedded source declares at the top level.
// A package that does not parse, or a kind of declaration the command does
// not know, fails here by name.
func TestEveryPublicDeclarationOfTheStandardLibraryIsShown(t *testing.T) {
	public := regexp.MustCompile(`(?m)^pub(\(opaque\))? `)
	sources := map[string]string{"std": stdlib.Prelude}
	for name, source := range stdlib.Packages {
		sources[name] = source
	}
	names := make([]string, 0, len(sources))
	for name := range sources {
		names = append(names, name)
	}
	sort.Strings(names)
	if len(names) < 50 {
		t.Fatalf("the embedded standard library has %d packages", len(names))
	}
	for _, name := range names {
		code, out, errs := doc(name)
		if code != 0 || !strings.HasPrefix(out, "package "+name+"\n") {
			t.Errorf("oak doc --package %s: exit %d\n%s", name, code, errs)
			continue
		}
		declared, shown := len(public.FindAllString(sources[name], -1)), strings.Count(out, "\n    pub")
		if shown != declared {
			t.Errorf("oak doc --package %s shows %d public declarations, and the source declares %d", name, shown, declared)
		}
	}
}

// A qualified name is a declaration of a package, as source spells a use
// of it. In a module the qualifier is a package's import path, or its own
// name when one package of the module has it. The standard library's
// package wins a name both have.
func TestQualifiedNames(t *testing.T) {
	module := demoModule(t)
	if err := os.MkdirAll(filepath.Join(module, "other", "geometry"), 0o755); err != nil {
		t.Fatal(err)
	}
	t.Chdir(module)
	origin := "package example.org/demo/geometry\n    pub origin: fn()->i32\n\n"
	for _, spelling := range []string{"geometry.origin", "example.org/demo/geometry.origin"} {
		if code, out, errs := doc("", spelling); code != 0 || out != origin {
			t.Errorf("oak doc %s: exit %d\n%s%s", spelling, code, out, errs)
		}
	}
	if code, out, errs := doc("", "shapes.sides"); code != 0 || out != "package example.org/demo/shapes\n    pub sides: fn()->i32\n\n" {
		t.Errorf("oak doc shapes.sides: exit %d\n%s%s", code, out, errs)
	}
	// From a package directory the module's other packages are named the
	// same way.
	t.Chdir(filepath.Join(module, "shapes"))
	if code, out, errs := doc("", "geometry.origin"); code != 0 || out != origin {
		t.Errorf("oak doc geometry.origin from another package's directory: exit %d\n%s%s", code, out, errs)
	}
	t.Chdir(module)
	for _, c := range []struct{ spelling, message string }{
		{"geometry.no_such_name", "oak doc: no public declaration named \"no_such_name\"\n"},
		{"no_such_package.origin", "oak doc: no public declaration named \"no_such_package.origin\"\n"},
	} {
		if code, out, errs := doc("", c.spelling); code != 1 || out != "" || errs != c.message {
			t.Errorf("oak doc %s: exit %d\n%s%s", c.spelling, code, out, errs)
		}
	}
	// A second package of the same name: the name alone no longer says
	// which, and the import path does.
	if err := os.WriteFile(filepath.Join(module, "other", "geometry", "g.oak"), []byte("package geometry\n\npub far: (): i32 = 9\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if code, _, errs := doc("", "geometry.origin"); code != 1 || errs != "oak doc: no public declaration named \"geometry.origin\"\n" {
		t.Errorf("oak doc geometry.origin with two packages named geometry: exit %d\n%s", code, errs)
	}
	if code, out, errs := doc("", "example.org/demo/other/geometry.far"); code != 0 || out != "package example.org/demo/other/geometry\n    pub far: fn()->i32\n\n" {
		t.Errorf("oak doc example.org/demo/other/geometry.far: exit %d\n%s%s", code, out, errs)
	}
}

// Where a name could be a directory, a declaration of the module, or a
// standard library package, they are tried in that order.
func TestNamesAreResolvedDirectoryDeclarationLibrary(t *testing.T) {
	module := demoModule(t)
	t.Chdir(module)
	// `endian` is a function of the module's package shapes and a package
	// of the standard library.
	if _, ok := stdlib.Packages["endian"]; !ok {
		t.Fatal("the standard library has no package endian: choose another name for this test")
	}
	if code, out, errs := doc("", "endian"); code != 0 || out != "package example.org/demo/shapes\n    pub endian: fn()->i32\n\n" {
		t.Errorf("oak doc endian in a module that declares endian: exit %d\n%s%s", code, out, errs)
	}
	// --package, a second name, and a qualified name each ask for the
	// library's package.
	for _, c := range []struct {
		spelling    string
		packageName string
		args        []string
	}{
		{"oak doc --package endian", "endian", nil},
		{"oak doc endian <name>", "", []string{"endian", firstPublic(t, "endian")}},
		{"oak doc endian.<name>", "", []string{"endian." + firstPublic(t, "endian")}},
	} {
		if code, out, errs := doc(c.packageName, c.args...); code != 0 || !strings.HasPrefix(out, "package endian\n") {
			t.Errorf("%s: exit %d\n%s%s", c.spelling, code, out, errs)
		}
	}
	// A directory of the name comes first.
	if code, out, errs := doc("", "geometry"); code != 0 || !strings.HasPrefix(out, "package example.org/demo/geometry\n") || strings.Contains(out, "shapes") {
		t.Errorf("oak doc geometry, a directory: exit %d\n%s%s", code, out, errs)
	}
	if err := os.Mkdir(filepath.Join(module, "bytes"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(module, "bytes", "b.oak"), []byte("package bytes\n\npub mine: (): i32 = 1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if code, out, errs := doc("", "bytes"); code != 0 || out != "package example.org/demo/bytes\n    pub mine: fn()->i32\n\n" {
		t.Errorf("oak doc bytes with a directory bytes: exit %d\n%s%s", code, out, errs)
	}
	if code, out, errs := doc("bytes"); code != 0 || !strings.HasPrefix(out, "package bytes\n") || strings.Contains(out, "mine") {
		t.Errorf("oak doc --package bytes with a directory bytes: exit %d\n%s%s", code, out, errs)
	}
}

// firstPublic is the name of a public function a standard library package
// declares.
func firstPublic(t *testing.T, library string) string {
	t.Helper()
	found := regexp.MustCompile(`(?m)^pub ([a-z_][a-z0-9_]*): \(`).FindStringSubmatch(stdlib.Packages[library])
	if found == nil {
		t.Fatalf("the standard library package %s declares no public function", library)
	}
	return found[1]
}

// Cross-package type names in struct fields, sum payloads, aliases, and
// function signatures are demangled in `oak doc` output rather than printed
// in internal mangled form (cli-dx finding 8 / S9).
func TestDemangledCrossPackageSignatures(t *testing.T) {
	root := t.TempDir()
	for name, text := range map[string]string{
		"oak.mod": "module example.org/cross\noak 0.1.0\n",
		"base/base.oak": `package base

// Shape is a transparent cross-package sum type.
pub Shape: type = Dot | Line: i32

// Handle is opaque outside base.
pub(opaque) Handle: type = struct { id: u32 }

// Box wraps a typed value.
pub Box[T]: type = struct { value: T }
`,
		"api/api.oak": `package api

import("example.org/cross/base")

// Packet embeds cross-package types directly.
pub Packet: type = struct { shape: base.Shape, handle: base.Handle, boxed: base.Box[u16] }

// MaybeShape wraps a cross-package sum payload.
pub MaybeShape: type = Empty | One: base.Shape

// AliasShape aliases a cross-package type.
pub AliasShape: type = base.Shape

// measure inspects a cross-package Shape.
pub measure: (s: base.Shape): i32 = s ? .Dot => 0 | .Line(n) => n
`,
	} {
		path := filepath.Join(root, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}

	code, out, errs := doc("", root)
	if code != 0 || errs != "" {
		t.Fatalf("oak doc %s: exit %d\n%s%s", root, code, out, errs)
	}
	if strings.Contains(out, "__") || strings.Contains(out, "example_dorg_") {
		t.Fatalf("oak doc leaked mangled cross-package identifier:\n%s", out)
	}
	for _, want := range []string{
		"package example.org/cross/api",
		"    // Packet embeds cross-package types directly.\n    pub Packet: type = record{boxed:example.org/cross/base.Box[u16],handle:example.org/cross/base.Handle,shape:example.org/cross/base.Shape}\n",
		"    // MaybeShape wraps a cross-package sum payload.\n    pub MaybeShape: type = sum{Empty|One(example.org/cross/base.Shape)}\n",
		"    // AliasShape aliases a cross-package type.\n    pub AliasShape: type = example.org/cross/base.Shape\n",
		"    // measure inspects a cross-package Shape.\n    pub measure: fn(example.org/cross/base.Shape)->i32\n",
	} {
		if !strings.Contains(out, want) {
			t.Errorf("oak doc output missing %q:\n%s", want, out)
		}
	}
}

// `oak doc` surfaces effects, forbids, laws, refinement `where` clauses,
// `(measured: lo, hi)` constants, and leading `//` doc comments on local
// packages without letting file headers or unrelated comments bleed onto
// undocumented declarations.
func TestModuleEffectsForbidsLawsRefinementsMeasuredAndDocComments(t *testing.T) {
	root := t.TempDir()
	for name, text := range map[string]string{
		"oak.mod": "module example.org/meta\noak 0.1.0\n",
		"lib/lib.oak": `package lib

// File header comment separated by a blank line must not attach to Slot.

// Slot indexes one of eight fixed entries.
// Valid values satisfy value < 8.
pub Slot: type = u16 where value < u16(8)

// TILE_SIZE is a measured tuning parameter.
pub TILE_SIZE: u32 (measured: 16, 256) = u32(64)

// emit_io declares an explicit host effect.
pub emit_io: (n: u32): u32 effects { Os.Syscall } = n

// pure_step asserts empty effects and forbids allocation.
pub pure_step: (n: u32): u32 effects { } forbids { Memory.Allocate } = n + u32(1)

// combine declares algebraic laws for regrouping.
pub combine: (a: f32, b: f32): f32 laws { commutative, associative, identity(0.0) } = a + b

// Device is a hardware port handle.
pub Device: type = struct { port: u32 }

// read returns the port without allocating.
pub fn (d: Device) read() -> u32 forbids { Memory.Allocate } = d.port

// Comment on a private helper must not attach to bare.
helper: (): u32 = u32(1)
pub bare: (): u32 = helper()
`,
	} {
		path := filepath.Join(root, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}

	code, out, errs := doc("", root)
	if code != 0 || errs != "" {
		t.Fatalf("oak doc %s: exit %d\n%s%s", root, code, out, errs)
	}
	for _, want := range []string{
		"    // Slot indexes one of eight fixed entries.\n    // Valid values satisfy value < 8.\n    pub Slot: type = u16 where (value < u16(8))\n",
		"    // TILE_SIZE is a measured tuning parameter.\n    pub TILE_SIZE: u32 (measured: 16, 256)\n",
		"    // emit_io declares an explicit host effect.\n    pub emit_io: fn(u32)->u32 effects { Os.Syscall }\n",
		"    // pure_step asserts empty effects and forbids allocation.\n    pub pure_step: fn(u32)->u32 effects { } forbids { Memory.Allocate }\n",
		"    // combine declares algebraic laws for regrouping.\n    pub combine: fn(f32,f32)->f32 laws { associative, commutative, identity(0.0) }\n",
		"    // read returns the port without allocating.\n    pub Device::read: receiver[Device].fn()->u32 forbids { Memory.Allocate }\n",
		"\n    pub bare: fn()->u32\n",
	} {
		if !strings.Contains(out, want) {
			t.Errorf("oak doc output missing %q:\n%s", want, out)
		}
	}
	if strings.Contains(out, "File header comment") {
		t.Errorf("file header comment bled onto declaration:\n%s", out)
	}
	if strings.Contains(out, "Comment on a private helper") {
		t.Errorf("private helper comment bled onto bare declaration:\n%s", out)
	}
	if strings.Contains(out, "::law::") {
		t.Errorf("law metadata leaked as separate synthetic export:\n%s", out)
	}

	// Filtering one declaration still shows its doc comment and laws/clauses.
	code, single, errs := doc("", root, "combine")
	if code != 0 || errs != "" {
		t.Fatalf("oak doc %s combine: exit %d\n%s%s", root, code, single, errs)
	}
	wantSingle := "package example.org/meta/lib\n    // combine declares algebraic laws for regrouping.\n    pub combine: fn(f32,f32)->f32 laws { associative, commutative, identity(0.0) }\n\n"
	if single != wantSingle {
		t.Errorf("oak doc filtered combine =\n%q\nwant\n%q", single, wantSingle)
	}
}

// Standard library documentation also displays measured bounds, laws, alias
// targets, and leading doc comments cleanly (`oak doc bytes`, `oak doc canon`,
// `oak doc std`).
func TestStandardLibraryMetadataAndComments(t *testing.T) {
	t.Chdir(t.TempDir())

	code, out, errs := doc("", "bytes", "equal")
	if code != 0 || errs != "" {
		t.Fatalf("oak doc bytes equal: exit %d\n%s%s", code, out, errs)
	}
	if !strings.Contains(out, "    // ") || !strings.Contains(out, "    pub equal: (left: []u8, right: []u8): Bool\n") {
		t.Errorf("oak doc bytes equal missing comment or signature:\n%s", out)
	}

	code, out, errs = doc("", "canon", "TILE_GROUPS")
	if code != 0 || errs != "" {
		t.Fatalf("oak doc canon TILE_GROUPS: exit %d\n%s%s", code, out, errs)
	}
	if !strings.Contains(out, "    pub TILE_GROUPS: u32 (measured: 16, 1024)\n") {
		t.Errorf("oak doc canon TILE_GROUPS missing measured range:\n%s", out)
	}

	code, out, errs = doc("", "canon", "plus")
	if code != 0 || errs != "" {
		t.Fatalf("oak doc canon plus: exit %d\n%s%s", code, out, errs)
	}
	if !strings.Contains(out, "    pub plus: (a: f32, b: f32): f32 laws { associative, commutative, identity(0.0) }\n") {
		t.Errorf("oak doc canon plus missing laws clause:\n%s", out)
	}

	code, out, errs = doc("", "std", "Optional")
	if code != 0 || errs != "" {
		t.Fatalf("oak doc std Optional: exit %d\n%s%s", code, out, errs)
	}
	if !strings.Contains(out, "    pub Optional[T]: type = Option[T]\n") {
		t.Errorf("oak doc std Optional malformed alias:\n%s", out)
	}
}
