package doccmd

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// `oak doc` in a module that holds a generic package or a package that
// does not check (docs/spec/115-tooling.md section 1, "Generic packages"
// and the row of `oak doc`). The command printed its declarations from a
// snapshot of the whole module whatever it was asked for, so one generic
// package (OAK-M0305), or one package that does not check, stopped the
// documentation of every other.

// docModule writes a module with a program, a package `geo`, and what the
// extra files add, and returns its directory.
func docModule(t *testing.T, name string, extra map[string]string) string {
	t.Helper()
	files := map[string]string{
		"oak.mod":     "module example.com/" + name + "\noak 0.1.0\n",
		"main.oak":    "package main\n\nimport(\"example.com/" + name + "/geo\")\n\nmain: (): i32 = geo.sum(geo.Point { x: 20, y: 22 }) - 42\n",
		"geo/geo.oak": "package geo\n\npub Point: type = struct { x: i32, y: i32 }\npub sum: (p: Point): i32 = p.x + p.y\n",
	}
	for file, text := range extra {
		files[file] = text
	}
	root := t.TempDir()
	for file, text := range files {
		path := filepath.Join(root, filepath.FromSlash(file))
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
	docGeo  = "package example.com/{m}/geo\n    pub Point: type = record{x:i32,y:i32}\n    pub sum: fn(Point)->i32\n\n"
	docSum  = "package example.com/{m}/geo\n    pub sum: fn(Point)->i32\n\n"
	leftOut = "oak doc: example.com/generic/{p} ({d}) is a generic package and is left out: it is built where a package imports it with arguments (docs/spec/83-modules.md section 6.7)\n"
)

// docCase is one run of `oak doc`: the directory it is run in, below the
// module, its --package and its arguments, and what it gives. <mod> in a
// text is the module's directory.
type docCase struct {
	in      string
	pkg     string
	args    []string
	status  int
	stdout  string
	stderr  string
	because string
}

func runDocCases(t *testing.T, module, name string, cases []docCase) {
	t.Helper()
	for _, c := range cases {
		t.Chdir(filepath.Join(module, c.in))
		code, stdout, stderr := doc(c.pkg, c.args...)
		fill := strings.NewReplacer("{m}", name)
		stderr = strings.ReplaceAll(stderr, module, "<mod>")
		if code != c.status || stdout != fill.Replace(c.stdout) || stderr != fill.Replace(c.stderr) {
			t.Errorf("in %q, oak doc --package %q %q (%s):\n got: exit %d\n%s%s\nwant: exit %d\n%s%s", c.in, c.pkg, c.args, c.because,
				code, stdout, stderr, c.status, fill.Replace(c.stdout), fill.Replace(c.stderr))
		}
	}
}

// A generic package is left out of what `oak doc` documents, with a line
// on standard error that names it, and the rest is documented: the status
// is the rest's. What names the generic package by its import path asks
// for it as a root and is refused, as before.
func TestGenericPackageIsLeftOutOfTheDocumentation(t *testing.T) {
	module := docModule(t, "generic", map[string]string{
		"main.oak":             "package main\n\nimport(\"example.com/generic/geo\")\nbytes := import(\"example.com/generic/pair\")[u8]\n\nmain: (): i32 = geo.sum(geo.Point { x: 20, y: 22 }) - 41 - i32_bits_u32(bytes.one())\n",
		"pair/pair.oak":        "package pair[T]\n\npub Pair: type = struct { first: T, second: T }\npub one: (): u32 = u32(1)\n",
		"pair/table/table.oak": "package table[K, V]\n\npub two: (): u32 = u32(2)\n",
		"pair/plain/plain.oak": "package plain\n\npub three: (): u32 = u32(3)\n",
	})
	line := func(pkg, dir string) string {
		return strings.NewReplacer("{p}", pkg, "{d}", dir).Replace(leftOut)
	}
	const plain = "package example.com/{m}/pair/plain\n    pub three: fn()->u32\n\n"
	refused := "oak doc: modules failed:\nerror[OAK-M0305]: <mod>/pair/pair.oak:1:1: generic package example.com/generic/pair cannot be the root of a build\n"
	runDocCases(t, module, "generic", []docCase{
		{"", "", nil, 0, docGeo + plain, line("pair", "pair") + line("pair/table", filepath.Join("pair", "table")), "the module"},
		{"", "", []string{"sum"}, 0, docSum, line("pair", "pair") + line("pair/table", filepath.Join("pair", "table")), "a name, looked for in every package that is built"},
		{"", "", []string{"geo"}, 0, docGeo, "", "a directory that holds no generic package"},
		{"geo", "", nil, 0, docGeo, "", "the same from inside it"},
		{"", "", []string{"geo.sum"}, 0, docSum, "", "a qualified name builds its one package"},
		{"", "example.com/generic/geo", nil, 0, docGeo, "", "an import path builds its one package"},
		{"", "", []string{"pair"}, 0, plain, line("pair", "pair") + line("pair/table", filepath.Join("pair", "table")), "a directory: the packages under it, the generic ones left out"},
		{"pair", "", nil, 0, plain, line("pair", ".") + line("pair/table", "table"), "the same from inside it, the directories named from there"},
		{"", "", []string{filepath.Join("pair", "table")}, 1, "(no public declarations)\n", line("pair/table", filepath.Join("pair", "table")), "a directory that holds a generic package alone"},
		{"", "", []string{"two"}, 1, "", line("pair", "pair") + line("pair/table", filepath.Join("pair", "table")) + "oak doc: no public declaration named \"two\"\n", "a name that only a generic package declares"},
		{"", "example.com/generic/pair", nil, 1, "", refused, "the generic package by its import path"},
		{"", "", []string{"pair.one"}, 1, "", refused, "a qualified name of the generic package"},
	})
	// A name that is a standard library package is looked for in the
	// module first (docs/spec/115-tooling.md section 1, the row of `oak
	// doc`): the library's package is documented, and the line says which
	// package of the module was not asked.
	t.Chdir(module)
	code, stdout, stderr := doc("", "bytes")
	if code != 0 || !strings.HasPrefix(stdout, "package bytes\n") || stderr != line("pair", "pair")+line("pair/table", filepath.Join("pair", "table")) {
		t.Errorf("oak doc bytes in the module: exit %d\n%s%s", code, stdout[:min(len(stdout), 200)], stderr)
	}
}

// `oak doc dir` builds the packages under the directory and not the
// module: it used to fail with the error of a package elsewhere in the
// module. The module, and a name looked for in it, still need every
// package to check.
func TestDirectoryIsDocumentedWithoutTheRestOfItsModule(t *testing.T) {
	module := docModule(t, "refused", map[string]string{
		"bad/bad.oak":   "package bad\n\npub wrong: (n: u32): u32 = missing(n)\n",
		"geo/in/in.oak": "package in\n\npub four: (): u32 = u32(4)\n",
	})
	const in = "package example.com/{m}/geo/in\n    pub four: fn()->u32\n\n"
	refused := "typecheck failed:\nerror[OAK-T1001]: <mod>/bad/bad.oak:3:28: [type error] undefined variable: missing\n"
	runDocCases(t, module, "refused", []docCase{
		{"", "", []string{"geo"}, 0, docGeo + in, "", "a directory beside the package that does not check"},
		{"geo", "", nil, 0, docGeo + in, "", "the same from inside it"},
		{"", "", []string{filepath.Join("geo", "in")}, 0, in, "", "a directory below it"},
		{"", "", []string{"geo", "sum"}, 0, docSum, "", "a name in a directory"},
		{"", "", []string{"bad"}, 1, "", "oak doc: package example.com/refused/bad: " + refused, "the directory of the package that does not check"},
		{"", "", nil, 1, "", "oak doc: package example.com/refused/bad: " + refused, "the module"},
		{"", "", []string{"sum"}, 1, "", "oak doc: package example.com/refused/bad: " + refused, "a name, looked for in every package"},
		{"", "example.com/refused/geo", nil, 0, docGeo, "", "an import path builds its one package, as before"},
	})
}

// A package with a nested module is documented from a directory as it was:
// the directory's own declarations, built with its nested module, where
// the single-package snapshot refuses such a package.
func TestDirectoryWithANestedModuleIsDocumentedAsBefore(t *testing.T) {
	module := docModule(t, "nested", map[string]string{
		"shapes/shapes.oak": "package shapes\n\nmodule inner {\n  pub five: (): u32 = u32(5)\n}\n\npub sides: (): u32 = inner.five()\n",
	})
	runDocCases(t, module, "nested", []docCase{
		{"", "", []string{"shapes"}, 0, "package example.com/{m}/shapes\n    pub sides: fn()->u32\n\n", "", "a directory whose package declares a nested module"},
		{"", "", nil, 0, docGeo + "package example.com/{m}/shapes\n    pub sides: fn()->u32\n\npackage example.com/{m}/shapes/inner\n    pub five: fn()->u32\n\n", "", "the module lists the nested module as a package"},
	})
}
