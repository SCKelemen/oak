package pkgargs

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/diagnostic"
)

// A file given alone is the root package of one file
// (docs/spec/83-modules.md section 2), so a file and the directory that
// holds only that file are one program: what Compilation makes of
// `main.oak` and of `.` is accepted or refused alike, a refusal has the
// same phase, the same codes and the same places, and an accepted program
// is the same C, byte for byte.
//
// A file used to take a way of its own, chosen by what it imports, and
// the loader was not on it for a file that imports no package by path.
// Each program below gave two answers then; the comment on it says what
// the file gave. The first of them is the one that was reported: a nested
// module (section 3.5) was `unknown statement type: *ast.ModuleDeclaration`
// with the fallback code.
func TestFileAndItsDirectoryAgree(t *testing.T) {
	const manifest = "module example.org/agree\noak 0.1.0\n"
	for _, c := range []struct {
		name string
		// files are written under a fresh directory; the program is
		// p/main.oak.
		files map[string]string
		// code is the first error of the refusal, at line and column of
		// main.oak, or "" for a program that is accepted. file names the
		// file of that error when it is not main.oak.
		code         string
		line, column int
		file         string
	}{
		// The file was refused: OAK-T0000, unknown statement type.
		{name: "nested module", files: map[string]string{"p/main.oak": "module m {\n  pub g: (a: u32, b: u32): u32 = a + b + u32(40)\n}\nmain: (): i32 = i32_bits_u32(m.g(u32(1), u32(2)))\n"}},
		{name: "nested module of a nested module", files: map[string]string{"p/main.oak": "module outer {\n  module inner {\n    pub seven: (): u32 = u32(7)\n  }\n  pub g: (a: u32): u32 = a * inner.seven()\n}\nmain: (): i32 = i32_bits_u32(outer.g(u32(6)))\n"}},
		{name: "nested module whose type the root uses", files: map[string]string{"p/main.oak": "module geo {\n  pub Vec: type = struct { x: u32, y: u32 }\n  pub make: (x: u32, y: u32): Vec = Vec { x: x, y: y }\n}\ndouble: (v: geo.Vec): u32 = (v.x + v.y) * u32(2)\nmain: (): i32 = i32_bits_u32(double(geo.make(u32(10), u32(11))))\n"}},
		{name: "nested module beside import(std)", files: map[string]string{"p/main.oak": "import(std)\n\nmodule m {\n  pub g: (): u32 = u32(42)\n}\nmain: (): i32 = i32_bits_u32(m.g())\n"}},
		{name: "nested module in a module", files: map[string]string{"oak.mod": manifest, "p/main.oak": "module m {\n  pub g: (): u32 = u32(42)\n}\nmain: (): i32 = i32_bits_u32(m.g())\n"}},
		// The file was refused with OAK-T0000 and OAK-T1001, at other places.
		{name: "opaque type of a nested module", files: map[string]string{"p/main.oak": "module geo {\n  pub(opaque) Vec: type = struct { x: u32, y: u32 }\n  pub make: (x: u32, y: u32): Vec = Vec { x: x, y: y }\n}\nmain: (): i32 {\n  v: geo.Vec = geo.make(u32(10), u32(11))\n  i32_bits_u32(v.x)\n}\n"}, code: "OAK-M0110", line: 7, column: 17},
		{name: "private member of a nested module", files: map[string]string{"p/main.oak": "module m {\n  g: (a: u32): u32 = a + u32(40)\n}\nmain: (): i32 = i32_bits_u32(m.g(u32(3)))\n"}, code: compiler.CodeMemberNotExported, line: 4, column: 31},
		{name: "member a nested module lacks", files: map[string]string{"oak.mod": manifest, "p/main.oak": "module m {\n  pub g: (): u32 = u32(1)\n}\nmain: (): i32 = i32_bits_u32(m.h())\n"}, code: compiler.CodeNoSuchMember, line: 4, column: 31},
		{name: "nested module declared twice", files: map[string]string{"p/main.oak": "module m {\n  pub g: (): u32 = u32(1)\n}\nmodule m {\n  pub h: (): u32 = u32(2)\n}\nmain: (): i32 = i32_bits_u32(m.g())\n"}, code: compiler.CodeNestedModule, line: 4, column: 8},
		{name: "nested module that names the root", files: map[string]string{"p/main.oak": "module m {\n  pub g: (a: u32): u32 = helper(a)\n}\nhelper: (a: u32): u32 = a + u32(40)\nmain: (): i32 = i32_bits_u32(m.g(u32(2)))\n"}, code: "OAK-T1001", line: 2, column: 26},
		{name: "nested module as a value", files: map[string]string{"p/main.oak": "module m {\n  pub g: (): u32 = u32(1)\n}\nmain: (): i32 {\n  x := m\n  0\n}\n"}, code: compiler.CodeImportAlias, line: 5, column: 8},
		{name: "nested module beside a directory of its name", files: map[string]string{"oak.mod": manifest, "p/m/m.oak": "package m\n\npub g: (): u32 = u32(7)\n", "p/main.oak": "module m {\n  pub g: (): u32 = u32(42)\n}\nmain: (): i32 = i32_bits_u32(m.g())\n"}, code: compiler.CodeNestedModule, line: 1, column: 8},
		// The file was refused for the spelling of the name (OAK-M0108),
		// which was read before anything read the module.
		{name: "nested module whose name is reserved", files: map[string]string{"p/main.oak": "module a__b {\n  pub g: (): u32 = u32(1)\n}\nmain: (): i32 = 0\n"}, code: compiler.CodeNestedModule, line: 1, column: 8},
		// The file was accepted and built: nothing read its package clause.
		{name: "package clause that names no package", files: map[string]string{"p/main.oak": "package Main\n\nmain: (): i32 = 42\n"}, code: compiler.CodePackageClause, line: 1, column: 1},
		{name: "package clause twice", files: map[string]string{"p/main.oak": "package main\npackage main\n\nmain: (): i32 = 42\n"}, code: compiler.CodePackageClause, line: 2, column: 1},
		{name: "generic package as the root", files: map[string]string{"p/main.oak": "package main[T]\n\nmain: (): i32 = 42\n"}, code: compiler.CodeGenericPackageArity, line: 1, column: 1},
		{name: "package clause of another name", files: map[string]string{"p/main.oak": "package geometry\n\nmain: (): i32 = 42\n"}},
		// The file was refused: OAK-T1002, unknown type type.
		{name: "signature shape that nothing seals", files: map[string]string{"p/main.oak": "Hasher: type = { Key: type, hash: (Key) -> u64 }\n\nmain: (): i32 = 42\n"}},
		// The file was accepted and built: the manifest above it was not read.
		{name: "manifest that does not parse", files: map[string]string{"oak.mod": manifest + "nonsense here\n", "p/main.oak": "main: (): i32 = 42\n"}, code: compiler.CodeManifest, line: 3, column: 1, file: "oak.mod"},
		{name: "steady entry that names no function", files: map[string]string{"oak.mod": manifest + "steady example.org/agree/p nosuch\n", "p/main.oak": "main: (): i32 = 42\n"}, code: compiler.CodeManifest, line: 3, column: 1, file: "oak.mod"},
		{name: "steady entry of the file's package", files: map[string]string{"oak.mod": manifest + "steady example.org/agree/p work\n", "p/main.oak": "work: (): u32 = u32(42)\nmain: (): i32 = i32_bits_u32(work())\n"}},
		{name: "strict profile above a loop without a bound", files: map[string]string{"oak.mod": manifest + "profile strict\n", "p/main.oak": "count: (n: u32): u32 {\n  i: u32 = n\n  while i != u32(0) {\n    i = i - u32(1)\n  }\n  i\n}\n\nmain: (): i32 = i32_bits_u32(count(u32(3))) + 42\n"}, code: "OAK-D0103", line: 3, column: 3},
		// The loader resolves every requirement of the manifest before it
		// looks at what the file imports. A file that imports nothing, in a
		// project whose dependencies are not fetched, was checked alone;
		// it is refused at the requirement now, as its directory is.
		{name: "requirement the build cannot locate", files: map[string]string{"oak.mod": manifest + "require example.org/absent v1.0.0\n", "p/main.oak": "main: (): i32 = 42\n"}, code: compiler.CodeManifest, line: 3, column: 1, file: "oak.mod"},
		// The file said "typecheck failed" where the directory says
		// "modules failed", for one code at one place.
		{name: "function under the name of a primitive type", files: map[string]string{"p/main.oak": "u8: (a: u32): u32 = a\n\nmain: (): i32 = 42\n"}, code: "OAK-T1003", line: 1, column: 1},
		// The same on both ways before, and held here.
		{name: "type declared twice", files: map[string]string{"p/main.oak": "P: type = struct { x: u8 }\nP: type = struct { x: u32 }\n\nmain: (): i32 = 42\n"}, code: compiler.CodePackageClause, line: 2, column: 1},
		{name: "import below a declaration", files: map[string]string{"p/main.oak": "seven: (): u32 = u32(7)\n\nimport(std)\n\nmain: (): i32 = i32_bits_u32(seven())\n"}, code: compiler.CodeImportPlacement, line: 3, column: 1},
		{name: "reserved identifier", files: map[string]string{"p/main.oak": "a__b: (): u32 = u32(1)\n\nmain: (): i32 = 42\n"}, code: compiler.CodeReservedIdentifier, line: 1, column: 1},
		{name: "unbound name", files: map[string]string{"p/main.oak": "main: (): i32 {\n  missing\n}\n"}, code: "OAK-T1001", line: 2, column: 3},
		{name: "function under the name of a builtin", files: map[string]string{"p/main.oak": "len: (a: u32): u32 = a + u32(40)\n\nmain: (): i32 = i32_bits_u32(len(u32(2)))\n"}},
		// The file was built with a C helper for is_valid_utf8 and without
		// the core prelude, which the library's validator brings
		// (docs/spec/83-modules.md section 9): it declared Option, where the
		// directory is refused, and could not name it, where the directory
		// builds.
		{name: "utf8 builtin and a type named like the prelude", files: map[string]string{"p/main.oak": "Option: type = | Some: u32 | None\n\npick: (o: Option): u32 = o ?\n  | .Some(n) => n\n  | .None => u32(0)\n\nmain: (): i32 {\n  a: [1]u8 = [65]\n  is_valid_utf8(view(&a)) ? i32_bits_u32(pick(.Some(u32(42)))) | 1\n}\n"}, code: "OAK-T1003", line: 1, column: 1},
		{name: "utf8 builtin and a name of the prelude", files: map[string]string{"p/main.oak": "pick: (o: Option[u32]): u32 = o ?\n  | .Some(n) => n\n  | .None => u32(0)\n\nmain: (): i32 {\n  a: [1]u8 = [65]\n  is_valid_utf8(view(&a)) ? i32_bits_u32(pick(.Some(u32(42)))) | 1\n}\n"}},
		// The built program of the directory named the directory for the
		// file of the addition, where that of the file named the file.
		{name: "traps that name their file", files: map[string]string{"p/main.oak": "check: (a: u32): u32 {\n  assert(a == u32(1))\n  a\n}\nadd: (a: u8, b: u8): u8 = u8_trapping_add(a, b)\n\nmain: (): i32 = i32_bits_u32(check(u32(1))) + i32(add(u8(20), u8(21)))\n"}},
		{name: "package import", files: map[string]string{"p/main.oak": "import(\"cmp\")\n\nmain: (): i32 = cmp.is_equal(.Equal) ? 42 | 1\n"}},
		// The C of the file named another place than the C of the directory
		// in the comment above a helper the compiler derives.
		{name: "derived helper", files: map[string]string{"p/main.oak": "Point: type = struct { x: u32, y: u32 }\npoint_eq: (a: Point, b: Point): Bool = derive.equal\n\nmain: (): i32 = {\n  p: Point = Point { x: 1, y: 2 }\n  q: Point = Point { x: 1, y: 2 }\n  point_eq(p, q) ? 42 | 1\n}\n"}},
	} {
		t.Run(c.name, func(t *testing.T) {
			root := t.TempDir()
			for name, text := range c.files {
				path := filepath.Join(root, filepath.FromSlash(name))
				if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			t.Chdir(filepath.Join(root, "p"))
			var verdicts, emitted [2]string
			for i, target := range []string{"main.oak", "."} {
				comp, err := Compilation(target)
				if err != nil {
					t.Fatalf("%s: %v", target, err)
				}
				// What `oak vet` asks, and then what `oak build` emits.
				_, err = comp.WithCodegenChecks().SemanticModel().Get()
				verdicts[i] = verdict(root, err)
				if err == nil {
					text, err := comp.EmitC().Get()
					if err != nil {
						t.Fatalf("%s: accepted, and EmitC: %v", target, err)
					}
					emitted[i] = text
				}
			}
			want := "accepted"
			if c.code != "" {
				file := c.file
				if file == "" {
					file = "p/main.oak"
				}
				want = fmt.Sprintf("%s %s:%d:%d", c.code, file, c.line, c.column)
			}
			if first, _, _ := strings.Cut(strings.TrimPrefix(verdicts[1][strings.Index(verdicts[1], " ")+1:], ""), "\n"); c.code != "" && first != want {
				t.Errorf("the directory: %s, want its first error to be %s", verdicts[1], want)
			} else if c.code == "" && verdicts[1] != want {
				t.Errorf("the directory: %s, want %s", verdicts[1], want)
			}
			if verdicts[0] != verdicts[1] {
				t.Errorf("the file and its directory differ\n  main.oak: %s\n  .:        %s", strings.ReplaceAll(verdicts[0], "\n", "\n            "), strings.ReplaceAll(verdicts[1], "\n", "\n            "))
			}
			if emitted[0] != emitted[1] {
				t.Errorf("the file and its directory are accepted and emit different C:\n%s", firstDifference(emitted[0], emitted[1]))
			}
		})
	}
}

// verdict is what a check said, in a form two ways of giving one program
// can be compared in: "accepted", or the phase and then each error with
// its code and its place, the file named from root.
func verdict(root string, err error) string {
	if err == nil {
		return "accepted"
	}
	var rejected *compiler.DiagnosticError
	if !errors.As(err, &rejected) {
		return "failed: " + err.Error()
	}
	// The root is a temporary directory, which the system may name through
	// a link: a place is compared by the path below it.
	resolved, resolveErr := filepath.EvalSymlinks(root)
	if resolveErr != nil {
		resolved = root
	}
	out := rejected.Phase + ":"
	for _, d := range rejected.Diagnostics {
		if d == nil || d.Severity != diagnostic.SeverityError && rejected.Phase != "discipline" {
			continue
		}
		file := d.File
		if !filepath.IsAbs(file) {
			if abs, err := filepath.Abs(file); err == nil {
				file = abs
			}
		}
		for _, base := range []string{resolved, root} {
			if rel, err := filepath.Rel(base, file); err == nil && !strings.HasPrefix(rel, "..") {
				file = filepath.ToSlash(rel)
				break
			}
		}
		out += fmt.Sprintf(" %s %s:%d:%d\n", d.Code, file, d.Range.Start.Line+1, d.Range.Start.Character+1)
	}
	return strings.TrimRight(out, "\n")
}

// firstDifference shows the first line two texts differ on.
func firstDifference(a, b string) string {
	left, right := strings.Split(a, "\n"), strings.Split(b, "\n")
	for i := 0; i < len(left) && i < len(right); i++ {
		if left[i] != right[i] {
			return fmt.Sprintf("line %d\n  main.oak: %s\n  .:        %s", i+1, left[i], right[i])
		}
	}
	return fmt.Sprintf("%d lines and %d lines", len(left), len(right))
}
