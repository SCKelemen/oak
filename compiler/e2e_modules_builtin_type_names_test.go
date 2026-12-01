package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/typechecker"
)

// The names a type holds without a declaration stay the checker's own when
// a package exports a type of the same name (docs/spec/83-modules.md
// sections 1 and 3.2: a qualified import binds its alias and nothing
// else). The pass that reads type positions before the checker runs
// (unqualifiedTypeDiagnostics) listed the builtin types itself and lacked
// the constructors View, Span, Buffer and Str and the encodings of Str, so
// one exported `View` made `View[u8, R]` an error (OAK-M0117) in every
// package that imported its package, and one in a library package would
// have done so in every program that imports any library package. The
// pass now asks the checker (typechecker.BuiltinTypeName), which
// typechecker.TestBuiltinTypeNamesAreWhatTheResolverKnows holds to the
// resolver.

// shadowedBuiltins are the names the package of the tests exports as
// types: the eight the pass lacked, the custody state Host, and four it
// had.
var shadowedBuiltins = []string{
	"View", "Span", "Buffer", "Str", "Utf8", "Utf16", "Utf32", "Ascii", "Host",
	"Atomic", "Bool", "string", "u8",
}

// shadowsPackage is a package that exports a type under each of those
// names and uses one of them itself.
func shadowsPackage() string {
	var source strings.Builder
	source.WriteString("package shadows\n\n")
	for _, name := range shadowedBuiltins {
		source.WriteString("pub " + name + ": type = struct { w: i32 }\n")
	}
	source.WriteString("\npub width: (v: View): i32 = v.w\n")
	return source.String()
}

// usesBuiltins is a program that writes each of those names as the checker
// knows it, in a record field, a global, a parameter and a result, and
// reaches the package's own View through the qualifier. IMPORTS is its
// import statements and WIDTH the value it adds to 40.
const usesBuiltins = `package main

IMPORTS

Holder: type = struct { data: Buffer[u8], kept: Buffer[u8, Host], n: u32 }

counter: [1]Atomic[u32]

first[R]: (v: View[u8, R]): u8 = v[0]

store[R]: (s: Span[u8, R]): () {
  s[0] = u8(40)
}

utf8_length: (text: Str[Utf8]): u32 {
  units: []u8 = str_bytes(text)
  len(units)
}

utf16_units: (text: Str[Utf16]): u32 = u32(16)
utf32_units: (text: Str[Utf32]): u32 = u32(32)
ascii_units: (text: Str[Ascii]): u32 = u32(7)

same: (flag: Bool): Bool = flag

main: (): i32 {
  data: [3]u8
  store(span(&data))
  word: string = "ab"
  same(utf8_length(word) == u32(2)) ? i32(first(view(&data))) + WIDTH | 1
}
`

func usesBuiltinsProgram(imports, width string) string {
	return strings.NewReplacer("IMPORTS", imports, "WIDTH", width).Replace(usesBuiltins)
}

// Every name the tests shadow is one the checker knows without a
// declaration, so the cases below are about the table the pass reads.
func TestShadowedBuiltinTypeNamesAreTheCheckers(t *testing.T) {
	for _, name := range shadowedBuiltins {
		if !typechecker.BuiltinTypeName(name) || !builtinTypeName(name) {
			t.Errorf("%s is not a name the checker knows without a declaration", name)
		}
	}
	for _, name := range []string{"type", "Self"} {
		if !builtinTypeName(name) {
			t.Errorf("%s is no longer left alone in a type position", name)
		}
	}
	for _, name := range []string{"Ptr", "Device", "Option", "T", "Shape"} {
		if builtinTypeName(name) {
			t.Errorf("%s is taken for a builtin: an unqualified use of a package's %s would go unreported until the checker runs", name, name)
		}
	}
}

// A package of the program's own module exports the names. The program
// imports it, and every builtin form still means the builtin.
func TestE2EModulesBuiltinTypeNamesAreNotCapturedByImportedExports(t *testing.T) {
	expectBothBackends(t, map[string]string{
		"shadows/shadows.oak": shadowsPackage(),
		"main.oak": usesBuiltinsProgram(`import("example.com/hello/shadows")`,
			`shadows.width(shadows.View { w: 2 })`),
	}, 42)
}

// A library package exports the names and the program imports it: the
// same, for the standard library's side of the import.
func TestE2EModulesBuiltinTypeNamesAreNotCapturedByLibraryExports(t *testing.T) {
	withStdlibFixture(t, "shadows", shadowsPackage())
	expectBothBackends(t, map[string]string{
		"main.oak": usesBuiltinsProgram(`import("shadows")`, `shadows.width(shadows.View { w: 2 })`),
	}, 42)
}

// A library package exports the names and the program does not import
// it. A program that imports any library package is advised on the types
// it leaves undeclared; the builtins are not undeclared.
func TestE2EModulesUnimportedBuiltinTypeNameExportsReserveNothing(t *testing.T) {
	withStdlibFixture(t, "shadows", shadowsPackage())
	expectBothBackends(t, map[string]string{
		"main.oak": usesBuiltinsProgram(`import("bytes")`,
			`(bytes.range_fits(len(data), u32(1), u32(2)) ? i32(2) | i32(0))`),
	}, 42)
}

// The advice is not lost with the names. A bare View is no builtin form,
// so where a package exports a View the checker's unknown type is still
// restated with the spelling to write, and where only an unimported
// library package does, it still gains the import to add.
func TestE2EModulesUnqualifiedTypeNamedLikeABuiltinIsStillAdvisedOn(t *testing.T) {
	const bare = `package main
IMPORTS
measure: (v: View): i32 = 0
main: (): i32 = 0
`
	d := expectUnqualifiedMember(t, map[string]string{
		"shadows/shadows.oak": shadowsPackage(),
		"main.oak":            strings.Replace(bare, "IMPORTS", `import("example.com/hello/shadows")`, 1) + "\nused: (): i32 = shadows.width(shadows.View { w: 2 })\n",
	}, "typecheck", 3, 14, "package example.com/hello/shadows", "write shadows.View")
	if !strings.Contains(adviceText(d), `{ View } := import("example.com/hello/shadows")`) {
		t.Errorf("the advice lacks the import by name:\n%s", adviceText(d))
	}

	withStdlibFixture(t, "shadows", shadowsPackage())
	rejected := packageDiagnostics(t, map[string]string{
		"main.oak": strings.Replace(bare, "IMPORTS", `import("bytes")`, 1) + "\nused: (): Bool = bytes.range_fits(u32(3), u32(1), u32(2))\n",
	})
	unknown := findDiagnostic(rejected, typechecker.CodeUnknownType)
	if unknown == nil {
		t.Fatalf("expected %s for a bare View, got: %v", typechecker.CodeUnknownType, rejected)
	}
	if advice := adviceText(unknown); !strings.Contains(advice, `add import("shadows") and write shadows.View`) {
		t.Errorf("the unknown type lacks the import to add:\n%s", advice)
	}
}
