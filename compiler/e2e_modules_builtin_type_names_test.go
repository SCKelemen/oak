package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/typechecker"
)

// What a type means without a declaration stays the checker's own when a
// package exports a type of the same name: adding an export to a package
// cannot change the meaning of, or break, a program that imports it
// qualified (docs/spec/83-modules.md section 3.4). The pass that reads
// type positions before the checker runs (unqualifiedTypeDiagnostics)
// listed the builtin types itself and lacked the constructors View, Span,
// Buffer and Str and the encodings of Str, so one exported `View` made
// `View[u8, R]` an error (OAK-M0117) in every package that imported its
// package, and one in a library package would have done so in every
// program that imports any library package. It also took the custody
// state of `Buffer[T, S]`, a marker and never a type, for a type. The
// pass now asks the checker for the names (typechecker.BuiltinTypeName,
// held to the resolver by
// typechecker.TestBuiltinTypeNamesAreWhatTheResolverKnows) and for the
// place of a custody state (typechecker.BufferCustodyState).

// shadowedBuiltins are the names the package of the tests exports as
// types: the eight the pass lacked and four it had.
var shadowedBuiltins = []string{
	"View", "Span", "Buffer", "Str", "Utf8", "Utf16", "Utf32", "Ascii",
	"Atomic", "Bool", "string", "u8",
}

// shadowedCustodyStates are two more: the state every buffer starts in
// and one a program chooses.
var shadowedCustodyStates = []string{"Host", "Device"}

// shadowsPackage is a package that exports a type under each of those
// names and uses one of them itself.
func shadowsPackage() string {
	var source strings.Builder
	source.WriteString("package shadows\n\n")
	for _, name := range append(append([]string{}, shadowedBuiltins...), shadowedCustodyStates...) {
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

Holder: type = struct { data: Buffer[u8], kept: Buffer[u8, Host], lent: Buffer[u8, Device], n: u32 }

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
// declaration, so the cases below are about the table the pass reads; a
// custody state is not in it, and neither is a name the checker does not
// know.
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
	for _, name := range append([]string{"Ptr", "Option", "T", "Shape"}, shadowedCustodyStates...) {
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

// A custody state is a marker wherever a type is written, not only in a
// record field: the transitions of docs/spec/92-ffi.md section 2.8.5 name
// their states in a parameter, a result and a local, and the program still
// compiles beside a package that exports types named Host and Device.
func TestE2EModulesCustodyStatesAreNotCapturedByImportedExports(t *testing.T) {
	_, err := New().WithPackageDir(writeModule(t, map[string]string{
		"oak.mod":             helloManifest,
		"shadows/shadows.oak": shadowsPackage(),
		"main.oak": "package main\n\nimport(\"example.com/hello/shadows\")\n" + custodyProgram +
			"\nused: (): i32 = shadows.width(shadows.View { w: 2 })\n",
	})).EmitC().Get()
	if err != nil {
		t.Fatalf("custody transitions beside exported types named like their states: %v", err)
	}
}

// The advice is not lost with the names. A bare View is no builtin form,
// so where a package exports a View the checker's unknown type is still
// restated with the spelling to write, and where only an unimported
// library package does, it still gains the import to add. A name that
// only spells a custody state somewhere else is reported as before, by
// the pass that runs first.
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

	expectUnqualifiedMember(t, map[string]string{
		"shadows/shadows.oak": shadowsPackage(),
		"main.oak": `package main
import("example.com/hello/shadows")
Holder: type = struct { lent: Buffer[u8, Device], n: u32 }
measure: (v: Device): i32 = 0
main: (): i32 = shadows.width(shadows.View { w: 2 })
`}, "modules", 4, 14, "package example.com/hello/shadows", "write shadows.Device")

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
