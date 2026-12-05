package compiler

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strings"
	"testing"
)

// An export defines the symbol the program asked for
// (docs/spec/92-ffi.md section 2.9.1; library request D73). The wrapper
// stands under an identifier of the emitter's, `oak_export_` and the
// symbol, and is bound to the symbol by an assembler label that holds it
// as a string, so no macro of a header of the unit reaches it. Written as
// an identifier, `export("sv_onstack")` beside the <stdlib.h> of macOS,
// which defines sv_onstack as sv_flags, defined the symbol sv_flags, and a
// symbol that a header defines as a function-like macro stopped the C
// compiler. An extern binding of a symbol the program itself exports takes
// the same label, so the two still meet, under the symbol asked; any other
// extern binding names its symbol after macro replacement, as it did
// (TestE2EExternSymbolRedirectedByAMacro).
//
// The macros of the first two tests are the tests' own, given to the C
// compiler as arguments; the third asks the host which symbols its headers
// define as another name.

// exportProgram exports twice under symbol. With bound it also binds the
// symbol with an extern and calls the export through the binding; without,
// main calls the Oak function. Either way it gives 42. bed are the lines
// that bring a header into the unit.
func exportProgram(bed, symbol string, bound bool) string {
	source := bed + "\nexport(\"" + symbol + "\") pub zq_twice: (zq_x: i32): i32 = zq_x + zq_x\n\n"
	if bound {
		return source + "zq_again: (zq_x: c.Int32): c.Int32 = c.extern(\"" + symbol + "\")\n\nmain: (): i32 { i32(zq_again(c.Int32(i32(21)))) }\n"
	}
	return source + "main: (): i32 { zq_twice(21) }\n"
}

// objectSymbols reads the external symbols of an object with nm: the ones
// it defines and the ones it leaves undefined, without the underscore a
// Mach-O symbol begins with. It reports false where there is no nm.
func objectSymbols(t *testing.T, object string) (defined, undefined map[string]bool, ok bool) {
	t.Helper()
	nm, err := exec.LookPath("nm")
	if err != nil {
		return nil, nil, false
	}
	out, err := exec.Command(nm, "-g", object).CombinedOutput()
	if err != nil {
		t.Fatalf("nm -g %s: %v\n%s", object, err, out)
	}
	defined, undefined = map[string]bool{}, map[string]bool{}
	for _, line := range strings.Split(string(out), "\n") {
		fields := strings.Fields(line)
		if len(fields) < 2 {
			continue
		}
		name := fields[len(fields)-1]
		if runtime.GOOS == "darwin" {
			name = strings.TrimPrefix(name, "_")
		}
		if fields[len(fields)-2] == "U" {
			undefined[name] = true
		} else {
			defined[name] = true
		}
	}
	return defined, undefined, true
}

// compileUnit compiles an emitted unit to an object, as a build does, with
// flags beside, and returns the object and what the C compiler said when
// it stopped.
func compileUnit(t *testing.T, cc, dir, name, unit string, flags ...string) (object, stopped string) {
	t.Helper()
	source := filepath.Join(dir, name+".c")
	object = filepath.Join(dir, name+".o")
	if err := os.WriteFile(source, []byte(unit), 0o644); err != nil {
		t.Fatal(err)
	}
	arguments := append(append([]string{"-std=c99", "-O1", "-ffp-contract=off"}, flags...), "-c", "-o", object, source)
	if out, err := exec.Command(cc, arguments...).CombinedOutput(); err != nil {
		return object, string(out)
	}
	return object, ""
}

func TestAnExportIsDefinedUnderTheSymbolAsked(t *testing.T) {
	unit, err := New().WithSource("exports.oak", exportProgram("", "zq_exported", false)).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"#define OAK_EXPORT_LABEL(symbol) OAK_EXPORT_LABEL_(__USER_LABEL_PREFIX__) symbol\n",
		"\ni32 oak_export_zq_exported( i32 zq_x ) __asm__(OAK_EXPORT_LABEL(\"zq_exported\"));\ni32 (zq_exported)( i32 zq_x );\n",
		"\ni32 oak_export_zq_exported( i32 zq_x ) {\n",
	} {
		if !strings.Contains(unit, want) {
			t.Errorf("the unit lacks %q", want)
		}
	}
	// The symbol stands in the unit as a string, in the wrapper's own
	// name, and as an identifier of its own in one declaration, which
	// defines nothing.
	if at := regexp.MustCompile(`[^A-Za-z0-9_"]zq_exported[^A-Za-z0-9_"]`).FindAllStringIndex(unit, -1); len(at) != 1 {
		t.Errorf("the unit writes the symbol as an identifier %d times, want once, in its declaration", len(at))
	}
	if t.Failed() {
		t.Logf("the unit's exports:\n%s", firstLines(unit[strings.Index(unit, "/* C ABI exports"):], 12))
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	dir := t.TempDir()
	// What a header of the unit may hold under the symbol's name: the
	// declarations stand in a header of the test's, included before the
	// unit as the unit's own headers are.
	header := func(name, text string) string {
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		return path
	}
	sameType := header("same.h", "#include <stdint.h>\nint32_t zq_exported(int32_t);\n")
	otherType := header("other.h", "long zq_exported(long, long);\n")
	for _, tt := range []struct {
		name  string
		flags []string
		stops string
	}{
		{"no macro", nil, ""},
		{"an object-like macro of the symbol", []string{"-Dzq_exported=zq_replaced"}, ""},
		{"a function-like macro of the symbol", []string{"-Dzq_exported(a)=zq_nothing"}, ""},
		{"a declaration of the symbol with the export's type", []string{"-include", sameType}, ""},
		// The two the C compiler stopped at when the wrapper stood under
		// the symbol, and stops at still.
		{"a declaration of the symbol with another type", []string{"-include", otherType}, "zq_exported"},
		{"a macro of the symbol that is no identifier", []string{"-Dzq_exported=12"}, "error"},
	} {
		object, stopped := compileUnit(t, cc, dir, "exports", unit, tt.flags...)
		if tt.stops != "" {
			if !strings.Contains(stopped, tt.stops) {
				t.Errorf("%s: the C compiler does not stop at the declaration of the symbol; it says:\n%s", tt.name, firstLines(stopped, 8))
			}
			continue
		}
		if stopped != "" {
			t.Errorf("%s: the C compiler stops at the unit:\n%s", tt.name, firstLines(stopped, 8))
			continue
		}
		defined, _, ok := objectSymbols(t, object)
		if !ok {
			t.Skip("no nm on PATH")
		}
		if !defined["zq_exported"] || defined["zq_replaced"] || defined["oak_export_zq_exported"] {
			t.Errorf("%s: the object does not define the symbol asked, zq_exported, and that alone for the export; it defines %v", tt.name, sortedNames(defined))
		}
	}
}

func sortedNames(set map[string]bool) []string {
	names := make([]string, 0, len(set))
	for name := range set {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// An extern binding of a symbol the program exports is bound by the
// export's label, so the program's own call reaches its own export under
// the symbol asked, whatever a header makes of the spelling. With the
// export alone under the string, the binding named the macro's
// replacement, which nothing defined, and the program did not link.
func TestE2EAnExternBindsTheProgramsOwnExport(t *testing.T) {
	source := exportProgram("", "zq_exported", true)
	comp := New().WithSource("bound.oak", source)
	unit, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if want := "extern int32_t oak_extern_zq_again( int32_t zq_x ) __asm__(OAK_EXPORT_LABEL(\"zq_exported\"));\n"; !strings.Contains(unit, want) {
		t.Errorf("the binding of the program's own export is not declared by the export's label; the unit lacks %q", want)
	}
	if strings.Contains(unit, "OAK_EXTERN_LABEL(zq_exported)") {
		t.Errorf("the binding names the symbol after macro replacement")
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	dir := t.TempDir()
	for _, flags := range [][]string{nil, {"-Dzq_exported=zq_replaced"}, {"-Dzq_exported(a)=zq_nothing"}} {
		if _, code, abnormal := buildAndRunFrom(t, "bound", comp, flags...); abnormal || code != 42 {
			t.Errorf("cc %v: exit = (%d, abnormal=%v), want 42", flags, code, abnormal)
		}
		object, stopped := compileUnit(t, cc, dir, "bound", unit, flags...)
		if stopped != "" {
			t.Errorf("cc %v: the C compiler stops at the unit:\n%s", flags, firstLines(stopped, 8))
			continue
		}
		defined, undefined, ok := objectSymbols(t, object)
		if !ok {
			continue
		}
		if !defined["zq_exported"] || defined["zq_replaced"] || undefined["zq_exported"] || undefined["zq_replaced"] {
			t.Errorf("cc %v: the object defines %v and leaves %v undefined; want zq_exported defined and neither name undefined", flags, sortedNames(defined), sortedNames(undefined))
		}
	}

	// A binding of a symbol the program does not export is a foreign
	// symbol's, after macro replacement, as it was.
	foreign, err := New().WithSource("foreign.oak", exportProgram("", "zq_exported", false)+"\nzq_magnitude: (zq_x: c.Int): c.Int = c.extern(\"zq_foreign\")\n").EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if want := "extern int oak_extern_zq_magnitude( int zq_x ) __asm__(OAK_EXTERN_LABEL(zq_foreign));\n"; !strings.Contains(foreign, want) {
		t.Errorf("the binding of a symbol the program does not export changed; the unit lacks %q", want)
	}
}

var plainReplacement = regexp.MustCompile(`^\(?\s*([A-Za-z][A-Za-z0-9_]*)\s*\)?$`)

// The symbols are the host's own: every object-like macro of the host
// that is another plain identifier, in a unit that holds <stdlib.h>
// (`sv_onstack`, `ru_first` and `ru_last` on macOS). For each: the export
// alone defines the symbol asked, by the object's symbol table; the export
// with an extern of the same program links, gives 42, defines the symbol
// asked and leaves nothing of either spelling undefined; and a C file that
// includes <stdlib.h> before the generated header calls the export through
// the header's prototype. A host that has no such macro has nothing to
// show here, and the two tests above hold the label with macros of their
// own.
func TestE2EAnExportUnderASymbolTheHostsHeadersRename(t *testing.T) {
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	const bed = "package main\n\nimport(\"processnative\")\n\nzq_args: (): u64 effects { Host.Read } = processnative.processnative_args_size()\n"
	module := func(source string) Compilation {
		return New().WithPackageDir(writeModule(t, map[string]string{"oak.mod": "module example.com/exports\noak 0.1.0\n", "main.oak": source}))
	}
	twin := module(exportProgram(bed, "zq_twin_symbol", true))
	twinUnit, err := twin.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if _, code, abnormal := buildAndRunFrom(t, "twin", twin); abnormal || code != 42 {
		t.Fatalf("the twin, under a symbol no header has: exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
	dir := t.TempDir()
	listing := filepath.Join(dir, "macros.c")
	if err := os.WriteFile(listing, []byte(twinUnit), 0o644); err != nil {
		t.Fatal(err)
	}
	listed, err := exec.Command(cc, "-std=c99", "-O1", "-dM", "-E", listing).Output()
	if err != nil {
		t.Skipf("the C compiler does not list the macros of a unit: %v", err)
	}
	macros := map[string]string{}
	for _, line := range strings.Split(string(listed), "\n") {
		if name, definition, isObject := strings.Cut(strings.TrimPrefix(line, "#define "), " "); isObject && strings.HasPrefix(line, "#define ") && !strings.Contains(name, "(") {
			macros[name] = strings.TrimSpace(definition)
		}
	}
	var renamed []string
	for name, definition := range macros {
		m := plainReplacement.FindStringSubmatch(definition)
		if m == nil || strings.Contains(name, "__") || strings.HasPrefix(name, "_") || strings.HasPrefix(name, "OAK_") || strings.HasPrefix(name, "oak_") {
			continue
		}
		if _, isMacro := macros[m[1]]; isMacro || m[1] == name || strings.Contains(m[1], "__") {
			continue
		}
		renamed = append(renamed, name)
	}
	sort.Strings(renamed)
	if len(renamed) == 0 {
		t.Skip("no header of this host's unit defines a name as another plain identifier")
	}
	if len(renamed) > 6 {
		renamed = renamed[:6]
	}
	shown := 0
	for _, symbol := range renamed {
		replacement := plainReplacement.FindStringSubmatch(macros[symbol])[1]
		alone := module(exportProgram(bed, symbol, false))
		unit, err := alone.EmitC().Get()
		if err != nil {
			continue // a symbol the front end does not take
		}
		shown++
		what := fmt.Sprintf("export(%q), which the host defines as %s", symbol, replacement)
		object, stopped := compileUnit(t, cc, dir, "alone", unit)
		if stopped != "" {
			t.Errorf("%s: the C compiler stops at the unit:\n%s", what, firstLines(stopped, 8))
			continue
		}
		if defined, _, ok := objectSymbols(t, object); ok && (!defined[symbol] || defined[replacement]) {
			t.Errorf("%s: the object defines %v, want the symbol asked", what, sortedNames(defined))
		}

		bound := module(exportProgram(bed, symbol, true))
		boundUnit, err := bound.EmitC().Get()
		if err != nil {
			t.Errorf("%s, bound by an extern: %v", what, err)
			continue
		}
		if _, code, abnormal := buildAndRunFrom(t, "bound", bound); abnormal || code != 42 {
			t.Errorf("%s, bound by an extern of the same program: exit = (%d, abnormal=%v), want 42", what, code, abnormal)
		}
		if object, stopped := compileUnit(t, cc, dir, "bound", boundUnit); stopped == "" {
			if defined, undefined, ok := objectSymbols(t, object); ok && (!defined[symbol] || defined[replacement] || undefined[symbol] || undefined[replacement]) {
				t.Errorf("%s, bound by an extern: the object defines %v and leaves %v undefined", what, sortedNames(defined), sortedNames(undefined))
			}
		} else {
			t.Errorf("%s, bound by an extern: the C compiler stops at the unit:\n%s", what, firstLines(stopped, 8))
		}

		// The header's prototype, in a C file that has included the
		// header that renames the symbol: the consumer's call and the
		// prototype are renamed alike, and the label names the symbol the
		// object defines.
		called := module(bed + "\nexport(\"" + symbol + "\") pub zq_twice: (zq_x: i32): i32 = zq_x + zq_x\n\nzq_probe: (): c.Int = c.extern(\"zq_probe_export\")\n\nmain: (): i32 { i32(zq_probe()) }\n")
		header, err := called.EmitHeader().Get()
		if err != nil {
			t.Errorf("%s: the header: %v", what, err)
			continue
		}
		if want := fmt.Sprintf("i32 (%s)( i32 oak_id_zq_x ) OAK_HEADER_SYMBOL(%q);\n", symbol, symbol); !strings.Contains(header, want) {
			t.Errorf("%s: the header lacks %q", what, want)
		}
		headerDir := t.TempDir()
		if err := os.WriteFile(filepath.Join(headerDir, "exports.h"), []byte(header), 0o644); err != nil {
			t.Fatal(err)
		}
		consumer := filepath.Join(headerDir, "consumer.c")
		if err := os.WriteFile(consumer, []byte("#include <stdlib.h>\n#include \"exports.h\"\nint zq_probe_export(void) { return (int)"+symbol+"(21); }\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if _, code, abnormal := buildAndRunFrom(t, "called", called, "-I"+headerDir, consumer); abnormal || code != 42 {
			t.Errorf("%s, called from a C file that includes <stdlib.h> before the header: exit = (%d, abnormal=%v), want 42", what, code, abnormal)
		}
	}
	t.Logf("%d symbols that this host's headers define as another name: %v", shown, renamed)
}
