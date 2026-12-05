package codegen_test

import (
	"context"
	"debug/elf"
	"debug/macho"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/codegen"
)

// The reading of a unit's text is held to the unit's object
// (codegen/host_references.go; docs/spec/92-ffi.md section 2.9.3; library
// request D73). An export under a symbol that an object would import is
// the function the object then calls, so the refusal of such an export
// (OAK-C0602) must know every function an object imports. The test
// compiles the feature units with the host's C compiler, reads each
// object's symbol table, and asks of every symbol the object leaves
// undefined where the refusal knows it from:
//
//   - the unit's text binds it by a label or calls it (HostReferences);
//   - it is one of the functions a C compiler calls on its own
//     (CCompilerCalls);
//   - an extern binding names it. The program's own names the export when
//     the program exports that symbol (docs/spec/92-ffi.md section 2.9.1),
//     and the standard library's is read off the program
//     (compiler/export_host.go);
//   - it is a name C reserves for the implementation, which the C compiler
//     or a header of the host put there, and it is named below;
//   - it is an object of the host and no function, and it is named below.
//
// A symbol that is none of these fails the test: on a host whose C
// compiler calls a function on its own that is not among the five, or
// whose headers turn a call of the text into a call of another function,
// the refusal would miss an export under that name.

// hostSectionsProgram is a program whose unit holds every host section the
// C emitter writes (the program of compiler/export_host_test.go): beside
// headerNamesBase it reads a measured constant and dispatches a function
// on the processor's features, and it runs.
const hostSectionsProgram = headerNamesBase + `
ZQ_KNOB: u32 (measured: 1, 1024) = 128

zq_sevens: (zq_input: []u8) -> u32 dispatch { sve: zq_sevens_wide } {
  zq_i: u32 = u32(0)
  zq_n: u32 = u32(0)
  while zq_i < len(zq_input) {
    zq_n = zq_n + (zq_input[zq_i] == u8(7) ? u32(1) | u32(0))
    zq_i = zq_i + u32(1)
  }
  zq_n
}

zq_sevens_wide: (zq_input: []u8) -> u32 {
  zq_i: u32 = u32(0)
  zq_n: u32 = u32(0)
  while zq_i < len(zq_input) {
    zq_n = zq_n + (zq_input[zq_i] == u8(7) ? u32(1) | u32(0))
    zq_i = zq_i + u32(1)
  }
  zq_n
}

main: (): i32 {
  zq_text: [4]u8 = [u8(7), u8(2), u8(7), u8(4)]
  zq_say: []u8 = str_bytes("OK\n")
  _ = host.host_write(host.host_stdout(), zq_say)
  assert(zq_sevens(view(&zq_text)) == u32(2))
  i32_bits_u32(zq_sevens(view(&zq_text)) + ZQ_KNOB - 88)
}
`

// implementationSymbols are the symbols an object of a feature unit
// imports under a name C reserves for the implementation (C11 7.1.3: two
// underscores, or an underscore and a capital letter), each with where it
// comes from. The first group is read on darwin/arm64, where the test was
// made; the second was read off objects built for the other targets by
// their own drivers and is not run here.
var implementationSymbols = map[string]string{
	"__error":           "errno, a macro of <errno.h> on macOS",
	"__stderrp":         "stderr, a macro of <stdio.h> on macOS",
	"__stdoutp":         "stdout, a macro of <stdio.h> on macOS",
	"__memcpy_chk":      "memcpy, which <string.h> of macOS defines as a macro of the checked builtin",
	"__strcat_chk":      "strcat, the same way",
	"__stack_chk_fail":  "the stack protector",
	"__stack_chk_guard": "the stack protector",
	"__chkstk_darwin":   "the stack probe of a large frame (read off a unit of the examples)",

	"__bzero":          "bzero as Clang calls it on darwin/amd64",
	"__errno_location": "errno, a macro of <errno.h> on Linux",
}

// hostObjects are the objects of the host a unit names. An export is a
// function: under one of these names it meets the header's declaration of
// an object and the C compiler stops.
var hostObjects = map[string]bool{"stdin": true, "stdout": true, "stderr": true}

// externLabel is the label of an extern binding's declaration in a unit.
var externLabel = regexp.MustCompile(`__asm__\(OAK_EXTERN_LABEL\(([A-Za-z_][A-Za-z0-9_]*)\)\)`)

// importedSymbols reads the symbols an object leaves undefined, without
// the underscore a Mach-O object puts before a C name. It reports false
// for an object that is neither Mach-O nor ELF.
func importedSymbols(t *testing.T, path string) (symbols []string, read bool) {
	t.Helper()
	if object, err := macho.Open(path); err == nil {
		defer object.Close()
		if object.Symtab == nil {
			return nil, true
		}
		for _, symbol := range object.Symtab.Syms {
			// An undefined external symbol: no debugging entry (N_STAB,
			// 0xe0), the type N_UNDF (N_TYPE, 0x0e), external (N_EXT,
			// 0x01), and no size, which a common symbol has in its value.
			if symbol.Type&0xe0 == 0 && symbol.Type&0x0e == 0 && symbol.Type&0x01 != 0 && symbol.Value == 0 {
				symbols = append(symbols, strings.TrimPrefix(symbol.Name, "_"))
			}
		}
		return symbols, true
	}
	if object, err := elf.Open(path); err == nil {
		defer object.Close()
		all, err := object.Symbols()
		if err != nil && err != elf.ErrNoSymbols {
			t.Fatalf("%s: %v", path, err)
		}
		for _, symbol := range all {
			if symbol.Section == elf.SHN_UNDEF && symbol.Name != "" {
				symbols = append(symbols, symbol.Name)
			}
		}
		return symbols, true
	}
	return nil, false
}

func TestAnObjectImportsWhatItsUnitNames(t *testing.T) {
	cc := hostCompiler(t)
	dir := t.TempDir()
	programs := stopLinePrograms()
	programs["host sections"] = hostSectionsProgram
	units := 0
	byText, byLabel, byCompiler, byBinding, reserved := map[string]bool{}, map[string]bool{}, map[string]bool{}, map[string]bool{}, map[string]bool{}
	for name, source := range programs {
		generated, err := emitProgram(dir, source)
		if err != nil {
			t.Fatalf("%s: the program does not compile: %v", name, err)
		}
		unit, object := filepath.Join(dir, "unit.c"), filepath.Join(dir, "unit.o")
		if err := os.WriteFile(unit, []byte(generated), 0o600); err != nil {
			t.Fatal(err)
		}
		// What the C compiler calls on its own differs with how hard it
		// optimizes, so the unit is compiled at every level `oak build
		// --opt` offers.
		imported := map[string]bool{}
		compiled := true
		for _, level := range []string{"-O0", "-O1", "-O2", "-O3"} {
			ctx, cancel := context.WithTimeout(context.Background(), 10*time.Minute)
			words, err := exec.CommandContext(ctx, cc, "-std=c99", level, "-w", "-c", "-o", object, unit).CombinedOutput()
			cancel()
			if err != nil {
				// A program this host's C compiler does not take as it is
				// (an instruction set the host lacks) has no object to read.
				t.Logf("%s: left out, the C compiler stops at the unit as it is written (%s):\n%s", name, level, firstLines(string(words), 4))
				compiled = false
				break
			}
			symbols, read := importedSymbols(t, object)
			if !read {
				t.Skip("the host's objects are neither Mach-O nor ELF")
			}
			for _, symbol := range symbols {
				imported[symbol] = true
			}
		}
		if !compiled {
			continue
		}
		units++
		references := codegen.HostReferences(generated)
		externs := map[string]bool{}
		for _, binding := range externLabel.FindAllStringSubmatch(generated, -1) {
			externs[binding[1]] = true
		}
		for symbol := range imported {
			reference, named := references[symbol]
			switch {
			case named && reference.Label:
				byLabel[symbol] = true
			case named:
				byText[symbol] = true
			case codegen.CCompilerCalls(symbol):
				byCompiler[symbol] = true
			case externs[symbol]:
				byBinding[symbol] = true
			case implementationSymbols[symbol] != "":
				reserved[symbol] = true
			case hostObjects[symbol]:
			default:
				t.Errorf("%s: the object imports %s, which the unit's text neither binds nor calls, which no extern binding names and which is none of the functions a C compiler calls on its own: an export under it would be the function the object calls, and OAK-C0602 would not refuse it. Name it in codegen.cCompilerCalls if the C compiler calls it on its own, or in implementationSymbols if it is a reserved name of this host's", name, symbol)
			}
		}
	}
	if units < 5 {
		t.Fatalf("only %d of the feature units compile on this host", units)
	}
	// The reading is at work: the host boundary's write is bound by its
	// label, and a diagnostic is printed by a call of the text.
	if !byLabel["write"] || !byText["fprintf"] {
		t.Errorf("the objects import write by a label (%v) and fprintf by a call (%v); both are in every hosted unit that reports a failure", byLabel["write"], byText["fprintf"])
	}
	list := func(set map[string]bool) string {
		var names []string
		for name := range set {
			names = append(names, name)
		}
		sort.Strings(names)
		return strings.Join(names, " ")
	}
	t.Logf("%d units; their objects import, by a label of the text: %s; by a call of the text: %s; by the C compiler's own call: %s; by an extern binding: %s; under a reserved name: %s",
		units, list(byLabel), list(byText), list(byCompiler), list(byBinding), list(reserved))
}
