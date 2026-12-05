package compiler

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/typechecker"
)

// An export may not define a function the generated C names as the host's
// (docs/spec/92-ffi.md section 2.9.3; library request D73): OAK-C0602, at
// the export, once the unit is emitted. The tests here emit and compile no
// C, so they run on every host and say the same on each: the reading is of
// the unit's text, which is one for every target.

// hostSectionsProgram is a program whose unit holds every host section the
// C emitter writes: the host boundary, the streams, the native clocks, the
// pages, the entropy source, the process inputs, a measured constant, a
// dispatched function, floats, vectors and atomics. Every name of its own
// carries zq.
const hostSectionsProgram = `package main

import("host")
import("streamnative")
import("timenative")
import("time")
import("pagesnative")
import("entropynative")
import("processnative")

zq_counter: Atomic[u64]

ZQ_KNOB: u32 (measured: 1, 1024) = 128

zq_bump: (): u64 = atomic_fetch_add_relaxed(zq_counter, u64(1))

zq_fds: (): i64 = host.host_stdout() + streamnative.streamnative_stdin()

zq_clock: (): Bool {
  zq_source: [1]time.TimeSource
  timenative.timenative_refresh(span(&zq_source))
}

zq_entropy: (zq_dst: [*]u8): Bool effects { Host.Entropy } = entropynative.entropynative_fill(zq_dst)

zq_args: (): u64 effects { Host.Read } = processnative.processnative_args_size()

zq_pages: (zq_p: c.Ptr): Bool effects { Memory.Allocate } = pagesnative.pagesnative_unmap(zq_p, u32(4096))

zq_norm: (zq_a: f32, zq_b: f32): f32 {
  sqrt(zq_a * zq_a + zq_b * zq_b)
}

zq_fill16: (zq_s: [*]u8): () {
  simd.store_u8x16(zq_s, u32(0), simd.splat_u8x16(u8(66)))
}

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

//@exports

main: (): i32 {
  zq_text: [4]u8 = [u8(7), u8(2), u8(7), u8(4)]
  zq_say: []u8 = str_bytes("OK\n")
  _ = host.host_write(host.host_stdout(), zq_say)
  assert(zq_sevens(view(&zq_text)) == u32(2))
  i32_bits_u32(zq_sevens(view(&zq_text)) + ZQ_KNOB - 88)
}
`

// emitModule emits the C of a program that imports packages of the
// library: a module of one file, as a file given to `oak build` is loaded.
func emitModule(t *testing.T, source string, tgt *target.Target) (CBuildOutput, error) {
	t.Helper()
	comp := moduleOf(t, source)
	if tgt != nil {
		comp = comp.WithTarget(*tgt)
	}
	return comp.EmitCBuild().Get()
}

// moduleOf writes source as the one file of a module and returns the
// module's compilation.
func moduleOf(t *testing.T, source string) Compilation {
	t.Helper()
	module := filepath.Join(t.TempDir(), "module")
	if err := os.MkdirAll(module, 0o755); err != nil {
		t.Fatal(err)
	}
	for name, text := range map[string]string{"oak.mod": "module example.com/host-exports\noak 0.1.0\n", "main.oak": source} {
		if err := os.WriteFile(filepath.Join(module, name), []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	return New().WithPackageDir(module)
}

// hostExportRefusals returns the diagnostics of a refusal of exports, or
// fails the test when err is anything else.
func hostExportRefusals(t *testing.T, err error) []*diagnostic.Diagnostic {
	t.Helper()
	var refusal *DiagnosticError
	if !errors.As(err, &refusal) || refusal.Phase != "exports" {
		t.Fatalf("want a refusal of the exports, got: %v", err)
	}
	for _, d := range refusal.Diagnostics {
		if invalid := d.Validate(); invalid != nil || d.Code != CodeHostExport || d.Severity != diagnostic.SeverityError || !d.HasPosition() {
			t.Fatalf("want %s as an error with a position, got (%v) %s", CodeHostExport, invalid, d.PlainText())
		}
	}
	return refusal.Diagnostics
}

// hostExportPlace is the file a refusal of a module's export is placed in:
// the tests compare the refusal without it.
var hostExportPlace = regexp.MustCompile(`(?m)^(error\[OAK-C0602\]: )\S*main\.oak:`)

// renderedRefusal is a refusal as a user reads it, without the directory
// of the test's module.
func renderedRefusal(d *diagnostic.Diagnostic) string {
	return hostExportPlace.ReplaceAllString(d.Rendered(nil), "${1}")
}

var (
	hostExportCalled = regexp.MustCompile(`^  = note: the generated C calls it at its line [0-9]+( \(and at [0-9]+ more\))?: .*[A-Za-z_]`)
	hostExportBound  = regexp.MustCompile(`^  = note: the generated C binds it at its line [0-9]+( \(and at [0-9]+ more\))?: extern .* __asm__\(`)
)

// The table, made from the unit and from no list: every name the text of
// the unit binds by a label or calls, that a program could export under,
// is exported, and each export is refused at its declaration with the
// place of the unit that names it. The same exports under symbols nobody
// names are emitted.
func TestAnExportUnderANameTheUnitNamesIsRefused(t *testing.T) {
	out, err := emitModule(t, hostSectionsProgram, nil)
	if err != nil {
		t.Fatalf("the program does not compile: %v", err)
	}
	references := codegen.HostReferences(out.C)
	var symbols []string
	labels := 0
	for name, reference := range references {
		// The emitter's own names, the unit's and C's keywords are refused
		// as export symbols before the unit is read (OAK-F0108, OAK-F0109).
		if strings.HasPrefix(name, "oak_") || codegen.FFISymbolClaim(name, false) != "" || !typechecker.ValidCSymbol(name) {
			continue
		}
		symbols = append(symbols, name)
		if reference.Label {
			labels++
		}
	}
	sort.Strings(symbols)
	// The host sections are there: the boundary's write by its label, and
	// the functions of the C library the sections call.
	for _, anchor := range []string{"write", "fprintf", "fflush", "abort", "read", "getenv", "strlen", "getentropy", "clock_gettime", "mmap", "munmap"} {
		if _, named := references[anchor]; !named {
			t.Errorf("the unit does not name %s", anchor)
		}
	}
	if reference := references["write"]; !reference.Label {
		t.Errorf("the unit names write at line %d and not by a label: %s", reference.Line, reference.Text)
	}
	if len(symbols) < 20 || labels < 1 {
		t.Fatalf("the unit names %d symbols a program could export under, %d by a label: %v", len(symbols), labels, symbols)
	}
	t.Logf("%d names of the unit's text, %d bound by a label: %s", len(symbols), labels, strings.Join(symbols, " "))

	exportsOf := func(symbolOf func(i int, name string) string) string {
		var declarations []string
		for i, name := range symbols {
			declarations = append(declarations, fmt.Sprintf("export(%q) pub zq_exported_%d: (zq_x: u32): u32 = zq_x + 40", symbolOf(i, name), i))
		}
		return strings.Replace(hostSectionsProgram, "//@exports", strings.Join(declarations, "\n\n"), 1)
	}
	_, err = emitModule(t, exportsOf(func(_ int, name string) string { return name }), nil)
	diagnostics := hostExportRefusals(t, err)
	if len(diagnostics) != len(symbols) {
		t.Fatalf("%d refusals for %d exports", len(diagnostics), len(symbols))
	}
	for i, name := range symbols {
		lines := strings.Split(diagnostics[i].Rendered(nil), "\n")
		title := fmt.Sprintf("export symbol %q is a function of the host that the generated C calls", name)
		place := hostExportCalled
		reach := fmt.Sprintf("  = note: an export defines its symbol in the program, so that call would reach zq_exported_%d and not the host's %s", i, name)
		if references[name].Label {
			place = hostExportBound
			reach = fmt.Sprintf("  = note: an export defines its symbol in the program, so a call through that binding would reach zq_exported_%d and not the host's %s", i, name)
		}
		if len(lines) < 4 || !strings.HasPrefix(lines[0], "error[OAK-C0602]: ") || !strings.HasSuffix(lines[0], ": "+title) ||
			!place.MatchString(lines[1]) || !strings.Contains(lines[1], name) || lines[2] != reach ||
			lines[3] != "  = help: export the function under a symbol the generated C does not call" {
			t.Errorf("%s: the refusal reads\n%s", name, strings.Join(lines, "\n"))
		}
	}

	twins, err := emitModule(t, exportsOf(func(i int, _ string) string { return fmt.Sprintf("zq_twin_%d", i) }), nil)
	if err != nil {
		t.Fatalf("the same exports under symbols nobody names: %v", err)
	}
	for i := range symbols {
		if wrapper := fmt.Sprintf("oak_export_zq_twin_%d( u32 zq_x ) __asm__(OAK_EXPORT_LABEL(\"zq_twin_%d\"));", i, i); !strings.Contains(twins.C, wrapper) {
			t.Errorf("the unit does not define %s", wrapper)
		}
	}
}

// The three programs that showed the class (export_host.go), each as the
// refusal a user reads. The line of the unit is the emitter's to move, so
// it is read as a number.
func TestTheRefusalOfAnExportTheUnitNames(t *testing.T) {
	number := regexp.MustCompile(`its line [0-9]+`)
	for _, c := range []struct {
		name, source, want string
	}{
		{"a label", `package main

import("host")

export("write") pub zq_own: (zq_x: u32): u32 = zq_x + 40

zq_say: (zq_bytes: []u8): i64 = host.host_write(host.host_stdout(), zq_bytes)

main: (): i32 {
  zq_text: []u8 = str_bytes("OK\n")
  zq_say(zq_text) == i64(3) ? i32(42) | i32(7)
}
`, `error[OAK-C0602]: 5:21: export symbol "write" is a function of the host that the generated C calls
  = note: the generated C binds it at its line N: extern ptrdiff_t oak_host_libc_write(int fd, const void *buf, size_t len) __asm__(OAK_HOST_LABEL("write"));
  = note: an export defines its symbol in the program, so a call through that binding would reach zq_own and not the host's write
  = help: export the function under a symbol the generated C does not call`},
		{"a call", `package main

import("entropynative")

export("getentropy") pub zq_own: (zq_p: c.Ptr, zq_n: c.Size): c.Int = c.Int(i32(0))

zq_fill: (zq_dst: [*]u8): Bool effects { Host.Entropy } = entropynative.entropynative_fill(zq_dst)

main: (): i32 {
  zq_buf: [32]u8
  zq_fill(span(&zq_buf)) ? i32(42) | i32(7)
}
`, `error[OAK-C0602]: 5:26: export symbol "getentropy" is a function of the host that the generated C calls
  = note: the generated C calls it at its line N (and at 1 more): if (getentropy(buf + done, n) != 0) { return -1; }
  = note: an export defines its symbol in the program, so that call would reach zq_own and not the host's getentropy
  = help: export the function under a symbol the generated C does not call`},
		{"the C compiler's own", `package main

export("bzero") pub zq_own: (zq_p: c.Ptr, zq_n: c.Size): () { }

main: (): i32 {
  zq_buf: [8192]u8
  i32_bits_u32(u32(zq_buf[u32(7)]) + 42)
}
`, `error[OAK-C0602]: 3:21: export symbol "bzero" is a function the C compiler may call on its own
  = note: the C compiler may call it where the unit copies, fills or compares storage
  = note: an export defines its symbol in the program, so such a call would reach zq_own and not the host's bzero
  = help: export the function under another symbol`},
	} {
		_, err := emitModule(t, c.source, nil)
		diagnostics := hostExportRefusals(t, err)
		if len(diagnostics) != 1 {
			t.Errorf("%s: %d refusals, want one", c.name, len(diagnostics))
			continue
		}
		if got := number.ReplaceAllString(renderedRefusal(diagnostics[0]), "its line N"); got != c.want {
			t.Errorf("%s: the refusal reads\n%s\nwant\n%s", c.name, got, c.want)
		}
		// Under a symbol nobody names the program is emitted.
		twin := regexp.MustCompile(`export\("[a-z]+"\)`).ReplaceAllString(c.source, `export("zq_twin_symbol")`)
		if _, err := emitModule(t, twin, nil); err != nil {
			t.Errorf("%s, under a symbol nobody names: %v", c.name, err)
		}
	}
}

// The five functions a C compiler may call on its own are refused in a
// hosted unit, whatever its text names, and are a freestanding program's
// to provide: a kernel or firmware defines memset.
func TestAnExportUnderAFunctionTheCCompilerCalls(t *testing.T) {
	hosted := []target.Target{
		{OS: target.OSDarwin, Arch: target.ArchArm64},
		{OS: target.OSLinux, Arch: target.ArchAmd64},
		{OS: target.OSLinux, Arch: target.ArchRiscv64},
		{OS: target.OSWasip1, Arch: target.ArchWasm32},
	}
	freestanding := []target.Target{
		{OS: target.OSFreestanding, Arch: target.ArchArm64},
		{OS: target.OSFreestanding, Arch: target.ArchRiscv64},
	}
	for _, symbol := range []string{"memcpy", "memmove", "memset", "memcmp", "bzero"} {
		source := fmt.Sprintf("export(%q) pub zq_own: (zq_a: c.Ptr, zq_n: c.Size): () { }\n\nmain: (): i32 = 42\n", symbol)
		for _, tgt := range hosted {
			_, err := New().WithSource("own.oak", source).WithTarget(tgt).EmitCBuild().Get()
			diagnostics := hostExportRefusals(t, err)
			want := fmt.Sprintf("error[OAK-C0602]: 1:%d: export symbol %q is a function the C compiler may call on its own\n", 16+len(symbol), symbol) +
				"  = note: the C compiler may call it where the unit copies, fills or compares storage\n" +
				fmt.Sprintf("  = note: an export defines its symbol in the program, so such a call would reach zq_own and not the host's %s\n", symbol) +
				"  = help: export the function under another symbol"
			if len(diagnostics) != 1 || diagnostics[0].Rendered(nil) != want {
				t.Errorf("%s for %s: the refusal reads\n%v\nwant\n%s", symbol, tgt, err, want)
			}
		}
		for _, tgt := range freestanding {
			out, err := New().WithSource("own.oak", source).WithTarget(tgt).EmitCBuild().Get()
			if err != nil {
				t.Errorf("%s for %s: %v", symbol, tgt, err)
				continue
			}
			if wrapper := fmt.Sprintf("__asm__(OAK_EXPORT_LABEL(%q));", symbol); !strings.Contains(out.C, wrapper) {
				t.Errorf("%s for %s: the unit does not define the export", symbol, tgt)
			}
		}
	}
}

// An extern binding that a package of the standard library declares names
// a function of the host, in the form the program's own bindings have. An
// export of its symbol is refused; without the package the symbol is
// nobody's, and the program's own binding of its own export stands
// (TestE2EAnExternBindsTheProgramsOwnExport).
func TestAnExportUnderASymbolTheStandardLibraryBinds(t *testing.T) {
	darwin := target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}
	const export = `export("objc_getClass") pub zq_own: (zq_x: u32): u32 = zq_x + 40
`
	_, err := emitModule(t, `package main

import("objc")

`+export+`
main: (): i32 {
  zq_name: [2]u8 = [u8(65), u8(0)]
  zq_class: c.Ptr = objc.objc_class(view(&zq_name))
  i32_bits_u32(zq_own(2))
}
`, &darwin)
	diagnostics := hostExportRefusals(t, err)
	want := `error[OAK-C0602]: 5:29: export symbol "objc_getClass" is a function of the host that the generated C calls
  = note: the standard library's package objc binds it for objc_getClass
  = note: an export defines its symbol in the program, so a call through that binding would reach zq_own and not the host's objc_getClass
  = help: export the function under a symbol the generated C does not call`
	if len(diagnostics) != 1 || renderedRefusal(diagnostics[0]) != want {
		t.Errorf("the refusal reads\n%v\nwant\n%s", err, want)
	}
	if _, err := emitModule(t, "package main\n\n"+export+"\nmain: (): i32 = i32_bits_u32(zq_own(2))\n", &darwin); err != nil {
		t.Errorf("the export in a program that does not import the package: %v", err)
	}
}

// A runner that wraps the unit in C text of its own hands the text over
// (WithHarness): the harness of `oak test` calls fork, and an export under
// it is refused as one under a function the unit calls is. The same
// program by itself, whose unit names no fork, is emitted.
func TestAnExportUnderAFunctionAHarnessCalls(t *testing.T) {
	const source = "export(\"fork\") pub zq_own: (): c.Int = c.Int(i32(0))\n\nmain: (): i32 = 42\n"
	const harness = "#include <unistd.h>\nstatic int oak_test_serve(void) {\n  pid_t pid = fork();\n  return pid < 0 ? (int)fork() : 0;\n}\n"
	comp := New().WithSource("own.oak", source)
	if _, err := comp.EmitCBuild().Get(); err != nil {
		t.Fatalf("the program by itself: %v", err)
	}
	_, err := comp.WithHarness(harness).EmitCBuild().Get()
	diagnostics := hostExportRefusals(t, err)
	want := `error[OAK-C0602]: 1:20: export symbol "fork" is a function of the host that the test harness calls
  = note: the test harness, which shares the C file of a test build with the program, calls it (and at 1 more): pid_t pid = fork();
  = note: an export defines its symbol in the program, so that call would reach zq_own and not the host's fork
  = help: export the function under a symbol the test harness does not call`
	if len(diagnostics) != 1 || diagnostics[0].Rendered(nil) != want {
		t.Errorf("the refusal reads\n%v\nwant\n%s", err, want)
	}
	// A harness that calls nothing the program exports changes nothing.
	if _, err := comp.WithHarness("static void oak_test_idle(void) { abort(); }\n").EmitCBuild().Get(); err != nil {
		t.Errorf("under a harness that does not call fork: %v", err)
	}
}
