package compiler

import (
	"bytes"
	"debug/elf"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// Linkage of what a build emits (docs/spec/90-backend.md section 9a; review
// c-backend finding 14). An object holds the library's exports as symbols
// and nothing else of the program: its private functions, its globals and
// tables, the prelude and the runtime helpers are internal, so two Oak
// libraries built apart link into one program; and a header's guard names
// what the header declares, so two headers are included together.

// linkageLibrary is a library with one of everything a translation unit
// defines beside its exports: a mutable global, a constant table, a record,
// a recursive function, a forced-inline leaf, a dispatched function with
// its processor probe, the prelude, and a string written through the host
// boundary. Every private name is the same in each library built from it;
// the exports differ, and so does what `helper` adds, so a call bound to
// the other library's helper changes the result.
func linkageLibrary(name string, bias int) string {
	return fmt.Sprintf(`package %[1]s

host := import("host")

COUNTER: u32 = 0
TABLE: [4]u8 = [4]u8{ 1, 2, 3, 4 }

Rec: type = struct { a: u32, b: u32 }

spin: (n: u32): u32 = n == u32(0) ? u32(0) | spin(n - u32(1))

helper: (a: i32): i32 = a + i32(%[2]d)

bump: (): u32 {
  COUNTER = COUNTER + u32(1) + spin(u32(2))
  COUNTER
}

sum: (v: []u8): u32 {
  t: u32 = 0
  i: u32 = 0
  while i < len(v) {
    t = t + u32(v[i])
    i = i + u32(1)
  }
  t
}

count_sevens: (input: []u8) -> u32 dispatch { sve: count_sevens_wide } {
  i: u32 = u32(0)
  n: u32 = u32(0)
  while i < len(input) {
    n = n + (input[i] == u8(7) ? u32(1) | u32(0))
    i = i + u32(1)
  }
  n
}

count_sevens_wide: (input: []u8) -> u32 {
  i: u32 = u32(0)
  n: u32 = u32(0)
  while i < len(input) {
    n = n + (input[i] == u8(7) ? u32(1) | u32(0))
    i = i + u32(1)
  }
  n
}

pub %[1]s_run: (a: i32): i32 {
  local: [4]u8 = [4]u8{ 7, 2, 7, 4 }
  r: Rec = Rec{ a: bump(), b: sum(view(&local)) + u32(TABLE[u32(1)]) }
  helper(a) - i32(%[2]d) + i32_bits_u32(r.a + r.b - u32(23)) + i32_bits_u32(count_sevens(view(&local))) - i32(2)
}

pub %[1]s_say: (): Bool = host.host_write_all(host.host_stdout(), text_literal("%[1]s\n"))
`, name, bias)
}

var headerGuardLine = regexp.MustCompile(`(?m)^#ifndef (OAK_MAIN_[0-9A-F]{8}_H)$`)

// Two libraries, each built from its own module into C, a header and an
// object, are linked with a C program that includes both headers. The
// program runs, each export reaches its own library's private functions,
// and each object's external symbols are its exports and the weak host
// hooks.
func TestE2ETwoLibrariesLinkIntoOneCProgram(t *testing.T) {
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	dir := t.TempDir()
	libraries := []struct {
		name string
		bias int
	}{{"one", 7}, {"two", 100}}
	var objects []string
	guards := map[string]string{}
	for _, lib := range libraries {
		root := writeModule(t, map[string]string{
			"oak.mod":                          "module example.com/" + lib.name + "\noak 0.1.0\n",
			lib.name + "/" + lib.name + ".oak": linkageLibrary(lib.name, lib.bias),
		})
		comp := New().WithPackageDir(filepath.Join(root, lib.name))
		code, err := comp.EmitC().Get()
		if err != nil {
			t.Fatalf("%s: %v", lib.name, err)
		}
		for _, want := range []string{
			"OAK_PRIVATE u32 oak_spin( u32 n );",
			"OAK_INLINE i32 oak_helper( i32 a );",
			"OAK_PRIVATE u32 oak_bump( void );",
			"OAK_PRIVATE u32 oak_count_sevens( oak_view_u8 input );",
			"static u32 COUNTER = 0;",
			"static void oak_cpu_init(void) {",
			fmt.Sprintf("\ni32 oak_%s_run( i32 a );", lib.name),
			fmt.Sprintf("\nBool oak_%s_say( void );", lib.name),
		} {
			if !strings.Contains(code, want) {
				t.Fatalf("%s: the emitted C lacks %q", lib.name, want)
			}
		}
		// One flag gives every function its symbol back, for a build that
		// reads the assembly or enters through a private function.
		for _, want := range []string{
			"#ifdef OAK_ALL_SYMBOLS\n#define OAK_PRIVATE\n#else\n#define OAK_PRIVATE static\n#endif\n",
			"#ifdef OAK_ALL_SYMBOLS\n#define OAK_INLINE extern inline __attribute__((always_inline))\n#else\n#define OAK_INLINE static inline __attribute__((always_inline))\n#endif\n",
		} {
			if !strings.Contains(code, want) {
				t.Fatalf("%s: the emitted C lacks %q", lib.name, want)
			}
		}
		header, err := comp.EmitHeader().Get()
		if err != nil {
			t.Fatalf("%s header: %v", lib.name, err)
		}
		guard := headerGuardLine.FindStringSubmatch(header)
		if guard == nil {
			t.Fatalf("%s: the header's guard is not derived from its contents:\n%s", lib.name, firstLines(header, 4))
		}
		if !strings.Contains(header, "#define "+guard[1]+"\n") || !strings.Contains(header, "#endif /* "+guard[1]+" */") {
			t.Fatalf("%s: the header does not define and close %s", lib.name, guard[1])
		}
		if other, taken := guards[guard[1]]; taken {
			t.Fatalf("%s and %s share the include guard %s", other, lib.name, guard[1])
		}
		guards[guard[1]] = lib.name
		for _, want := range []string{fmt.Sprintf("i32 (oak_%s_run)( i32 oak_id_a );", lib.name), fmt.Sprintf("Bool (oak_%s_say)( void );", lib.name)} {
			if !strings.Contains(header, want) {
				t.Fatalf("%s: the header lacks %q", lib.name, want)
			}
		}
		// Only the library's own exports: no private function, no global,
		// no processor probe, and no definition of the host's write hook,
		// which every file that included the header would define again.
		for _, private := range []string{"oak_helper", "oak_spin", "oak_bump", "oak_host_libc_write", "oak_cpu_init", "COUNTER"} {
			if strings.Contains(header, private) {
				t.Fatalf("%s: the header names %q", lib.name, private)
			}
		}
		cPath, hPath, oPath := filepath.Join(dir, lib.name+".c"), filepath.Join(dir, lib.name+".h"), filepath.Join(dir, lib.name+".o")
		if err := os.WriteFile(cPath, []byte(code), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(hPath, []byte(header), 0o644); err != nil {
			t.Fatal(err)
		}
		if out, err := exec.Command(cc, "-std=c99", "-O1", "-ffp-contract=off", "-c", "-o", oPath, cPath).CombinedOutput(); err != nil {
			t.Fatalf("%s: cc: %v\n%s", lib.name, err, out)
		}
		objects = append(objects, oPath)
		checkExternalSymbols(t, oPath, []string{"oak_" + lib.name + "_run", "oak_" + lib.name + "_say"})
	}

	// one_run(20) is 20 and two_run(22) is 22 only if each calls its own
	// helper, counts in its own COUNTER and probes into its own word.
	consumer := `#include "one.h"
#include "two.h"
#include "one.h"
int main(void) {
  (void)oak_one_say();
  (void)oak_two_say();
  return (int)(oak_one_run(20) + oak_two_run(22));
}
`
	consumerPath, consumerObject := filepath.Join(dir, "main.c"), filepath.Join(dir, "main.o")
	if err := os.WriteFile(consumerPath, []byte(consumer), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, dialect := range []string{"-std=c99", "-std=c11"} {
		if out, err := exec.Command(cc, dialect, "-O1", "-I"+dir, "-c", "-o", consumerObject, consumerPath).CombinedOutput(); err != nil {
			t.Fatalf("a C file that includes both headers does not compile (%s): %v\n%s", dialect, err, out)
		}
	}
	binary := filepath.Join(dir, "program")
	link := append([]string{"-o", binary, consumerObject}, objects...)
	if out, err := exec.Command(cc, append(link, "-lm")...).CombinedOutput(); err != nil {
		t.Fatalf("the two libraries do not link into one program: %v\n%s", err, out)
	}
	stdout, code, abnormal := runE2EBinary(t, binary)
	if abnormal || code != 42 || stdout != "one\ntwo\n" {
		t.Fatalf("exit = (%d, abnormal=%v), stdout %q; want 42 and both lines", code, abnormal, stdout)
	}
}

func firstLines(text string, n int) string {
	lines := strings.SplitN(text, "\n", n+1)
	if len(lines) > n {
		lines = lines[:n]
	}
	return strings.Join(lines, "\n")
}

// checkExternalSymbols holds an object's defined external symbols to the
// exports named and the weak hooks of the host boundary
// (docs/spec/90-backend.md section 2a), which every object may define and
// the linker merges. It reads them with nm, and checks nothing without it.
func checkExternalSymbols(t *testing.T, object string, exports []string) {
	t.Helper()
	nm, err := exec.LookPath("nm")
	if err != nil {
		return
	}
	out, err := exec.Command(nm, "-g", object).CombinedOutput()
	if err != nil {
		t.Fatalf("nm -g %s: %v\n%s", object, err, out)
	}
	want := map[string]bool{}
	for _, name := range exports {
		want[name] = true
	}
	var extra []string
	for _, line := range strings.Split(string(out), "\n") {
		fields := strings.Fields(line)
		if len(fields) < 2 || fields[len(fields)-2] == "U" {
			continue
		}
		name := fields[len(fields)-1]
		if runtime.GOOS == "darwin" {
			name = strings.TrimPrefix(name, "_")
		}
		switch {
		case want[name]:
			delete(want, name)
		case strings.HasPrefix(name, "oak_host_"):
		default:
			extra = append(extra, name)
		}
	}
	if len(extra) != 0 {
		sort.Strings(extra)
		t.Errorf("%s defines external symbols that are not exports: %v", filepath.Base(object), extra)
	}
	for name := range want {
		t.Errorf("%s does not define the export %s", filepath.Base(object), name)
	}
}

// A function that is not exported keeps external linkage where assembly
// names it: a unit with natively lowered bodies is linked against its
// companion object by symbol.
func TestLinkageKeepsSymbolsAssemblyNames(t *testing.T) {
	source := "helper: (a: u32): u32 = a + u32(7)\n\npub once: (a: u32): u32 = helper(a) * u32(2)\n\nmain: (): i32 = i32_bits_u32(once(u32(14)))\n"
	plain, err := New().WithSource("lib.oak", source).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"OAK_INLINE u32 oak_helper( u32 a );", "\nu32 oak_once( u32 a );", "\ni32 oak_main( void );"} {
		if !strings.Contains(plain, want) {
			t.Fatalf("the C lane lacks %q:\n%s", want, plain)
		}
	}
	if !hostAsmArch(target.Host()) {
		return
	}
	native, err := New().WithSource("lib.oak", source).WithNativeBodies().WithNativeAsm().EmitNative(HostObjectFormat()).Get()
	if err != nil {
		t.Fatal(err)
	}
	if native.Object == nil {
		t.Skip("no body of the program is lowered natively on this host")
	}
	if strings.Contains(native.C, "OAK_PRIVATE") || strings.Contains(native.C, "#define OAK_INLINE static inline") {
		t.Fatalf("a unit linked against assembly gave a function internal linkage:\n%s", native.C)
	}
	if !strings.Contains(native.C, "#define OAK_INLINE extern inline __attribute__((always_inline))") {
		t.Fatalf("a unit linked against assembly must keep the external definition of its helpers")
	}
}

// hostAsmArch reports a host the native lanes lower for.
func hostAsmArch(t target.Target) bool {
	return t.Arch == target.ArchArm64 || t.Arch == target.ArchRiscv64
}

// The Oak assembler's object of a freestanding module (`oak build --link
// oak`) is a library its user links: the exports and the entry function
// are global, every other function is local, and two modules with private
// functions of one name link.
func TestE2ETwoFreestandingObjectsLink(t *testing.T) {
	modules := []struct{ name, source, export string }{
		{"one", "helper: (a: u32): u32 = a + u32(7)\n\nspin: (n: u32): u32 = n == u32(0) ? u32(0) | spin(n - u32(1))\n\npub once: (a: u32): u32 = helper(a) + spin(u32(3))\n", "oak_once"},
		{"two", "helper: (a: u32): u32 = a * u32(2)\n\nspin: (n: u32): u32 = n == u32(0) ? u32(1) | spin(n - u32(1))\n\npub twice: (a: u32): u32 = helper(a) + spin(u32(3))\n\nmain: (): i32 = i32_bits_u32(twice(u32(20)))\n", "oak_twice"},
	}
	for _, tgt := range []target.Target{
		{OS: target.OSFreestanding, Arch: target.ArchArm64},
		{OS: target.OSFreestanding, Arch: target.ArchRiscv64},
	} {
		t.Run(tgt.String(), func(t *testing.T) {
			dir := t.TempDir()
			global := map[string]string{}
			var paths []string
			for _, module := range modules {
				object, err := New().WithSource(module.name+".oak", module.source).WithTarget(tgt).EmitNativeObject(asm.ELF).Get()
				if err != nil {
					t.Fatalf("%s: %v", module.name, err)
				}
				file, err := elf.NewFile(bytes.NewReader(object))
				if err != nil {
					t.Fatal(err)
				}
				symbols, err := file.Symbols()
				if err != nil {
					t.Fatal(err)
				}
				binding := map[string]elf.SymBind{}
				for _, s := range symbols {
					if s.Section == elf.SHN_UNDEF || s.Name == "" {
						continue
					}
					binding[s.Name] = elf.ST_BIND(s.Info)
					if elf.ST_BIND(s.Info) != elf.STB_GLOBAL {
						continue
					}
					if other, defined := global[s.Name]; defined {
						t.Errorf("%s and %s both define the global symbol %s", other, module.name, s.Name)
					}
					global[s.Name] = module.name
				}
				for _, private := range []string{"oak_helper", "oak_spin"} {
					if got, defined := binding[private]; !defined || got != elf.STB_LOCAL {
						t.Errorf("%s: %s is %v (defined %v), want a local symbol", module.name, private, got, defined)
					}
				}
				if got, defined := binding[module.export]; !defined || got != elf.STB_GLOBAL {
					t.Errorf("%s: the export %s is %v (defined %v), want a global symbol", module.name, module.export, got, defined)
				}
				path := filepath.Join(dir, module.name+".o")
				if err := os.WriteFile(path, object, 0o644); err != nil {
					t.Fatal(err)
				}
				paths = append(paths, path)
			}
			// The entry function is what a freestanding image starts at.
			if global["oak_main"] != "two" {
				t.Errorf("the entry function oak_main is not a global symbol of its module: %v", global)
			}
			// With the target's linker at hand, link them: one relocatable
			// object holding both.
			drv, err := toolchain.Resolve(tgt, toolchain.Options{}, nil, nil)
			if err != nil || drv.Kind != "zig" {
				t.Logf("no zig for %s (%v): symbol tables checked, the link is not run", tgt, err)
				return
			}
			merged := filepath.Join(dir, "merged.o")
			link := append(append([]string{}, drv.Args...), "-nostdlib", "-r", "-o", merged)
			if out, err := exec.Command(drv.Path, append(link, paths...)...).CombinedOutput(); err != nil {
				t.Fatalf("the two objects do not link: %v\n%s", err, out)
			}
			file, err := elf.Open(merged)
			if err != nil {
				t.Fatal(err)
			}
			defer file.Close()
			symbols, err := file.Symbols()
			if err != nil {
				t.Fatal(err)
			}
			helpers := 0
			exported := map[string]bool{}
			for _, s := range symbols {
				if s.Section == elf.SHN_UNDEF {
					continue
				}
				if s.Name == "oak_helper" {
					helpers++
				}
				if elf.ST_BIND(s.Info) == elf.STB_GLOBAL {
					exported[s.Name] = true
				}
			}
			if !exported["oak_once"] || !exported["oak_twice"] || exported["oak_helper"] || helpers != 2 {
				t.Fatalf("the linked object has globals %v and %d private helpers; want both exports and both helpers, private", exported, helpers)
			}
		})
	}
}
