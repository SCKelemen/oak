package compiler

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"syscall"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/typechecker"
)

// The declaration of an extern binding (docs/spec/92-ffi.md section 2.3;
// review: c-backend finding 13). The emitted C includes the C library's
// headers, and a binding used to be declared under the symbol's own name
// beside them: `printf` and `puts` failed as "conflicting types", the
// specification's own `strlen` example drew "incompatible redeclaration of
// library function", each only on the targets whose headers spell the type
// otherwise. A binding is now Oak's own identifier bound to the symbol by an
// assembler label, so no header's declaration meets it, and a variadic C
// function is bound by its fixed parameters or refused (OAK-F0117).

// externsBesideTheLibrary binds functions <stdio.h>, <stdlib.h> and
// <string.h> declare, each with the types the c.* table gives and not the
// header's own spelling: `uint64_t` where strlen returns `size_t`, a
// declared struct where div returns `div_t`, and puts twice, once taking
// `const char *` and once `void *` as the review bound it.
const externsBesideTheLibrary = `
DivT: type = struct { quot: i32, rem: i32 }
c_div: (a: c.Int, b: c.Int): DivT = c.extern("div")
c_strlen: (s: c.String): c.UInt64 = c.extern("strlen")
c_abs: (a: c.Int): c.Int = c.extern("abs")
c_puts: (s: c.String): c.Int = c.extern("puts")
c_puts_raw: (s: c.Ptr): c.Int = c.extern("puts")
c_putchar: (ch: c.Int): c.Int = c.extern("putchar")
c_printf: (fmt: c.String): c.Int = c.extern("printf")
c_fflush: (stream: c.Ptr): c.Int = c.extern("fflush")

apply: (f: (c.Int) -> c.Int, x: c.Int): c.Int = f(x)

main: (): i32 {
  d: DivT = c_div(c.Int(i32(17)), c.Int(i32(5)))
  n: u64 = u64(c_strlen(c.String("hello")))
  a: i32 = i32(apply(c_abs, c.Int(i32(-7))))
  p: c.Int = c_puts(c.String("puts"))
  // The bytes of 33 on a little-endian host: "!" and its terminator.
  bang: c.Int = c.Int(i32(33))
  q: c.Int = c_puts_raw(c.out(bang))
  r: c.Int = c_putchar(c.Int(i32(46)))
  s: c.Int = c_printf(c.String(" printf\n"))
  f: c.Int = c_fflush(c.null())
  d.quot * i32(10) + d.rem + i32_trunc_i64(i64_bits_u64(n)) + a
}
`

// The review's bindings build without a word from the C compiler and call
// the functions they name: the output is the library's, the results are
// its results, and `abs` named as a function value is the same function.
func TestE2EExternsBesideLibraryDeclarations(t *testing.T) {
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	comp := New().WithSource("externs.oak", externsBesideTheLibrary)
	emitted, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		`extern uint64_t oak_extern_c_strlen( const char * s ) __asm__(OAK_EXTERN_LABEL(strlen));`,
		`extern int oak_extern_c_abs( int a ) __asm__(OAK_EXTERN_LABEL(abs));`,
		// Two bindings of one symbol are two declarations: each has its
		// binding's name, so their types never meet.
		`extern int oak_extern_c_puts( const char * s ) __asm__(OAK_EXTERN_LABEL(puts));`,
		`extern int oak_extern_c_puts_raw( void * s ) __asm__(OAK_EXTERN_LABEL(puts));`,
		"oak_extern_c_strlen( ",
		"oak_apply( oak_extern_c_abs, ",
		// printf is bound by its one fixed parameter: declared variadic,
		// called through a wrapper of the binding's own type.
		`extern int oak_extern__c_printf( const char * fmt, ... ) __asm__(OAK_EXTERN_LABEL(printf));`,
		"static inline int oak_extern_c_printf( const char * fmt ) { return oak_extern__c_printf( fmt ); }",
	} {
		if !strings.Contains(emitted, want) {
			t.Errorf("emitted C lacks %q", want)
		}
	}
	// No declaration of the unit spells a bound symbol as a C identifier:
	// the symbol stands in the label alone.
	raw := regexp.MustCompile(`[ *](div|strlen|abs|puts|putchar|printf|fflush)\s*\(`)
	for number, line := range strings.Split(emitted, "\n") {
		if strings.HasPrefix(line, "extern ") && raw.MatchString(line) {
			t.Errorf("line %d declares a bound symbol under its own name: %s", number+1, line)
		}
	}
	if t.Failed() {
		t.Logf("emitted C:\n%s", emitted)
	}

	dir := t.TempDir()
	source := filepath.Join(dir, "externs.c")
	if err := os.WriteFile(source, []byte(emitted), 0o600); err != nil {
		t.Fatal(err)
	}
	// The object alone, at the compiler's default warnings: what a build
	// prints. Before, this was an error for printf and puts and a warning
	// for strlen.
	out, err := exec.Command(cc, "-std=c99", "-O1", "-c", source, "-o", filepath.Join(dir, "externs.o")).CombinedOutput()
	if err != nil {
		t.Fatalf("the C compiler refused the declarations: %v\n%s", err, out)
	}
	for _, complaint := range []string{"conflicting types", "redeclaration", "declaration mismatch", "incompatible"} {
		if strings.Contains(string(out), complaint) {
			t.Errorf("the C compiler reports %q:\n%s", complaint, out)
		}
	}

	stdout, code, abnormal := buildAndRunOutput(t, "externs", externsBesideTheLibrary)
	if abnormal || code != 44 || stdout != "puts\n!\n. printf\n" {
		t.Fatalf("exit = (%d, abnormal=%v), stdout %q; want 44 and the three lines the library printed", code, abnormal, stdout)
	}
}

// The object still asks the linker for the symbol the binding names, under
// the target's own spelling of it (`_strlen` on Mach-O, `strlen` on ELF):
// the label changes what the C calls the declaration, not what it binds.
func TestExternDeclarationBindsTheSymbol(t *testing.T) {
	cc, errCC := exec.LookPath("cc")
	nm, errNM := exec.LookPath("nm")
	if errCC != nil || errNM != nil {
		t.Skip("needs cc and nm on PATH")
	}
	const src = `
c_strlen: (s: c.String): c.UInt64 = c.extern("strlen")
c_open: (path: c.String, flags: c.Int): c.Int = c.extern("open")
pub measure: (): u64 = u64(c_strlen(c.String("hello")))
pub reach: (): i32 = i32(c_open(c.String("/dev/null"), c.Int(i32(0))))
`
	emitted, err := New().WithSource("symbols.oak", src).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	source, object := filepath.Join(dir, "symbols.c"), filepath.Join(dir, "symbols.o")
	if err := os.WriteFile(source, []byte(emitted), 0o600); err != nil {
		t.Fatal(err)
	}
	// -fno-builtin and -O0 keep the call to strlen a call.
	if out, err := exec.Command(cc, "-std=c99", "-O0", "-fno-builtin", "-c", source, "-o", object).CombinedOutput(); err != nil {
		t.Fatalf("compiling: %v\n%s", err, out)
	}
	listing, err := exec.Command(nm, "-u", object).CombinedOutput()
	if err != nil {
		t.Fatalf("nm: %v\n%s", err, listing)
	}
	undefined := map[string]bool{}
	for _, line := range strings.Split(string(listing), "\n") {
		fields := strings.Fields(line)
		if len(fields) != 0 {
			undefined[strings.TrimPrefix(fields[len(fields)-1], "_")] = true
		}
	}
	for _, symbol := range []string{"strlen", "open"} {
		if !undefined[symbol] {
			t.Errorf("the object does not reference %s:\n%s", symbol, listing)
		}
	}
	for symbol := range undefined {
		if strings.Contains(symbol, "oak_extern_") {
			t.Errorf("the object references Oak's identifier %s, which no library defines:\n%s", symbol, listing)
		}
	}
}

// A variadic C function bound by its fixed parameters is called as C calls
// it with no variable argument. The program creates a file with creat,
// which is not variadic and takes the mode as a parameter, writes it,
// opens it again through `open(path, O_RDONLY)`, asks `fcntl(fd, F_GETFD)`
// and reads the bytes back. The file has the mode the program asked for:
// the review's `open(path, flags, 0644)` created it with what the stack
// held.
func TestE2EVariadicExternBoundByItsFixedParameters(t *testing.T) {
	if runtime.GOOS != "darwin" && runtime.GOOS != "linux" {
		t.Skip("needs a POSIX host")
	}
	path := filepath.Join(t.TempDir(), "created.txt")
	if strings.ContainsAny(path, "\"\\\n") {
		t.Skipf("the temporary directory %q cannot stand in a string literal", path)
	}
	src := fmt.Sprintf(`
c_open: (path: c.String, flags: c.Int): c.Int = c.extern("open")
c_creat: (path: c.String, mode: c.Int): c.Int = c.extern("creat")
c_write: (fd: c.Int, data: c.Ptr, count: c.Size): c.Long = c.extern("write")
c_read: (fd: c.Int, data: c.Ptr, count: c.Size): c.Long = c.extern("read")
c_close: (fd: c.Int): c.Int = c.extern("close")
c_fcntl: (fd: c.Int, cmd: c.Int): c.Int = c.extern("fcntl")

main: (): i32 {
  out: [4]u8 = [u8(111), u8(97), u8(107), u8(10)]
  made: c.Int = c_creat(c.String(%[1]q), c.Int(i32(420)))
  text: []u8 = view(&out)
  wrote: c.Long = c_write(made, c.span_of(text))
  closed: c.Int = c_close(made)
  fd: c.Int = c_open(c.String(%[1]q), c.Int(i32(0)))
  flags: c.Int = c_fcntl(fd, c.Int(i32(1)))
  back: [4]u8
  ok: Bool = i32(made) >= i32(3) && i32(closed) == i32(0) && i32(fd) >= i32(3) && i32(flags) >= i32(0)
  true ? {
    into: [*]u8 = span(&back)
    got: c.Long = c_read(fd, c.span_mut_of(into))
  }
  again: c.Int = c_close(fd)
  ok = ok && i32(again) == i32(0) && back[0] == u8(111) && back[1] == u8(97) && back[2] == u8(107) && back[3] == u8(10)
  ok ? 42 | 1
}
`, path)
	emitted, err := New().WithSource("fixed.oak", src).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		`extern int oak_extern__c_open( const char * path, int flags, ... ) __asm__(OAK_EXTERN_LABEL(open));`,
		"static inline int oak_extern_c_open( const char * path, int flags ) { return oak_extern__c_open( path, flags ); }",
		`extern int oak_extern__c_fcntl( int fd, int cmd, ... ) __asm__(OAK_EXTERN_LABEL(fcntl));`,
		// creat is not variadic: one declaration, no wrapper.
		`extern int oak_extern_c_creat( const char * path, int mode ) __asm__(OAK_EXTERN_LABEL(creat));`,
	} {
		if !strings.Contains(emitted, want) {
			t.Fatalf("emitted C lacks %q:\n%s", want, emitted)
		}
	}
	if strings.Contains(emitted, "oak_extern__c_creat") {
		t.Fatalf("creat is declared variadic:\n%s", emitted)
	}
	if code, abnormal := buildAndRun(t, "fixed", src); abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
	info, err := os.Stat(path)
	if err != nil {
		t.Fatal(err)
	}
	mask := syscall.Umask(0)
	syscall.Umask(mask)
	if want := os.FileMode(0o644) &^ os.FileMode(mask); info.Mode().Perm() != want {
		t.Fatalf("the file has mode %v, want %v (0644 under umask %03o)", info.Mode().Perm(), want, mask)
	}
	content, err := os.ReadFile(path)
	if err != nil || string(content) != "oak\n" {
		t.Fatalf("the file holds %q (%v), want the four bytes written", content, err)
	}
}

// A binding that spells a variable argument as a parameter, or leaves a
// fixed parameter out, is refused before any backend runs: one OAK-F0117
// at the binding, with the C declaration, the reason and what to write.
// So is a binding of execl, which no call can end with its null pointer.
// Before, `oak vet` accepted each of these; printf then failed in the C
// compiler and open ran with the wrong mode.
func TestVariadicExternIsRefusedBeforeEmission(t *testing.T) {
	cases := []struct{ name, src, want string }{
		{"open with a mode", `
c_open: (path: c.String, flags: c.Int, mode: c.Int): c.Int = c.extern("open")
c_close: (fd: c.Int): c.Int = c.extern("close")
main: (): i32 {
  fd: c.Int = c_open(c.String("probe_created.txt"), c.Int(i32(513)), c.Int(i32(420)))
  i32(c_close(fd))
}`, "extern binding c_open cannot be called correctly: open is variadic in C (`int open(const char *path, int oflag, ...)`), and the binding has 3 parameters where open has 2 before the `...`"},
		{"printf with an argument", `
c_printf: (fmt: c.String, a: c.Int): c.Int = c.extern("printf")
main: (): i32 {
  w: i32 = i32(c_printf(c.String("value=%d\n"), c.Int(i32(42))))
  0
}`, "the binding has 2 parameters where printf has 1 before the `...`"},
		{"fcntl with an argument", `
c_fcntl: (fd: c.Int, cmd: c.Int, arg: c.Int): c.Int = c.extern("fcntl")
main: (): i32 = i32(c_fcntl(c.Int(i32(0)), c.Int(i32(2)), c.Int(i32(1))))`,
			"the binding has 3 parameters where fcntl has 2 before the `...`"},
		{"ioctl with an argument", `
c_ioctl: (fd: c.Int, request: c.Int, arg: c.Ptr): c.Int = c.extern("ioctl")
main: (): i32 = i32(c_ioctl(c.Int(i32(0)), c.Int(i32(0)), c.null()))`,
			"the binding has 3 parameters where ioctl has 2 before the `...`"},
		{"open without its flags", `
c_open: (path: c.String): c.Int = c.extern("open")
main: (): i32 = i32(c_open(c.String("probe_created.txt")))`,
			"the binding has 1 parameter where open has 2 before the `...`"},
		{"execl by its fixed parameters", `
c_execl: (path: c.String, arg0: c.String): c.Int = c.extern("execl")
main: (): i32 = i32(c_execl(c.String("/bin/true"), c.String("true")))`,
			"every call of it ends its variable arguments with a null pointer, which a binding does not pass"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			for stage, run := range map[string]func(Compilation) error{
				"check":  func(comp Compilation) error { _, err := comp.Check().Get(); return err },
				"emit C": func(comp Compilation) error { _, err := comp.EmitC().Get(); return err },
			} {
				err := run(New().WithSource("variadic.oak", c.src))
				var rejected *DiagnosticError
				if !errors.As(err, &rejected) || rejected.Phase != "typecheck" {
					t.Fatalf("%s: want a typecheck rejection, got %v", stage, err)
				}
				if len(rejected.Diagnostics) != 1 {
					t.Fatalf("%s: got %d diagnostics, want the one refusal of the binding:\n%v", stage, len(rejected.Diagnostics), err)
				}
				d := rejected.Diagnostics[0]
				if d.Code != typechecker.CodeExternVariadic || d.Severity != diagnostic.SeverityError {
					t.Fatalf("%s: diagnostic is %s[%s], want error[%s]: %s", stage, d.Severity, d.Code, typechecker.CodeExternVariadic, d.PlainText())
				}
				if err := d.Validate(); err != nil {
					t.Fatalf("%s: malformed diagnostic (%v): %s", stage, err, d.PlainText())
				}
				if line := d.Range.Start.Line + 1; line != 2 {
					t.Errorf("%s: reported at line %d, want 2 (the binding): %s", stage, line, d.PlainText())
				}
				if text := d.PlainText(); !strings.Contains(text, c.want) || !strings.Contains(text, "docs/spec/92-ffi.md section 2.3") {
					t.Errorf("%s: the refusal lacks %q or the section:\n%s", stage, c.want, text)
				}
			}
		})
	}
}

// A header the program includes for a target constant declares the very
// functions the program binds, with its own types: <fcntl.h> declares open
// and fcntl variadic and creat with a mode_t. The bindings stand beside it,
// the variadic ones by their fixed parameters.
func TestE2EExternsBesideATargetConstantHeader(t *testing.T) {
	if runtime.GOOS != "darwin" && runtime.GOOS != "linux" {
		t.Skip("needs a POSIX host")
	}
	const src = `
O_RDONLY: c.Int = c.const("O_RDONLY", "<fcntl.h>")
F_GETFD: c.Int = c.const("F_GETFD", "<fcntl.h>")
c_open: (path: c.String, flags: c.Int): c.Int = c.extern("open")
c_fcntl: (fd: c.Int, cmd: c.Int): c.Int = c.extern("fcntl")
c_creat: (path: c.String, mode: c.Int): c.Int = c.extern("creat")
c_close: (fd: c.Int): c.Int = c.extern("close")

main: (): i32 {
  fd: c.Int = c_open(c.String("/dev/null"), O_RDONLY)
  flags: c.Int = c_fcntl(fd, F_GETFD)
  closed: c.Int = c_close(fd)
  ok: Bool = i32(fd) >= i32(3) && i32(flags) >= i32(0) && i32(closed) == i32(0)
  ok ? 42 | 1
}
`
	emitted, err := New().WithSource("beside.oak", src).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"#include <fcntl.h>", "oak_extern__c_open(", "oak_extern_c_creat("} {
		if !strings.Contains(emitted, want) {
			t.Fatalf("emitted C lacks %q:\n%s", want, emitted)
		}
	}
	if code, abnormal := buildAndRun(t, "beside", src); abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

// An asm unit's blocks spell their symbols with OAK_ASM_SYMBOL, which
// stringifies its token as written; an extern declaration's label
// stringifies its token after macro replacement. The two macros have their
// own names, so a unit with both is one consistent translation unit
// whatever order its parts are emitted in.
func TestE2EExternsBesideAnAsmUnit(t *testing.T) {
	requireArm64Host(t)
	comp := New().WithSource("asm_extern.oak", `
add_asm: (left, right: u32) -> u32
c_abs: (a: c.Int): c.Int = c.extern("abs")
c_printf: (fmt: c.String): c.Int = c.extern("printf")

main: (): i32 {
  r: c.Int = c_printf(c.String(""))
  i32_bits_u32(add_asm(u32(40), u32_bits_i32(i32(c_abs(c.Int(i32(-2)))))))
}
`).WithAsmUnit("add.arm64.oakasm", `
add_asm: (left, right: u32) -> u32 = {
  bind w0 = left
  bind w1 = right
  add w0, w0, w1
  ret
}
`)
	emitted, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"OAK_ASM_SYMBOL(oak_add_asm)", `__asm__(OAK_EXTERN_LABEL(abs))`, "#define OAK_EXTERN_LABEL(symbol)", "#define OAK_ASM_SYMBOL(name)"} {
		if !strings.Contains(emitted, want) {
			t.Fatalf("emitted C lacks %q:\n%s", want, emitted)
		}
	}
	if strings.Count(emitted, "#define OAK_ASM_SYMBOL(") != 1 {
		t.Fatalf("OAK_ASM_SYMBOL is defined more than once:\n%s", emitted)
	}
	if _, code, abnormal := buildAndRunFrom(t, "asm_extern", comp); abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

// A local may be spelled like the symbol a binding names: the call is
// written under Oak's identifier, which no local can spell. Under the
// symbol's own name the local hid the function, and the C compiler
// reported a call of something that is not a function.
func TestE2ELocalSpelledLikeAnExternSymbol(t *testing.T) {
	const src = `
c_abs: (a: c.Int): c.Int = c.extern("abs")
c_strlen: (s: c.String): c.UInt64 = c.extern("strlen")

magnitude: (abs: i32): i32 {
  strlen: u64 = u64(c_strlen(c.String("four")))
  i32(c_abs(c.Int(abs))) + i32_trunc_i64(i64_bits_u64(strlen))
}

main: (): i32 = magnitude(i32(-38))
`
	if code, abnormal := buildAndRun(t, "local_symbol", src); abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

// A function of the program bound under its own C name is reached through
// its symbol, so it keeps one whether or not it is `pub`
// (docs/spec/90-backend.md section 9a). A private function is otherwise
// internal to the unit, and a short one is a forced-inline helper with no
// code of its own: the label then named a symbol nothing defined, and the
// program did not link.
func TestE2EExternBindsAFunctionOfTheProgram(t *testing.T) {
	for _, tc := range []struct{ name, declaration string }{
		{"a private leaf", "twice: (x: i32): i32 = x + x"},
		{"a pub function", "pub twice: (x: i32): i32 = x + x"},
		{"a private function with a loop", `twice: (x: i32): i32 {
  n: i32 = 0
  i: i32 = 0
  while i < 2 {
    n = n + x
    i = i + 1
  }
  n
}`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := tc.declaration + `
again: (x: c.Int32): c.Int32 = c.extern("oak_twice")
other: (x: i32): i32 = x + 1
main: (): i32 { twice(1) + i32(again(c.Int32(i32(20)))) + other(-1) }
`
			emitted, err := New().WithSource("own.oak", src).EmitC().Get()
			if err != nil {
				t.Fatal(err)
			}
			// The bound function is a symbol of the unit; the one beside
			// it, which nothing names by symbol, is not.
			if !regexp.MustCompile(`(?m)^i32 oak_twice\( i32 x \);`).MatchString(emitted) {
				t.Errorf("oak_twice is not declared with external linkage:\n%s", emitted)
			}
			if !regexp.MustCompile(`(?m)^OAK_(PRIVATE|INLINE) i32 oak_other\( i32 x \);`).MatchString(emitted) {
				t.Errorf("oak_other is not internal:\n%s", emitted)
			}
			if !strings.Contains(emitted, `extern int32_t oak_extern_again( int32_t x ) __asm__(OAK_EXTERN_LABEL(oak_twice));`) {
				t.Errorf("the binding is not declared by label:\n%s", emitted)
			}
			for _, flags := range [][]string{nil, {"-O2"}} {
				if _, code, abnormal := buildAndRunOutput(t, "own", src, flags...); abnormal || code != 42 {
					t.Fatalf("cc %v: exit = (%d, abnormal=%v), want 42", flags, code, abnormal)
				}
			}
		})
	}
}

// The label is the symbol after macro replacement, so a C host that defines
// the symbol as a macro when it compiles the unit gives the binding its own
// function, as it could when the binding was declared under the symbol
// (tools/solver-wasi/build.sh compiles the solver with
// -Dread=oak_solver_read). The program binds a symbol nothing defines, and
// links only because the build names `abs` in its place. A function-like
// macro of the name does not apply, as a header's `putchar(c)` would not:
// the build defines `llabs(x)` as a call of nothing, and the binding of
// `llabs` is still the library's function.
func TestE2EExternSymbolRedirectedByAMacro(t *testing.T) {
	const src = `
magnitude: (x: c.Int): c.Int = c.extern("oak_probe_magnitude")
distance: (x: c.Int64): c.Int64 = c.extern("llabs")

main: (): i32 {
  far: c.Int64 = distance(c.Int64(i64(-33)))
  i32(magnitude(c.Int(i32(-9)))) + i32_trunc_i64(i64(far))
}
`
	emitted, err := New().WithSource("redirected.oak", src).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(emitted, "__asm__(OAK_EXTERN_LABEL(oak_probe_magnitude));") {
		t.Fatalf("the symbol is not a token of the label:\n%s", emitted)
	}
	_, code, abnormal := buildAndRunOutput(t, "redirected", src, "-Doak_probe_magnitude=abs", "-Dllabs(x)=oak_probe_no_such_function(x)")
	if abnormal || code != 42 {
		t.Fatalf("exit = (%d, abnormal=%v), want 42: abs for the redirected symbol, llabs for its own", code, abnormal)
	}
}
