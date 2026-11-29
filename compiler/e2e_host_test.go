package compiler

import (
	"strings"
	"testing"
)

// The host package (stdlib/host.oak; docs/spec/90-backend.md §2a): a
// program writes through the host boundary's one write hook. Hosted, the
// code generator defines the hook as write(2) on the descriptor, so the
// bytes reach stdout; freestanding, the firmware defines it
// (compiler/e2e_mcu_test.go puts a UART behind it) and the same C compiles
// with no libc symbol.
const hostProgram = `package main

import("host")

main: (): i32 {
  line: [6]u8 = [6]u8{ u8(104), u8(101), u8(108), u8(108), u8(111), u8(10) }
  wrote: i64 = host.host_write(host.host_stdout(), view(&line))
  all: Bool = host.host_write_all(host.host_stdout(), view(&line))
  empty: [1]u8
  ev: []u8 = view(&empty)
  none: i64 = host.host_write(host.host_stdout(), subslice(ev, u32(0), u32(0)))
  wrote == i64(6) && all && none == i64(0) ? 0 | 1
}
`

func hostModule(t *testing.T) Compilation {
	t.Helper()
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/hostwrite\noak 0.1.0\n",
		"main.oak": hostProgram,
	})
	return New().WithPackageDir(root)
}

func TestE2EHostWriteReachesStdout(t *testing.T) {
	stdout, code, abnormal := buildAndRunFrom(t, "hostwrite", hostModule(t))
	if abnormal || code != 0 {
		t.Fatalf("exit = (%d, abnormal=%v), want 0; stdout %q", code, abnormal, stdout)
	}
	if stdout != "hello\nhello\n" {
		t.Fatalf("stdout = %q, want two hello lines", stdout)
	}
}

func TestE2EHostWriteDeclaresTheHookOnce(t *testing.T) {
	output, err := hostModule(t).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	// One boundary signature, from emitHostBoundary; the binding's own
	// prototype (void * for c.Ptr) is not emitted, so nothing conflicts.
	if strings.Count(output, "int64_t oak_host_write(int64_t fd, const uint8_t *buf, size_t len)") < 2 {
		t.Fatalf("host boundary declaration missing:\n%s", output)
	}
	if strings.Contains(output, "extern int64_t oak_host_write_call(") || strings.Contains(output, "void *data") {
		t.Fatalf("the binding's own prototype was emitted:\n%s", output)
	}
	if !strings.Contains(output, "if (&oak_host_write == 0) { return 0; }") {
		t.Fatalf("freestanding shim missing its null check:\n%s", output)
	}
	if !strings.Contains(output, "#if __STDC_HOSTED__ && !defined(OAK_FREESTANDING)\n#include <errno.h>\n#include <stdio.h>\n#define OAK_HOST_LABEL__(x) #x\n") {
		t.Fatalf("hosted definition not guarded:\n%s", output)
	}
	// The hosted definition is write(2) on the descriptor the caller names,
	// and what it returns is what the host took: no C stream stands between
	// (docs/spec/90-backend.md §2a).
	if !strings.Contains(output, "do { n = oak_host_libc_write((int)fd, buf, len); } while (n < 0 && errno == EINTR);\n  return (int64_t)n;\n") || strings.Contains(output, "fwrite(") {
		t.Fatalf("hosted definition does not return write(2)'s result:\n%s", output)
	}
	// write is declared under Oak's own name, bound by an asm label, and
	// <unistd.h> stays out: its prototypes would conflict with a program's
	// own extern bindings of write, read or close (docs/spec/92-ffi.md
	// §2.11). TestE2EHostWriteBesideAnExternWrite builds and runs such a
	// program.
	if !strings.Contains(output, "extern ptrdiff_t oak_host_libc_write(int fd, const void *buf, size_t len) __asm__(") || strings.Contains(output, "<unistd.h>") {
		t.Fatalf("hosted definition declares write through a header:\n%s", output)
	}
}

// A program that binds write itself, with the prototype the FFI chapter
// uses (docs/spec/92-ffi.md §2.3), still builds beside the hosted hook: the
// solver written in Oak binds read, write and close this way and prints
// through the host package. Output keeps its call order, also past a byte
// that C's stdout still holds when the hook runs (standard output is a pipe
// here, so putchar buffers).
func TestE2EHostWriteBesideAnExternWrite(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": "module example.com/hostextern\noak 0.1.0\n",
		"main.oak": `package main

import("host")

write: (fd: c.Int, data: c.Ptr, count: c.Size): c.Long = c.extern("write")
putchar: (ch: c.Int): c.Int = c.extern("putchar")

direct: (bytes: []u8): () {
  _ = write(c.Int(1), c.span_of(bytes))
}

main: (): i32 {
  first: [2]u8 = [2]u8{ u8(97), u8(10) }
  second: [2]u8 = [2]u8{ u8(98), u8(10) }
  third: [2]u8 = [2]u8{ u8(99), u8(10) }
  _ = putchar(c.Int(120))
  before: Bool = host.host_write_all(host.host_stdout(), view(&first))
  direct(view(&second))
  after: Bool = host.host_write_all(host.host_stdout(), view(&third))
  _ = putchar(c.Int(121))
  _ = putchar(c.Int(10))
  before && after ? 0 | 1
}
`,
	})
	stdout, code, abnormal := buildAndRunFrom(t, "hostextern", New().WithPackageDir(root))
	if abnormal || code != 0 || stdout != "xa\nb\nc\ny\n" {
		t.Fatalf("exit = (%d, abnormal=%v), stdout %q, want 0 and the bytes in call order", code, abnormal, stdout)
	}
}

// Freestanding, the program compiles for a Cortex-M4 with the hook as its
// only host symbol: the hosted definition and its <stdio.h> sit behind the
// hosted guard.
func TestE2EHostWriteFreestandingObjectIsLibcFree(t *testing.T) {
	code, err := hostModule(t).EmitC().Get()
	if err != nil {
		t.Fatalf("compilation failed: %v", err)
	}
	if ok, out := crossCompile(t, "thumbv7em-none-eabi", "cortex-m4", code); !ok {
		t.Fatalf("cortex-m4 build failed:\n%s", out)
	}
}
