package main

import (
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/compiler"
)

// hostEcho echoes its arguments after the program name, the OAK_ECHO
// environment variable (an empty line when unset), and one read of standard
// input, each on its own line, through the hostinput package (reads) and
// the host package (writes) (docs/spec/90-backend.md §2a); it exits with
// its argument count.
const hostEcho = `import("host")
import("hostinput")

newline: (): () {
  nl: [1]u8 = [1]u8{ u8(10) }
  _ = host.host_write_all(host.host_stdout(), view(&nl))
}

emit: (buf: []u8, n: i64): () {
  k: u32 = n > i64(len(buf)) ? len(buf) | u32_bits_i32(i32_trunc_i64(n))
  part: []u8 = subslice(buf, u32(0), k)
  _ = host.host_write_all(host.host_stdout(), part)
  newline()
}

main: (): i32 {
  buf: [256]u8
  n: u32 = hostinput.hostinput_arg_count()
  i: u32 = u32(1)
  while i < n {
    got: i64 = hostinput.hostinput_arg(i, span(&buf))
    got >= i64(0) ? { emit(view(&buf), got) } | { }
    i = i + u32(1)
  }
  name: [8]u8 = [8]u8{ u8(79), u8(65), u8(75), u8(95), u8(69), u8(67), u8(72), u8(79) }
  v: i64 = hostinput.hostinput_env(view(&name), span(&buf))
  v >= i64(0) ? { emit(view(&buf), v) } | { emit(view(&buf), i64(0)) }
  r: i64 = hostinput.hostinput_read(hostinput.hostinput_stdin(), span(&buf))
  r > i64(0) ? { emit(view(&buf), r) } | { }
  // A missing argument and an over-long or malformed variable name read
  // as absent.
  over: i64 = hostinput.hostinput_arg(n, span(&buf))
  eq: [1]u8 = [1]u8{ u8(61) }
  bad: i64 = hostinput.hostinput_env(view(&eq), span(&buf))
  (over == i64(0) - i64(1) && bad == i64(0) - i64(1)) ? i32_bits_u32(n) | i32(100)
}
`

func writeHostEcho(t *testing.T) string {
	t.Helper()
	dir := filepath.Join(t.TempDir(), "echo")
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(hostEcho), 0o644); err != nil {
		t.Fatal(err)
	}
	return dir
}

func runWithInput(t *testing.T, stdin string, env []string, name string, args ...string) (string, int) {
	t.Helper()
	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()
	cmd := exec.CommandContext(ctx, name, args...)
	cmd.Stdin = strings.NewReader(stdin)
	cmd.Env = env
	out, err := cmd.Output()
	var exitErr *exec.ExitError
	if errors.As(err, &exitErr) {
		return string(out), exitErr.ExitCode()
	}
	if err != nil {
		t.Fatalf("%s: %v", name, err)
	}
	return string(out), 0
}

func TestHostReadsArgumentsEnvironmentAndInput(t *testing.T) {
	app := writeHostEcho(t)
	binary := filepath.Join(t.TempDir(), "echo")
	if code, out := oak(t, "build", "-o", binary, app); code != 0 {
		t.Fatalf("build exited %d\n%s", code, out)
	}
	out, code := runWithInput(t, "from stdin", []string{"OAK_ECHO=from env"}, binary, "one", "two words", "")
	if want := "one\ntwo words\n\nfrom env\nfrom stdin\n"; out != want || code != 4 {
		t.Fatalf("output %q exit %d, want %q exit 4", out, code, want)
	}
	// Unset variable, empty input, no arguments.
	out, code = runWithInput(t, "", []string{}, binary)
	if out != "\n" || code != 1 {
		t.Fatalf("bare run: output %q exit %d", out, code)
	}
	// A value longer than the caller's storage is truncated, with the full
	// length still reported (the program writes at most 256 bytes).
	long := strings.Repeat("x", 300)
	out, _ = runWithInput(t, "", []string{"OAK_ECHO=" + long}, binary)
	if out != strings.Repeat("x", 256)+"\n" {
		t.Fatalf("long value: %q", out)
	}
}

// oak run passes the arguments after the package, and its standard input.
func TestRunPassesArgumentsToTheProgram(t *testing.T) {
	app := writeHostEcho(t)
	code, out := oak(t, "run", app, "--", "alpha", "--beta")
	if code != 3 || !strings.Contains(out, "alpha\n--beta\n") {
		t.Fatalf("oak run: exit %d\n%s", code, out)
	}
}

// Under Wasmtime, a WASI module reads the same arguments, environment and
// input through wasi-libc.
func TestHostReadsUnderWASI(t *testing.T) {
	requireWASIZig(t)
	wasmtime, err := exec.LookPath("wasmtime")
	if err != nil {
		if os.Getenv("OAK_REQUIRE_WASI_TESTS") == "1" {
			t.Fatal("OAK_REQUIRE_WASI_TESTS=1 but wasmtime is not on PATH")
		}
		t.Skip("wasmtime is not on PATH")
	}
	app := writeHostEcho(t)
	module := filepath.Join(t.TempDir(), "echo.wasm")
	if code, out := oak(t, "build", "--target", "wasip1/wasm32", "-o", module, app); code != 0 {
		t.Fatalf("build exited %d\n%s", code, out)
	}
	out, code := runWithInput(t, "from stdin", os.Environ(), wasmtime, "run", "--env", "OAK_ECHO=from env", module, "one", "two words")
	if want := "one\ntwo words\nfrom env\nfrom stdin\n"; out != want || code != 3 {
		t.Fatalf("output %q exit %d, want %q exit 3", out, code, want)
	}
}

// Only a program that imports hostinput gets the read shims and a main that
// keeps argc and argv; every other program's C — one that only writes
// through host included — and its entry point are unchanged.
func TestHostReadsArePayForUse(t *testing.T) {
	writes := filepath.Join(t.TempDir(), "writes")
	if err := os.MkdirAll(writes, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(writes, "main.oak"), []byte("import(\"host\")\n\nmain: (): i32 {\n  msg: [1]u8 = [1]u8{ u8(10) }\n  _ = host.host_write_all(host.host_stdout(), view(&msg))\n  i32(0)\n}\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	for name, comp := range map[string]compiler.Compilation{
		"plain":      compiler.New().WithSource("plain.oak", "main: (): i32 = i32(0)\n"),
		"write-only": compiler.New().WithPackageDir(writes),
	} {
		code, err := comp.EmitC().Get()
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		if !strings.Contains(code, "int main(void) {") || strings.Contains(code, "oak_host_arg") || strings.Contains(code, "oak_host_read") || strings.Contains(code, "oak_host_env") {
			t.Fatalf("%s: a program that reads nothing from the host changed its C", name)
		}
	}
	reads, err := compiler.New().WithPackageDir(writeHostEcho(t)).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"int main(int argc, char **argv) {", "oak_host_argv_value = argv;", "getenv(key)", "read((int)fd, buf, len)", "__attribute__((weak))"} {
		if !strings.Contains(reads, want) {
			t.Errorf("the host-reading program's C lacks %q", want)
		}
	}
}
