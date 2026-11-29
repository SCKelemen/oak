package main

import (
	"bytes"
	"context"
	"crypto/hmac"
	"crypto/sha256"
	"encoding/base64"
	"encoding/hex"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/wasmtest"
)

// Host capabilities (docs/notes/host-capabilities-2026-11.md): every host
// facility is a value the platform layer fills at the edge — process
// inputs, byte streams, entropy for a generator — so the code between is
// pure and runs unchanged under a unit test, a fuzzer, a simulation, an
// emulator and in production. These tests run each native edge on the host
// and, under Wasmtime, as a wasip1/wasm32 module; check the generator
// against NIST and an independent implementation; drive the simulated
// realizations from the tape under `oak test`; and pin that a program that
// imports none of them keeps its C.

func writeApp(t *testing.T, name, source string) string {
	t.Helper()
	dir := filepath.Join(t.TempDir(), name)
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	return dir
}

func runWith(t *testing.T, stdin string, env []string, name string, args ...string) (string, int) {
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

// wasmtimeOrSkip returns Wasmtime's path, skipping (or, in CI, failing)
// without it: the minimal JavaScript WASI host has no args, environ,
// fd_read or random_get.
func wasmtimeOrSkip(t *testing.T) string {
	t.Helper()
	requireWASIZig(t)
	path, err := exec.LookPath("wasmtime")
	if err != nil {
		if os.Getenv("OAK_REQUIRE_WASI_TESTS") == "1" {
			t.Fatal("OAK_REQUIRE_WASI_TESTS=1 but wasmtime is not on PATH")
		}
		t.Skip("wasmtime is not on PATH")
	}
	return path
}

// echoApp captures its arguments and OAK_ECHO at the edge, then a pure core
// echoes them; it exits with the argument count, plus 100 when OAK_ECHO is
// set, or 99 when an invalid name was not refused.
const echoApp = `import("host")
import("process")
import("processnative")

newline: (): () {
  nl: [1]u8 = [1]u8{ u8(10) }
  _ = host.host_write_all(host.host_stdout(), view(&nl))
}

// The core reads the value, never the host.
first_flag: (inputs: [*]process.Inputs, store: []u8): u32 forbids { Host.Read } {
  found: u32 = u32(0)
  i: u32 = process.inputs_arg_count(inputs)
  while i > u32(1) {
    i = i - u32(1)
    arg: []u8 = process.inputs_arg(inputs, store, i)
    len(arg) > u32(1) && arg[0] == u8(45) ? { found = i }
  }
  found
}

main: (): i32 {
  rec: [1]process.Inputs
  inputs: [*]process.Inputs = span(&rec)
  inputs[0] = process.inputs_empty()
  store: [4096]u8
  ok: Bool = processnative.processnative_args(inputs, span(&store))
  name: [8]u8 = [8]u8{ u8(79), u8(65), u8(75), u8(95), u8(69), u8(67), u8(72), u8(79) }
  ok = ok && processnative.processnative_env(inputs, span(&store), view(&name))
  bad: [1]u8 = [1]u8{ u8(61) }
  refused: Bool = !processnative.processnative_env(inputs, span(&store), view(&bad))
  whole: []u8 = view(&store)
  i: u32 = u32(1)
  while i < process.inputs_arg_count(inputs) {
    _ = host.host_write_all(host.host_stdout(), process.inputs_arg(inputs, whole, i))
    newline()
    i = i + u32(1)
  }
  _ = host.host_write_all(host.host_stdout(), process.inputs_env(inputs, whole, view(&name)))
  newline()
  present: Bool = process.inputs_env_present(inputs, whole, view(&name))
  _ = first_flag(inputs, whole)
  ok && refused ? i32_bits_u32(process.inputs_arg_count(inputs)) + (present ? i32(100) | i32(0)) | i32(99)
}
`

func TestProcessInputsCapturedAtTheEdge(t *testing.T) {
	app := writeApp(t, "echo", echoApp)
	binary := filepath.Join(t.TempDir(), "echo")
	if code, out := oak(t, "build", "-o", binary, app); code != 0 {
		t.Fatalf("build exited %d\n%s", code, out)
	}
	out, code := runWith(t, "", []string{"OAK_ECHO=from env"}, binary, "one", "two words", "")
	if want := "one\ntwo words\n\nfrom env\n"; out != want || code != 104 {
		t.Fatalf("output %q exit %d, want %q exit 104", out, code, want)
	}
	if out, code = runWith(t, "", []string{}, binary); out != "\n" || code != 1 {
		t.Fatalf("bare run: output %q exit %d, want one newline and exit 1", out, code)
	}
	// oak run passes the arguments after the package.
	if code, log := oak(t, "run", app, "--", "alpha", "--beta"); code != 3 || !strings.Contains(log, "alpha\n--beta\n") {
		t.Fatalf("oak run: exit %d\n%s", code, log)
	}
	wasmtime := wasmtimeOrSkip(t)
	module := filepath.Join(t.TempDir(), "echo.wasm")
	if code, log := oak(t, "build", "--target", "wasip1/wasm32", "-o", module, app); code != 0 {
		t.Fatalf("WASI build exited %d\n%s", code, log)
	}
	out, code = runWith(t, "", os.Environ(), wasmtime, "run", "--env", "OAK_ECHO=from env", module, "one", "two words")
	if want := "one\ntwo words\nfrom env\n"; out != want || code != 103 {
		t.Fatalf("WASI output %q exit %d, want %q exit 103", out, code, want)
	}
}

// upperApp pipes standard input to standard output through 8-byte buffers,
// uppercasing ASCII in a core that sees no descriptor.
const upperApp = `import("buffer")
import("streamnative")

upcase: (input: [*]buffer.Cursor, in_store: []u8, output: [*]buffer.Cursor, out_store: [*]u8): () forbids { Host.Read, Host.Write } {
  live: []u8 = buffer.peek(input, in_store)
  room: u32 = buffer.tail_space(output, len(out_store))
  n: u32 = len(live) < room ? len(live) | room
  i: u32 = u32(0)
  while i < n {
    b: u8 = live[i]
    out_store[output[0].end + i] = b >= u8(97) && b <= u8(122) ? b - u8(32) | b
    i = i + u32(1)
  }
  output[0].end = output[0].end + n
  _ = buffer.consume(input, len(in_store), n)
}

main: (): i32 {
  ic: [1]buffer.Cursor
  oc: [1]buffer.Cursor
  input: [*]buffer.Cursor = span(&ic)
  output: [*]buffer.Cursor = span(&oc)
  buffer.reset(input)
  buffer.reset(output)
  in_store: [8]u8
  out_store: [8]u8
  ok: Bool = true
  done: Bool = false
  while ok && !done {
    _ = buffer.compact(input, span(&in_store))
    got: i64 = streamnative.streamnative_fill(input, span(&in_store), streamnative.streamnative_stdin())
    done = got == i64(0)
    ok = got >= i64(0)
    upcase(input, view(&in_store), output, span(&out_store))
    ok = ok && streamnative.streamnative_drain_all(output, view(&out_store), streamnative.streamnative_stdout())
    buffer.reset(output)
  }
  ok ? i32(0) | i32(1)
}
`

func TestStreamEdgesPipeThroughAPureCore(t *testing.T) {
	app := writeApp(t, "upper", upperApp)
	binary := filepath.Join(t.TempDir(), "upper")
	if code, out := oak(t, "build", "-o", binary, app); code != 0 {
		t.Fatalf("build exited %d\n%s", code, out)
	}
	input := strings.Repeat("stream me, more than eight bytes at a time! ", 50)
	if out, code := runWith(t, input, []string{}, binary); out != strings.ToUpper(input) || code != 0 {
		t.Fatalf("pipe: exit %d, %d bytes out for %d in", code, len(out), len(input))
	}
	wasmtime := wasmtimeOrSkip(t)
	module := filepath.Join(t.TempDir(), "upper.wasm")
	if code, log := oak(t, "build", "--target", "wasip1/wasm32", "-o", module, app); code != 0 {
		t.Fatalf("WASI build exited %d\n%s", code, log)
	}
	if out, code := runWith(t, input, os.Environ(), wasmtime, "run", module); out != strings.ToUpper(input) || code != 0 {
		t.Fatalf("WASI pipe: exit %d, %d bytes out for %d in", code, len(out), len(input))
	}
}

// writeFailureApp writes five bytes to standard output and exits 0 only when
// the host took them all (docs/notes/v1-review-2026-11/stdlib-hosted.md, F1).
const writeFailureApp = `import("host")

main: (): i32 {
  host.host_write_all(host.host_stdout(), str_bytes("hello")) ? i32(0) | i32(1)
}
`

// descriptorApp copies descriptor 3 to descriptor 4 through a cursor and
// writes a line to descriptor 4 (the same review, F6). Its exit status has a
// bit for each thing that went wrong: 1 the copy, 2 the line, and 4 and 8 a
// read and a write on values that are not descriptors, which narrowed to 32
// bits would be standard input and standard output.
const descriptorApp = `import("buffer")
import("host")
import("streamnative")

main: (): i32 {
  cur: [1]buffer.Cursor
  c: [*]buffer.Cursor = span(&cur)
  buffer.reset(c)
  store: [256]u8
  got: i64 = streamnative.streamnative_fill(c, span(&store), i64(3))
  copied: Bool = got > i64(0) && streamnative.streamnative_drain_all(c, view(&store), i64(4))
  wrote: i64 = host.host_write(i64(4), text_literal("host_write to descriptor 4\n"))
  stray_read: i64 = streamnative.streamnative_fill(c, span(&store), i64(4294967296))
  stray_write: i64 = host.host_write(i64(4294967297), text_literal("not standard output\n"))
  (copied ? i32(0) | i32(1)) + (wrote > i64(0) ? i32(0) | i32(2)) + (stray_read < i64(0) ? i32(0) | i32(4)) + (stray_write < i64(0) ? i32(0) | i32(8))
}
`

// wasiWriteHost runs a WASI preview 1 command whose descriptor 1 takes at
// most two bytes for each fd_write and fails with ENOSPC (51) once it has
// taken as many bytes as the second argument says; every other descriptor is
// EBADF (8) and every other import ENOSYS (52). It prints the exit status
// and the bytes descriptor 1 took.
const wasiWriteHost = `
const args = typeof Deno === "undefined" ? process.argv.slice(1) : Deno.args;
const bytes = Uint8Array.from(atob(args[0]), c => c.charCodeAt(0));
const room = Number(args[1]);
let memory, taken = "", status = "none";
const wasi = {
  proc_exit(code) { status = code; throw wasi; },
  fd_write(fd, iovs, count, nwritten) {
    if (fd !== 1) return 8;
    const view = new DataView(memory.buffer);
    let n = 0;
    for (let i = 0; i < count && n === 0; i++) {
      const base = view.getUint32(iovs + 8 * i, true), len = view.getUint32(iovs + 8 * i + 4, true);
      if (len === 0) continue;
      if (taken.length >= room) return 51;
      n = Math.min(len, 2, room - taken.length);
      taken += String.fromCharCode(...new Uint8Array(memory.buffer, base, n));
    }
    view.setUint32(nwritten, n, true);
    return 0;
  },
};
const command = new WebAssembly.Module(bytes);
const imports = {};
for (const imp of WebAssembly.Module.imports(command)) {
  (imports[imp.module] ??= {})[imp.name] = wasi[imp.name] ?? (() => 52);
}
try {
  const instance = new WebAssembly.Instance(command, imports);
  memory = instance.exports.memory;
  instance.exports._start();
  status = 0;
} catch (e) {
  if (e !== wasi) throw e;
}
console.log(status + " " + taken);`

// exitWithStdout runs name with descriptor 1 set to stdout, closed when
// stdout is nil, and returns the exit status.
func exitWithStdout(t *testing.T, stdout *os.File, name string, args ...string) int {
	t.Helper()
	null, err := os.Open(os.DevNull)
	if err != nil {
		t.Fatal(err)
	}
	defer null.Close()
	process, err := os.StartProcess(name, append([]string{name}, args...), &os.ProcAttr{Files: []*os.File{null, stdout, os.Stderr}})
	if err != nil {
		t.Fatal(err)
	}
	timer := time.AfterFunc(30*time.Second, func() { _ = process.Kill() })
	defer timer.Stop()
	state, err := process.Wait()
	if err != nil {
		t.Fatal(err)
	}
	return state.ExitCode()
}

// A write the host refuses is a failure the program sees, and bytes go to
// the descriptor the program names: the hosted hook is write(2) on that
// descriptor and returns its result (docs/spec/90-backend.md §2a).
func TestHostWriteReportsFailure(t *testing.T) {
	app := writeApp(t, "writefailure", writeFailureApp)
	binary := filepath.Join(t.TempDir(), "writefailure")
	if code, out := oak(t, "build", "-o", binary, app); code != 0 {
		t.Fatalf("build exited %d\n%s", code, out)
	}
	if out, code := runWith(t, "", []string{}, binary); out != "hello" || code != 0 {
		t.Fatalf("open standard output: output %q exit %d, want hello and exit 0", out, code)
	}
	if code := exitWithStdout(t, nil, binary); code != 1 {
		t.Errorf("standard output closed: exit %d, want 1", code)
	}
	readOnly, err := os.Open(os.DevNull)
	if err != nil {
		t.Fatal(err)
	}
	defer readOnly.Close()
	if code := exitWithStdout(t, readOnly, binary); code != 1 {
		t.Errorf("standard output opened for reading only: exit %d, want 1", code)
	}
	// Linux has a device that is always full.
	if full, err := os.OpenFile("/dev/full", os.O_WRONLY, 0); err == nil {
		defer full.Close()
		if code := exitWithStdout(t, full, binary); code != 1 {
			t.Errorf("standard output on /dev/full: exit %d, want 1", code)
		}
	}

	copier := filepath.Join(t.TempDir(), "descriptors")
	descriptors := writeApp(t, "descriptors", descriptorApp)
	if code, out := oak(t, "build", "-o", copier, descriptors); code != 0 {
		t.Fatalf("build exited %d\n%s", code, out)
	}
	const sent = "bytes that arrived on descriptor 3\n"
	work := t.TempDir()
	if err := os.WriteFile(filepath.Join(work, "in"), []byte(sent), 0o644); err != nil {
		t.Fatal(err)
	}
	source, err := os.Open(filepath.Join(work, "in"))
	if err != nil {
		t.Fatal(err)
	}
	defer source.Close()
	sink, err := os.Create(filepath.Join(work, "out"))
	if err != nil {
		t.Fatal(err)
	}
	defer sink.Close()
	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()
	cmd := exec.CommandContext(ctx, copier)
	cmd.Stdin = strings.NewReader("standard input\n")
	cmd.ExtraFiles = []*os.File{source, sink} // descriptors 3 and 4
	stdout, err := cmd.Output()
	arrived, readErr := os.ReadFile(filepath.Join(work, "out"))
	if err != nil || readErr != nil || len(stdout) != 0 || string(arrived) != sent+"host_write to descriptor 4\n" {
		t.Errorf("descriptors: %v, %v; standard output %q, descriptor 4 %q", err, readErr, stdout, arrived)
	}

	// Under WASI the hook is wasi-libc's write over fd_write. This host's
	// descriptor 1 takes two bytes at a time, so each count is short and
	// host_write_all carries on; then it fails after three bytes, and at once.
	t.Run("wasip1", func(t *testing.T) {
		requireWASIZig(t)
		engine := wasmtest.Require(t)
		module := filepath.Join(t.TempDir(), "writefailure.wasm")
		if code, log := oak(t, "build", "--target", "wasip1/wasm32", "-o", module, app); code != 0 {
			t.Fatalf("WASI build exited %d\n%s", code, log)
		}
		data, err := os.ReadFile(module)
		if err != nil {
			t.Fatal(err)
		}
		for _, c := range []struct{ room, want string }{{"5", "0 hello\n"}, {"3", "1 hel\n"}, {"0", "1 \n"}} {
			ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
			out, err := engine.Command(ctx, wasiWriteHost, base64.StdEncoding.EncodeToString(data), c.room).CombinedOutput()
			cancel()
			if err != nil || string(out) != c.want {
				t.Errorf("room for %s bytes: %v, %q, want %q", c.room, err, out, c.want)
			}
		}
	})
	// Wasmtime opens no descriptor past 2 for a command without preopened
	// directories, so the copy and the line both fail (1 + 2) and nothing
	// reaches standard output.
	t.Run("wasmtime", func(t *testing.T) {
		wasmtime := wasmtimeOrSkip(t)
		dir := t.TempDir()
		module, copierModule := filepath.Join(dir, "writefailure.wasm"), filepath.Join(dir, "descriptors.wasm")
		for path, source := range map[string]string{module: app, copierModule: descriptors} {
			if code, log := oak(t, "build", "--target", "wasip1/wasm32", "-o", path, source); code != 0 {
				t.Fatalf("WASI build exited %d\n%s", code, log)
			}
		}
		if out, code := runWith(t, "", os.Environ(), wasmtime, "run", module); out != "hello" || code != 0 {
			t.Errorf("WASI open standard output: output %q exit %d, want hello and exit 0", out, code)
		}
		if out, code := runWith(t, "standard input\n", os.Environ(), wasmtime, "run", copierModule); out != "" || code != 3 {
			t.Errorf("WASI descriptors: output %q exit %d, want no output and exit 3", out, code)
		}
	})
}

// hmacDRBG is an independent HMAC_DRBG (NIST SP 800-90A Rev. 1 §10.1.2)
// over Go's crypto/hmac, the reference the Oak generator is compared with.
type hmacDRBG struct{ k, v []byte }

func newHMACDRBG(seed []byte) *hmacDRBG {
	d := &hmacDRBG{k: make([]byte, 32), v: bytes.Repeat([]byte{1}, 32)}
	d.update(seed)
	return d
}

func (d *hmacDRBG) round(sep byte, data []byte) {
	m := hmac.New(sha256.New, d.k)
	m.Write(d.v)
	m.Write([]byte{sep})
	m.Write(data)
	d.k = m.Sum(nil)
	m = hmac.New(sha256.New, d.k)
	m.Write(d.v)
	d.v = m.Sum(nil)
}

func (d *hmacDRBG) update(data []byte) {
	d.round(0, data)
	if len(data) != 0 {
		d.round(1, data)
	}
}

func (d *hmacDRBG) generate(n int, additional []byte) []byte {
	if len(additional) != 0 {
		d.update(additional)
	}
	var out []byte
	for len(out) < n {
		m := hmac.New(sha256.New, d.k)
		m.Write(d.v)
		d.v = m.Sum(nil)
		out = append(out, d.v...)
	}
	d.update(additional)
	return out[:n]
}

func oakBytes(b []byte) string {
	if len(b) == 0 {
		return "u8(0)"
	}
	parts := make([]string, len(b))
	for i, x := range b {
		parts[i] = fmt.Sprintf("u8(%d)", x)
	}
	return strings.Join(parts, ", ")
}

func TestDRBGMatchesNISTAndAnIndependentImplementation(t *testing.T) {
	// NIST CAVP HMAC_DRBG.rsp, [SHA-256], no prediction resistance,
	// 256-bit entropy, 128-bit nonce, COUNT = 0: the second 1024-bit
	// generation after instantiation.
	entropy, _ := hex.DecodeString("ca851911349384bffe89de1cbdc46e6831e44d34a4fb935ee285dd14b71a7488")
	nonce, _ := hex.DecodeString("659ba96c601dc69fc902940805ec0ca8")
	want := "e528e9abf2dece54d47c7e75e5fe302149f817ea9fb4bee6f4199697d04d5b89d54fbb978a15b5c443c9ec21036d2460b6f73ebad0dc2aba6e624abf07745bc107694bb7547bb0995f70de25d6b29e2d3011bb19d27676c07162c8b5ccde0668961df86803482cb37ed6d5c0bb8d50cf1f50d476aa0458bdaba806f48be9dcb8"
	ref := newHMACDRBG(append(append([]byte{}, entropy...), nonce...))
	ref.generate(128, nil)
	if got := hex.EncodeToString(ref.generate(128, nil)); got != want {
		t.Fatalf("the Go reference disagrees with NIST: %s", got)
	}
	// One Oak program runs a script of calls; the reference runs the same.
	type call struct {
		reseed     []byte
		n          int
		additional []byte
	}
	seed := append(append(append([]byte{}, entropy...), nonce...), []byte("oak personalization")...)
	script := []call{
		{n: 128}, {n: 128}, {n: 1}, {n: 31}, {n: 32}, {n: 33, additional: []byte("additional input")},
		{reseed: bytes.Repeat([]byte{0x5a}, 40)}, {n: 100}, {n: 64, additional: bytes.Repeat([]byte{7}, 70)}, {n: 0},
	}
	var body strings.Builder
	var expected strings.Builder
	d := newHMACDRBG(seed)
	for i, c := range script {
		if c.reseed != nil {
			d.update(c.reseed)
			fmt.Fprintf(&body, "  r%d: [%d]u8 = [%d]u8{ %s }\n  ok = ok && drbg.drbg_reseed(state, view(&r%d))\n", i, len(c.reseed), len(c.reseed), oakBytes(c.reseed), i)
			continue
		}
		out := d.generate(c.n, c.additional)
		fmt.Fprintf(&expected, "%s\n", hex.EncodeToString(out))
		add := "empty"
		if c.additional != nil {
			fmt.Fprintf(&body, "  a%d: [%d]u8 = [%d]u8{ %s }\n", i, len(c.additional), len(c.additional), oakBytes(c.additional))
			add = fmt.Sprintf("view(&a%d)", i)
		}
		size := c.n
		if size == 0 {
			size = 1
		}
		fmt.Fprintf(&body, "  o%d: [%d]u8\n  ok = ok && gen(state, span(&o%d), u32(%d), %s)\n  emit(view(&o%d), u32(%d))\n", i, size, i, c.n, add, i, c.n)
	}
	source := fmt.Sprintf(`import("crypto/drbg")
import("host")

emit: (bytes: []u8, n: u32): () {
  digits: [16]u8 = [16]u8{ u8(48), u8(49), u8(50), u8(51), u8(52), u8(53), u8(54), u8(55), u8(56), u8(57), u8(97), u8(98), u8(99), u8(100), u8(101), u8(102) }
  pair: [2]u8
  i: u32 = u32(0)
  while i < n {
    pair[0] = digits[u32(bytes[i] >> u8(4))]
    pair[1] = digits[u32(bytes[i] & u8(15))]
    _ = host.host_write_all(host.host_stdout(), view(&pair))
    i = i + u32(1)
  }
  nl: [1]u8 = [1]u8{ u8(10) }
  _ = host.host_write_all(host.host_stdout(), view(&nl))
}

// gen draws n bytes into the front of out; the span lives for the call.
gen: (state: [*]drbg.Drbg, out: [*]u8, n: u32, additional: []u8): Bool {
  part: [*]u8 = subslice(out, u32(0), n)
  drbg.drbg_generate(state, part, additional)
}

main: (): i32 {
  seed: [%d]u8 = [%d]u8{ %s }
  st: [1]drbg.Drbg
  state: [*]drbg.Drbg = span(&st)
  state[0] = drbg.drbg_empty()
  none: [1]u8
  noneview: []u8 = view(&none)
  empty: []u8 = subslice(noneview, u32(0), u32(0))
  ok: Bool = drbg.drbg_instantiate(state, view(&seed))
  short: [31]u8
  refused: Bool = !drbg.drbg_reseed(state, view(&short))
%s  ok && refused ? i32(0) | i32(1)
}
`, len(seed), len(seed), oakBytes(seed), body.String())
	app := writeApp(t, "drbg", source)
	binary := filepath.Join(t.TempDir(), "drbg")
	if code, out := oak(t, "build", "-o", binary, app); code != 0 {
		t.Fatalf("build exited %d\n%s", code, out)
	}
	out, code := runWith(t, "", []string{}, binary)
	if code != 0 || out != expected.String() {
		t.Fatalf("exit %d\nOak:\n%s\nGo reference:\n%s", code, out, expected.String())
	}
}

// entropyApp seeds a generator from the operating system at the edge and
// prints a 16-byte token drawn by a core that forbids host effects.
const entropyApp = `import("crypto/drbg")
import("entropynative")
import("host")

token: (state: [*]drbg.Drbg, out: [*]u8): Bool forbids { Host.Entropy, Host.Read } {
  none: [1]u8
  whole: []u8 = view(&none)
  drbg.drbg_generate(state, out, subslice(whole, u32(0), u32(0)))
}

main: (): i32 {
  st: [1]drbg.Drbg
  state: [*]drbg.Drbg = span(&st)
  state[0] = drbg.drbg_empty()
  label: [3]u8 = [3]u8{ u8(111), u8(97), u8(107) }
  ok: Bool = entropynative.entropynative_drbg(state, view(&label))
  bytes: [16]u8
  ok = ok && token(state, span(&bytes))
  digits: [16]u8 = [16]u8{ u8(48), u8(49), u8(50), u8(51), u8(52), u8(53), u8(54), u8(55), u8(56), u8(57), u8(97), u8(98), u8(99), u8(100), u8(101), u8(102) }
  text: [33]u8
  i: u32 = u32(0)
  while i < u32(16) {
    text[u32(2) * i] = digits[u32(bytes[i] >> u8(4))]
    text[u32(2) * i + u32(1)] = digits[u32(bytes[i] & u8(15))]
    i = i + u32(1)
  }
  text[32] = u8(10)
  _ = host.host_write_all(host.host_stdout(), view(&text))
  okb: [1]Bool
  _ = entropynative.entropynative_u64(span(&okb))
  ok && okb[0] ? i32(0) | i32(1)
}
`

func TestEntropySeedsAGeneratorAtTheEdge(t *testing.T) {
	app := writeApp(t, "entropy", entropyApp)
	binary := filepath.Join(t.TempDir(), "entropy")
	if code, out := oak(t, "build", "-o", binary, app); code != 0 {
		t.Fatalf("build exited %d\n%s", code, out)
	}
	first, c1 := runWith(t, "", []string{}, binary)
	second, c2 := runWith(t, "", []string{}, binary)
	if c1 != 0 || c2 != 0 || len(first) != 33 || first == second {
		t.Fatalf("two seeded runs: %q (exit %d), %q (exit %d); want two different tokens", first, c1, second, c2)
	}
	wasmtime := wasmtimeOrSkip(t)
	module := filepath.Join(t.TempDir(), "entropy.wasm")
	if code, log := oak(t, "build", "--target", "wasip1/wasm32", "-o", module, app); code != 0 {
		t.Fatalf("WASI build exited %d\n%s", code, log)
	}
	a, ca := runWith(t, "", os.Environ(), wasmtime, "run", module)
	b, cb := runWith(t, "", os.Environ(), wasmtime, "run", module)
	if ca != 0 || cb != 0 || len(a) != 33 || a == b {
		t.Fatalf("WASI seeded runs: %q (exit %d), %q (exit %d)", a, ca, b, cb)
	}
}

// pagesApp maps a megabyte at the edge, owns it as a Buffer, and hands a
// core that forbids Memory.Allocate an arena over it; the memory arrives
// zeroed and goes back to the host. Then it asks for the two regions of
// docs/notes/v1-review-2026-11/stdlib-hosted.md, F5: 4 GiB - 1 bytes, the
// most a Buffer holds, and 4 GiB - 128 KiB. It exits 0 when the host
// refuses both, 3 when a region it was granted held that many zeroed bytes
// from the first to the last and went back, 1 when the megabyte went wrong,
// and 2 when a granted region was not whole.
const pagesApp = `import("arena")
import("pagesnative")

// The core allocates by bookkeeping over the span it is handed, and says so.
squares: (heap: [*]u8, a: arena.Arena, n: u32): u64 forbids { Memory.Allocate } {
  r: arena.Reservation = arena.arena_reserve(a, n, u32(64))
  total: u64 = u64(0)
  r.ok ? {
    region: [*]u8 = subslice(heap, r.offset, n)
    i: u32 = u32(0)
    while i < n {
      region[i] = u8_trunc_u32((i * i) % u32(251))
      total = total + u64(region[i])
      i = i + u32(1)
    }
  }
  total
}

expected: (n: u32): u64 {
  total: u64 = u64(0)
  i: u32 = u32(0)
  while i < n {
    total = total + u64((i * i) % u32(251))
    i = i + u32(1)
  }
  total
}

ends_zero: (bytes: []u8): Bool = bytes[0] == u8(0) && bytes[len(bytes) - u32(1)] == u8(0)

// ends_hold writes the first and the last byte of a region and reads them
// back.
ends_hold: (bytes: [*]u8): Bool {
  last: u32 = len(bytes) - u32(1)
  bytes[0] = u8(1)
  bytes[last] = u8(2)
  bytes[0] == u8(1) && bytes[last] == u8(2)
}

// edge asks for a region and returns 0 when the host refuses, 1 when it
// hands over that many zeroed bytes, the program's from the first to the
// last, and takes them back, and 2 for any other answer.
edge: (size: u32): i32 {
  okb: [1]Bool
  p: c.Ptr = pagesnative.pagesnative_map(size, span(&okb))
  answer: i32 = i32(0)
  okb[0] ? {
    unsafe {
      heap: Buffer[u8] = c.own[u8](p, size)
      whole: Bool = len(heap) == size && ends_zero(view(&heap)) && ends_hold(span(&heap))
      freed: Bool = pagesnative.pagesnative_unmap(c.disown(heap), size)
      answer = whole && freed ? i32(1) | i32(2)
    }
  }
  answer
}

main: (): i32 {
  okb: [1]Bool
  size: u32 = u32(1048576)
  p: c.Ptr = pagesnative.pagesnative_map(size, span(&okb))
  got: u64 = u64(0)
  zeroed: Bool = false
  freed: Bool = false
  okb[0] ? {
    unsafe {
      heap: Buffer[u8] = c.own[u8](p, size)
      zeroed = ends_zero(view(&heap))
      capacity: u32 = len(heap)
      got = squares(span(&heap), arena.arena_new(capacity), u32(65536))
      freed = pagesnative.pagesnative_unmap(c.disown(heap), size)
    }
  }
  refused: [1]Bool
  _ = pagesnative.pagesnative_map(u32(0), span(&refused))
  largest: i32 = edge(u32(4294967295))
  near: i32 = edge(u32(4294836224))
  status: i32 = i32(0)
  largest != i32(0) || near != i32(0) ? { status = i32(3) }
  largest == i32(2) || near == i32(2) ? { status = i32(2) }
  !(okb[0] && zeroed && freed && !refused[0] && got == expected(u32(65536))) ? { status = i32(1) }
  status
}
`

// unmappableApp asks a WASI module for three lengths it cannot map and
// exits 0 when each is refused: 4 GiB - 1, 2 GiB, and 2 GiB - 256 KiB, the
// one of them that the shim passes on to its allocator.
const unmappableApp = `import("pagesnative")

refused: (size: u32): Bool {
  ok: [1]Bool
  _ = pagesnative.pagesnative_map(size, span(&ok))
  !ok[0]
}

main: (): i32 {
  refused(u32(4294967295)) && refused(u32(2147483648)) && refused(u32(2147221504)) ? i32(0) | i32(1)
}
`

// wrappingAllocator stands in for the allocators zig ships for WASI, which
// do not answer a length near the top of the address space cleanly
// (docs/spec/90-backend.md §2a). Included ahead of the generated C, it takes
// posix_memalign's place there. Where the length and the alignment, rounded
// up to a page, are no increment sbrk can express, it traps, as emmalloc
// does through wasi-libc's sbrk. Above a megabyte it reports success for a
// block of 64 KiB, as emmalloc and zig 0.16's allocator do for a block that
// is too small once their size arithmetic has wrapped.
const wrappingAllocator = `#define _DEFAULT_SOURCE 1
#include <stdint.h>
#include <stdlib.h>
static int oak_test_memalign(void **out, size_t alignment, size_t n) {
  if (n > (size_t)PTRDIFF_MAX - alignment - 65535) { __builtin_trap(); }
  return posix_memalign(out, alignment, n > 1048576 ? 65536 : n);
}
#define posix_memalign oak_test_memalign
`

// Every target answers the largest requests cleanly: it refuses, or it
// hands over the whole region, and it never traps or grants a length it
// wrapped (docs/spec/90-backend.md §2a).
func TestPagesMappedAtTheEdge(t *testing.T) {
	app := writeApp(t, "pages", pagesApp)
	binary := filepath.Join(t.TempDir(), "pages")
	if code, out := oak(t, "build", "-o", binary, app); code != 0 {
		t.Fatalf("build exited %d\n%s", code, out)
	}
	// A 64-bit host has the address space for both regions, so it may grant
	// them (3) or refuse them (0).
	if out, code := runWith(t, "", []string{}, binary); code != 0 && code != 3 {
		t.Fatalf("pages: exit %d, want 0 or 3\n%s", code, out)
	}
	requireWASIZig(t)
	module := filepath.Join(t.TempDir(), "pages.wasm")
	if code, log := oak(t, "build", "--target", "wasip1/wasm32", "-o", module, app); code != 0 {
		t.Fatalf("WASI build exited %d\n%s", code, log)
	}
	// A wasm32 module's 4 GiB hold the module as well, so there a grant of
	// either region is a wrapped length and the refusal is the only clean
	// answer. The program asks nothing of its host but proc_exit, so without
	// Wasmtime it runs under the JavaScript engine's minimal host.
	if status := runWASIModule(t, module); status != 0 {
		t.Fatalf("WASI pages: exit status %d, want 0", status)
	}
	// Whichever allocator the toolchain ships, the shim neither asks it for
	// a length it cannot take from the host nor believes a block that does
	// not hold the length.
	t.Run("wrapping allocator", func(t *testing.T) {
		header := filepath.Join(t.TempDir(), "wrapping.h")
		if err := os.WriteFile(header, []byte(wrappingAllocator), 0o644); err != nil {
			t.Fatal(err)
		}
		if strings.ContainsAny(header, " \t\n") {
			t.Skipf("OAK_CFLAGS is split at white space, which %q contains", header)
		}
		t.Setenv("OAK_CC", "zig")
		t.Setenv("OAK_CFLAGS", "cc --target=wasm32-wasi -Wl,--strip-debug -include "+header)
		t.Setenv("OAKCACHE", "off") // the build cache's key does not cover the header's bytes
		module := filepath.Join(t.TempDir(), "unmappable.wasm")
		if code, log := oak(t, "build", "--target", "wasip1/wasm32", "-o", module, writeApp(t, "unmappable", unmappableApp)); code != 0 {
			t.Fatalf("WASI build exited %d\n%s", code, log)
		}
		if status := runWASIModule(t, module); status != 0 {
			t.Fatalf("WASI unmappable: exit status %d, want 0", status)
		}
	})
}

// The simulated realizations under `oak test`: the same tape draws the same
// inputs; streams lose and duplicate nothing through every fault; entropy
// from the tape seeds a generator reproducibly and its unavailability fault
// fires; a zero tape is the plainest run.
const simulatedTests = `package main

import("arena")
import("buffer")
import("crypto/drbg")
import("entropysim")
import("process")
import("processsim")
import("stream")
import("streamsim")
import(testing)

draw_inputs: (data: []u8, inputs: [*]process.Inputs, store: [*]u8): u32 {
  inputs[0] = process.inputs_empty()
  t: [1]TestChoices
  choices: [*]TestChoices = span(&t)
  choices[0] = TestChoices { offset: u32(0) }
  added: u32 = processsim.processsim_args(inputs, store, u32(6), choices, data)
  name: [4]u8 = [4]u8{ u8(72), u8(79), u8(77), u8(69) }
  _ = processsim.processsim_env(inputs, store, view(&name), choices, data)
  added
}

flags: (inputs: [*]process.Inputs, store: []u8): u32 forbids { Host.Read } {
  n: u32 = u32(0)
  i: u32 = u32(1)
  while i < process.inputs_arg_count(inputs) {
    arg: []u8 = process.inputs_arg(inputs, store, i)
    len(arg) >= u32(2) && arg[0] == u8(45) && arg[1] == u8(45) ? { n = n + u32(1) }
    i = i + u32(1)
  }
  n
}

// 8300 the same tape draws the same inputs; 8301 a zero tape is the name alone.
PropertyProcessSimReplays: (data: []u8): () {
  ra: [1]process.Inputs
  rb: [1]process.Inputs
  a: [4096]u8
  b: [4096]u8
  na: u32 = draw_inputs(data, span(&ra), span(&a))
  nb: u32 = draw_inputs(data, span(&rb), span(&b))
  test_check(na == nb && flags(span(&ra), view(&a)) == flags(span(&rb), view(&b)), u32(8300))
  test_check(flags(span(&ra), view(&a)) < na || na == u32(0), u32(8300))
}

TestProcessSimZeroTape: (): () {
  zero: [4]u8
  r: [1]process.Inputs
  s: [256]u8
  n: u32 = draw_inputs(view(&zero), span(&r), span(&s))
  test_check(n == u32(1) && process.inputs_env_count(span(&r)) == u32(0), u32(8301))
}

// 8302 every delivered byte reaches the capture exactly once.
PropertyStreamSimLosesNothing: (data: []u8): () {
  script: [24]u8 = [24]u8{ u8(115), u8(105), u8(109), u8(117), u8(108), u8(97), u8(116), u8(101), u8(100), u8(32), u8(115), u8(116), u8(114), u8(101), u8(97), u8(109), u8(32), u8(98), u8(121), u8(116), u8(101), u8(115), u8(33), u8(10) }
  t: [1]TestChoices
  choices: [*]TestChoices = span(&t)
  choices[0] = TestChoices { offset: u32(0) }
  si: [1]streamsim.StreamSim
  so: [1]streamsim.StreamSim
  sim_in: [*]streamsim.StreamSim = span(&si)
  sim_out: [*]streamsim.StreamSim = span(&so)
  sim_in[0] = streamsim.streamsim_new()
  sim_out[0] = streamsim.streamsim_new()
  c: [1]buffer.Cursor
  cursor: [*]buffer.Cursor = span(&c)
  buffer.reset(cursor)
  store: [8]u8
  capture: [32]u8
  done: Bool = false
  steps: u32 = u32(0)
  while !done && steps < u32(400) {
    _ = buffer.compact(cursor, span(&store))
    got: i64 = streamsim.streamsim_fill(sim_in, view(&script), cursor, span(&store), u32(7), choices, data)
    done = got == i64(0) && buffer.live_len(cursor, u32(8)) == u32(0)
    tries: u32 = u32(0)
    while buffer.live_len(cursor, u32(8)) != u32(0) && tries < u32(50) {
      _ = streamsim.streamsim_drain(sim_out, span(&capture), cursor, view(&store), u32(7), choices, data)
      tries = tries + u32(1)
    }
    steps = steps + u32(1)
  }
  delivered: u32 = streamsim.streamsim_captured(sim_in)
  ok: Bool = done && streamsim.streamsim_captured(sim_out) == delivered
  i: u32 = u32(0)
  while ok && i < delivered {
    ok = capture[i] == script[i]
    i = i + u32(1)
  }
  test_check(ok, u32(8302))
}

// 8310 read_full and write_all over the simulated transfers keep the exact
// prefix through every fault (docs/spec/122-stream.md section 5): an error
// is resumed from the count it reported, an early end stops the read, a
// full capture stops the write, and the bytes are the script's, in order.
stream_code: (s: stream.Status): u32 = s ? | .Ready => u32(0) | .End => u32(1) | .Blocked => u32(2) | .Canceled => u32(3) | .Failed => u32(4) | .Stalled => u32(5)

PropertyStreamTransfersKeepPrefix: (data: []u8): () {
  script: [40]u8
  i: u32 = u32(0)
  while i < u32(40) {
    script[i] = u8_trunc_u32((i * u32(13) + u32(5)) & u32(255))
    i = i + u32(1)
  }
  t: [1]TestChoices
  choices: [*]TestChoices = span(&t)
  choices[0] = TestChoices { offset: u32(0) }
  si: [1]streamsim.StreamSim
  so: [1]streamsim.StreamSim
  sim_in: [*]streamsim.StreamSim = span(&si)
  sim_out: [*]streamsim.StreamSim = span(&so)
  sim_in[0] = streamsim.streamsim_new()
  sim_out[0] = streamsim.streamsim_new()
  got: [40]u8
  capture: [32]u8
  ok: Bool = true
  total: u32 = u32(0)
  ended: Bool = false
  rounds: u32 = u32(0)
  while ok && !ended && total < u32(40) && rounds < u32(1000) {
    rounds = rounds + u32(1)
    want: u32 = u32(40) - total < u32(16) ? u32(40) - total | u32(16)
    p: stream.Progress = stream.begin(want)
    while stream.pending(p) {
      p = stream.advance(p, streamsim.streamsim_read(sim_in, view(&script), span(&got)[total + p.done:total + want], u32(7), choices, data))
    }
    status: u32 = stream_code(p.status)
    ok = streamsim.streamsim_captured(sim_in) == total + p.done && (status == u32(0) && stream.complete(p) || status == u32(1) || status == u32(4) && p.cause == i32(0) - i32(5))
    ended = status == u32(1)
    total = total + p.done
  }
  ok = ok && rounds < u32(1000) && (total == u32(40) || sim_in[0].early_ends == u32(1))
  i = u32(0)
  while ok && i < u32(40) {
    ok = got[i] == (i < total ? script[i] | u8(0))
    i = i + u32(1)
  }
  sent: u32 = u32(0)
  full: Bool = false
  while ok && !full && sent < total && rounds < u32(2000) {
    rounds = rounds + u32(1)
    q: stream.Progress = stream.begin(total - sent)
    while stream.pending(q) {
      q = stream.advance(q, streamsim.streamsim_write(sim_out, span(&capture), view(&got)[sent + q.done:total], u32(7), choices, data))
    }
    status: u32 = stream_code(q.status)
    ok = streamsim.streamsim_captured(sim_out) == sent + q.done && (status == u32(0) && stream.complete(q) || status == u32(1) || status == u32(4) && q.cause == i32(0) - i32(5))
    full = status == u32(1)
    sent = sent + q.done
  }
  ok = ok && rounds < u32(2000) && sent == (total < u32(32) ? total | u32(32)) && (!full || sent == u32(32))
  i = u32(0)
  while ok && i < sent {
    ok = capture[i] == script[i]
    i = i + u32(1)
  }
  test_check(ok, u32(8310))
}

seeded_token: (data: []u8, out: [*]u8): Bool {
  t: [1]TestChoices
  choices: [*]TestChoices = span(&t)
  choices[0] = TestChoices { offset: u32(0) }
  st: [1]drbg.Drbg
  state: [*]drbg.Drbg = span(&st)
  state[0] = drbg.drbg_empty()
  label: [3]u8 = [3]u8{ u8(115), u8(105), u8(109) }
  none: [1]u8
  whole: []u8 = view(&none)
  entropysim.entropysim_drbg(state, view(&label), u32(0), choices, data) && drbg.drbg_generate(state, out, subslice(whole, u32(0), u32(0)))
}

// 8303 a tape seeds the same generator twice; 8304 the unavailability fault fires.
PropertyEntropySimReplays: (data: []u8): () {
  a: [16]u8
  b: [16]u8
  ok: Bool = seeded_token(data, span(&a)) && seeded_token(data, span(&b))
  same: Bool = true
  i: u32 = u32(0)
  while i < u32(16) {
    same = same && a[i] == b[i]
    i = i + u32(1)
  }
  test_check(ok && same, u32(8303))
}

// store_pairs reserves a header, n keys and n values from the arena it is
// handed and returns how many of the three reservations it made; it stops
// at the first that fails and never writes outside what it reserved.
store_pairs: (heap: [*]u8, start: arena.Arena, n: u32): u32 forbids { Memory.Allocate } {
  done: u32 = u32(0)
  header: arena.Reservation = arena.arena_reserve(start, u32(64), u32(64))
  header.ok ? {
    done = u32(1)
    keys: arena.Reservation = arena.arena_reserve(header.arena, n * u32(4), u32(8))
    keys.ok ? {
      done = u32(2)
      values: arena.Reservation = arena.arena_reserve(keys.arena, n * u32(4), u32(8))
      values.ok ? {
        done = u32(3)
        region: [*]u8 = subslice(heap, values.offset, n * u32(4))
        i: u32 = u32(0)
        while i < len(region) {
          region[i] = u8(1)
          i = i + u32(1)
        }
      }
    }
  }
  done
}

// 8400 under each failure plan the consumer stops exactly at the plan;
// 8401 once the plan is out of reach it completes, every failure path run.
TestEveryAllocationFailure: (): () {
  store: [4096]u8
  plan: u32 = u32(0)
  finished: Bool = false
  while !finished && plan < u32(16) {
    done: u32 = store_pairs(span(&store), arena.arena_failing(u32(4096), plan), u32(100))
    test_check(done == plan || (done == u32(3) && plan >= u32(3)), u32(8400))
    finished = done == u32(3)
    plan = plan + u32(1)
  }
  test_check(finished && plan == u32(4), u32(8401))
  ordinary: arena.Arena = arena.arena_new(u32(4096))
  test_check(store_pairs(span(&store), ordinary, u32(100)) == u32(3), u32(8401))
}

// 8402 a tape-drawn plan, and a reset that keeps it.
PropertyAllocationFailurePlan: (data: []u8): () {
  t: [1]TestChoices
  choices: [*]TestChoices = span(&t)
  choices[0] = TestChoices { offset: u32(0) }
  plan: u32 = test_range(choices, data, u32(0), u32(5))
  store: [4096]u8
  a: arena.Arena = arena.arena_failing(u32(4096), plan)
  done: u32 = store_pairs(span(&store), a, u32(50))
  test_check(done == (plan < u32(3) ? plan | u32(3)), u32(8402))
  first: arena.Reservation = arena.arena_reserve(a, u32(8), u32(1))
  kept: arena.Arena = arena.arena_reset(first.ok ? first.arena | a)
  test_check(arena.arena_reservations(kept) == (plan == u32(0) ? u32(0) | u32(1)), u32(8402))
}

TestEntropySimUnavailable: (): () {
  roll: [4]u8 = [4]u8{ u8(7), u8(0), u8(0), u8(0) }
  t: [1]TestChoices
  choices: [*]TestChoices = span(&t)
  choices[0] = TestChoices { offset: u32(0) }
  dst: [8]u8
  test_check(!entropysim.entropysim_fill(span(&dst), entropysim.ENTROPYSIM_UNAVAILABLE, choices, view(&roll)), u32(8304))
}
`

func TestSimulatedHostCapabilities(t *testing.T) {
	dir := filepath.Join(t.TempDir(), "sim")
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	files := map[string]string{
		"oak.mod":      "module example.com/sim\noak 0.1.0\n",
		"main.oak":     "package main\n\nmain: (): i32 = i32(0)\n",
		"sim_test.oak": simulatedTests,
	}
	for name, text := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	// The seven simulations check deterministic outcomes. Include process
	// startup in their wall-clock allowance on shared ARM64 runners.
	code, out := oak(t, "test", "--runs", "200", "--timeout", "2m", dir)
	if code != 0 {
		t.Fatalf("oak test exited %d\n%s", code, out)
	}
	for _, name := range []string{"PropertyProcessSimReplays", "TestProcessSimZeroTape", "PropertyStreamSimLosesNothing", "PropertyStreamTransfersKeepPrefix", "PropertyEntropySimReplays", "TestEntropySimUnavailable", "TestEveryAllocationFailure", "PropertyAllocationFailurePlan"} {
		if !strings.Contains(out, "PASS "+filepath.Join(dir, name)+" (") {
			t.Fatalf("%s did not pass\n%s", name, out)
		}
	}
}

// Only a program that imports a capability package gets its shims, and only
// one that captures its arguments gets main(int argc, char **argv); a plain
// program and one that only writes keep their C.
func TestHostCapabilitiesArePayForUse(t *testing.T) {
	writes := writeApp(t, "writes", "import(\"host\")\n\nmain: (): i32 {\n  msg: [1]u8 = [1]u8{ u8(10) }\n  _ = host.host_write_all(host.host_stdout(), view(&msg))\n  i32(0)\n}\n")
	for name, comp := range map[string]compiler.Compilation{
		"plain":      compiler.New().WithSource("plain.oak", "main: (): i32 = i32(0)\n"),
		"write-only": compiler.New().WithPackageDir(writes),
	} {
		code, err := comp.EmitC().Get()
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		for _, absent := range []string{"oak_host_arg", "oak_host_read", "oak_host_env", "oak_host_entropy", "getentropy", "oak_host_pages", "mmap("} {
			if strings.Contains(code, absent) {
				t.Errorf("%s: emits %s", name, absent)
			}
		}
		if !strings.Contains(code, "int main(void) {") {
			t.Errorf("%s: main changed", name)
		}
	}
	for app, wants := range map[string][]string{
		echoApp:    {"int main(int argc, char **argv) {", "oak_host_argv_value = argv;", "getenv(key)"},
		upperApp:   {"read((int)fd, buf, len)", "int main(void) {"},
		entropyApp: {"getentropy(buf + done, n)", "int main(void) {"},
		pagesApp:   {"MAP_PRIVATE | MAP_ANONYMOUS", "posix_memalign(&p, 65536, len)", "#define _DEFAULT_SOURCE 1", "int main(void) {"},
	} {
		code, err := compiler.New().WithPackageDir(writeApp(t, "app", app)).EmitC().Get()
		if err != nil {
			t.Fatal(err)
		}
		for _, want := range wants {
			if !strings.Contains(code, want) {
				t.Errorf("C lacks %q", want)
			}
		}
	}
}
