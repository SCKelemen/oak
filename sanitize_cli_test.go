package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// overClaimProgram claims 8 bytes of a 4-byte allocation inside unsafe and
// reads index 6: Oak's own bounds check trusts the claimed length, so only
// a sanitizer sees the read past the allocation (docs/notes/
// sanitizers-2026-11.md, "What exists today").
const overClaimProgram = `malloc: (n: c.Size): c.Ptr = c.extern("malloc")
free: (p: c.Ptr): () = c.extern("free")

read_at: (v: []u8, i: u32): u8 = v[i]

peek_past: (claimed: u32, i: u32): u8 {
  p: c.Ptr = malloc(c.Size(u32(4)))
  r: u8 = 0
  unsafe {
    b: Buffer[u8] = c.own[u8](p, claimed)
    r = read_at(view(&b), i)
    free(c.disown(b))
  }
  r
}

main: (): i32 = peek_past(u32(8), u32(6)) == u8(255) ? 1 | 0
`

// cleanProgram is correct Oak whose C must give no sanitizer anything to
// report: signed arithmetic wraps in Oak (docs/spec/20-types.md section
// 11.1), so the emitter must not write C signed overflow, and shifts,
// owned arrays, records and loops are ordinary.
const cleanProgram = `Pair: type = struct { a: u32, b: u8 }

mix: (x: i32, k: u32): u32 = u32_bits_i32(x + i32(1)) ^ (k << u32(3))

main: (): i32 {
  big: i32 = 2147483647
  wrapped: i32 = big + i32(1)
  table: [8]u32
  i: u32 = 0
  while i < u32(8) {
    table[i] = i * u32(2654435761)
    i = i + u32(1)
  }
  p: Pair = Pair { a: mix(wrapped, table[7] >> u32(29)), b: u8(255) + u8(1) }
  wrapped < big && p.b == u8(0) && p.a != u32(0) ? 42 | 1
}
`

// sanitizersRun reports whether the host's C compiler builds and runs a
// program under set; a test that needs the runtimes skips without them,
// unless OAK_REQUIRE_SANITIZERS=1 makes the missing tool a failure (CI).
func sanitizersRun(t *testing.T, set string) {
	t.Helper()
	dir := t.TempDir()
	file := filepath.Join(dir, "trivial.oak")
	if err := os.WriteFile(file, []byte("main: (): i32 = 0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if code, log := oak(t, "run", "--sanitize="+set, file); code != 0 {
		if os.Getenv("OAK_REQUIRE_SANITIZERS") == "1" {
			t.Fatalf("the host C compiler cannot run a program under %s:\n%s", set, log)
		}
		t.Skipf("the host C compiler cannot run a program under %s:\n%s", set, lastLine(log))
	}
}

func lastLine(log string) string {
	lines := strings.Split(strings.TrimSpace(log), "\n")
	return lines[len(lines)-1]
}

func writeProgram(t *testing.T, name, source string) string {
	t.Helper()
	file := filepath.Join(t.TempDir(), name)
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	return file
}

// TestSanitizeRefusals checks the refusals that need no C compiler: each
// names what the build cannot carry and what it can.
func TestSanitizeRefusals(t *testing.T) {
	file := writeProgram(t, "trivial.oak", "main: (): i32 = 0\n")
	cases := []struct {
		args []string
		want string
	}{
		{[]string{"build", "--sanitize=adress", file}, `unknown sanitizer "adress"`},
		{[]string{"build", "--sanitize=address,thread", file}, "cannot instrument one program together"},
		{[]string{"build", "--sanitize", "--native", file}, "natively lowered bodies are machine code no sanitizer sees"},
		{[]string{"build", "--sanitize", "--link", "oak", file}, "natively lowered bodies"},
		{[]string{"build", "--sanitize", "--emit-c", file}, "--emit-c writes C"},
		{[]string{"build", "--sanitize", "--target", "core/wasm32", file}, "no C for a sanitizer to instrument"},
		{[]string{"build", "--sanitize=address", "--target", "linux/riscv64", file}, "needs the host target"},
		{[]string{"run", "--sanitize=thread", "--asm", "native", file}, "--asm native assembles the asm units"},
		{[]string{"run", "--sanitize", "--native", file}, "natively lowered bodies"},
		{[]string{"test", "--sanitize=address,memory", filepath.Dir(file)}, "cannot instrument one program together"},
	}
	host := target.Host()
	for _, name := range []toolchain.Sanitizer{toolchain.Memory, toolchain.Leak, toolchain.HWAddress} {
		if err := (toolchain.Sanitizers{name}).Check(host); err != nil {
			cases = append(cases, struct {
				args []string
				want string
			}{[]string{"build", "--sanitize=" + string(name), file}, "is not available on " + host.String()})
			break
		}
	}
	for _, tc := range cases {
		if code, log := oak(t, tc.args...); code != 2 || !strings.Contains(log, tc.want) {
			t.Errorf("oak %s: exit %d, want 2 and %q\n%s", strings.Join(tc.args, " "), code, tc.want, log)
		}
	}
}

// TestRunSanitizeReportsAnOverClaim checks that oak run --sanitize finds
// the read past an unsafe over-claim, names the runtime that stopped the
// program, and points at Oak lines.
func TestRunSanitizeReportsAnOverClaim(t *testing.T) {
	sanitizersRun(t, "address,undefined")
	file := writeProgram(t, "overclaim.oak", overClaimProgram)
	code, log := oak(t, "run", "--sanitize=address", file)
	for _, want := range []string{
		"ERROR: AddressSanitizer: heap-buffer-overflow",
		"oak run: AddressSanitizer reported an error in the program",
		"overclaim.oak:",
	} {
		if !strings.Contains(log, want) {
			t.Errorf("oak run --sanitize=address: missing %q (exit %d)\n%s", want, code, log)
		}
	}
	if code == 0 {
		t.Errorf("the reported program exited 0")
	}
	// The bare switch selects address and undefined; one of them stops it.
	code, log = oak(t, "run", "--sanitize", file)
	if code == 0 || !strings.Contains(log, "reported an error in the program") {
		t.Errorf("oak run --sanitize: exit %d, want a named report\n%s", code, log)
	}
}

// TestRunSanitizeCleanProgram checks that correct Oak runs clean under the
// sanitizers: Oak's emitted C must not itself be undefined behavior.
func TestRunSanitizeCleanProgram(t *testing.T) {
	sanitizersRun(t, "address,undefined")
	file := writeProgram(t, "clean.oak", cleanProgram)
	if code, log := oak(t, "run", "--sanitize", file); code != 42 || strings.Contains(log, "Sanitizer") || strings.Contains(log, "runtime error") {
		t.Fatalf("oak run --sanitize clean.oak: exit %d, want 42 and no report\n%s", code, log)
	}
	if err := (toolchain.Sanitizers{toolchain.Thread}).Check(target.Host()); err == nil {
		sanitizersRun(t, "thread")
		if code, log := oak(t, "run", "--sanitize=thread", file); code != 42 || strings.Contains(log, "Sanitizer") {
			t.Fatalf("oak run --sanitize=thread clean.oak: exit %d, want 42 and no report\n%s", code, log)
		}
	}
}

// TestBuildSanitizeLinksTheRuntime checks that oak build --sanitize writes
// an executable carrying the runtime: asked for its options, AddressSanitizer
// lists them.
func TestBuildSanitizeLinksTheRuntime(t *testing.T) {
	sanitizersRun(t, "address,undefined")
	file := writeProgram(t, "clean.oak", cleanProgram)
	binary := filepath.Join(t.TempDir(), "clean")
	if code, log := oak(t, "build", "--sanitize", "-o", binary, file); code != 0 {
		t.Fatalf("oak build --sanitize: exit %d\n%s", code, log)
	}
	run := exec.Command(binary)
	run.Env = append(os.Environ(), "ASAN_OPTIONS=help=1")
	out, _ := run.CombinedOutput()
	if !strings.Contains(string(out), "AddressSanitizer") {
		t.Fatalf("the sanitized executable did not list AddressSanitizer's options:\n%s", out)
	}
}

// TestTestSanitizeKeepsThePackageArgument checks the switch form: a bare
// --sanitize never takes the next argument, so `oak test --sanitize dir`
// tests dir, and a list selects the runtimes.
func TestTestSanitizeKeepsThePackageArgument(t *testing.T) {
	sanitizersRun(t, "address,undefined")
	dir := t.TempDir()
	files := map[string]string{
		"oak.mod":  "module example.com/sanprobe\noak 0.1.0\n",
		"main.oak": "package main\n\n" + strings.Replace(overClaimProgram, "peek_past(u32(8), u32(6))", "peek_past(u32(4), u32(1))", 1),
		"main_test.oak": `package main

import(testing)

TestInBounds: (): () {
  test_check(peek_past(u32(4), u32(3)) != u8(1) || true, u32(1))
}

TestClaimsTooMuch: (): () {
  test_check(peek_past(u32(8), u32(6)) != u8(1) || true, u32(2))
}
`,
	}
	for name, body := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	for _, args := range [][]string{{"test", "--sanitize", dir}, {"test", "--sanitize=address", dir}} {
		code, log := oak(t, args...)
		if code != 1 || !strings.Contains(log, "FAIL") || !strings.Contains(log, "TestClaimsTooMuch") || !strings.Contains(log, "PASS") || !strings.Contains(log, "Sanitizer") {
			t.Errorf("oak %s: exit %d, want TestClaimsTooMuch reported and TestInBounds passing\n%s", strings.Join(args, " "), code, log)
		}
		if failing := slices.ContainsFunc(strings.Split(log, "\n"), func(line string) bool {
			return strings.HasPrefix(line, "FAIL") && strings.Contains(line, "TestInBounds")
		}); failing {
			t.Errorf("oak %s: the in-bounds test failed\n%s", strings.Join(args, " "), log)
		}
	}
}

// TestSanitizeElisionAudit checks that Oak's own sanitizer is not held to
// the runtime sanitizers' refusals: it is compiled in, so --emit-c writes
// the audited C and native bodies keep their guards.
func TestSanitizeElisionAudit(t *testing.T) {
	file := writeProgram(t, "proven.oak", `sum: (v: []u32): u32 {
  total: u32 = 0
  i: u32 = 0
  while i < len(v) {
    total = total + v[i]
    i = i + u32(1)
  }
  total
}

main: (): i32 {
  data: [4]u32 = [4]u32{ 1, 2, 3, 4 }
  sum(view(&data)) == u32(10) ? 42 | 1
}
`)
	out := filepath.Join(t.TempDir(), "audited.c")
	if code, log := oak(t, "build", "--sanitize=elision", "--emit-c", "-o", out, file); code != 0 {
		t.Fatalf("oak build --sanitize=elision --emit-c: exit %d\n%s", code, log)
	}
	audited, err := os.ReadFile(out)
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(string(audited), "( v ).base[ i ]") || !strings.Contains(string(audited), "oak_view_index_u32( v, (u64)( i ) )") {
		t.Fatalf("the audited C elides the proven read:\n%s", audited)
	}
	if code, log := oak(t, "build", "--sanitize=elision", "--native", "-o", filepath.Join(t.TempDir(), "proven"), file); code != 0 || strings.Contains(log, "elided under the checker's own facts") {
		t.Fatalf("oak build --sanitize=elision --native: exit %d, want 0 and no elided guard\n%s", code, log)
	}
	if code, log := oak(t, "run", "--sanitize=elision", file); code != 42 {
		t.Fatalf("oak run --sanitize=elision: exit %d, want 42\n%s", code, log)
	}
}
