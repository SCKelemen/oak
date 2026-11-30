package main

import (
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/SCKelemen/oak/repl"
)

// replSession runs `oak repl` as a process of its own, outside any module,
// with input on its standard input, and returns the lines of its standard
// output, its standard error and its exit status.
func replSession(t *testing.T, input string) (stdout []string, stderr string, status int) {
	t.Helper()
	t.Chdir(t.TempDir())
	command := startOak(t, t.TempDir(), nil, "repl")
	go func() {
		_, _ = io.WriteString(command.stdin, input)
		_ = command.stdin.Close()
	}()
	// The lines are read as they come, so that the session never waits for
	// room in the pipe.
	for line := range command.lines {
		stdout = append(stdout, line)
	}
	// Standard error is whole once the command has been waited for.
	status = command.status()
	return stdout, command.stderr.String(), status
}

// TestREPLThroughAPipe drives `oak repl` through a pipe over what was left
// of the review's findings on the session (cli-dx finding 7 and
// compiler-pipeline F6; docs/spec/115-tooling.md section 1, "The
// session"). A generic function is called on its instance; an unsigned
// 64-bit value is unsigned, inside a value too; a line that does not parse
// is one error on standard error and the next line is a new input; a
// string literal keeps its bytes; a 200 KB line is read once; and the
// session exits 1 because an input failed.
func TestREPLThroughAPipe(t *testing.T) {
	long := strings.Repeat("a", 200_000)
	stdout, stderr, status := replSession(t, strings.Join([]string{
		"plus[T]: (a: T, b: T): T { a + b }",
		"plus[u8](u8(255), u8(1))",
		"import(std)",
		"option_or[u8](.None, u8(9))",
		"w: u64 = 0",
		"w - 1",
		"[2]u64{18446744073709551615, 1}",
		"1 +* 2",
		`"héllo 木"`,
		`len("` + long + `")`,
		"undefined_thing",
		"40 + 2",
	}, "\n")+"\n")
	const prompt = "🌳> "
	// After the two lines of the greeting, each line is the answer to an
	// input behind its prompt. An input without an answer on standard
	// output leaves its prompt in front of the next one.
	want := []string{
		prompt + ": fn(T, T) -> T",
		prompt + "0",
		prompt + prompt + "9",
		prompt + ": u64",
		prompt + "18446744073709551615",
		prompt + "[18446744073709551615, 1]",
		prompt + prompt + "héllo 木",
		prompt + "200000",
		prompt + prompt + "42",
		prompt,
		"Goodbye!",
	}
	if len(stdout) < 2 || strings.Join(stdout[2:], "\n") != strings.Join(want, "\n") {
		t.Errorf("standard output:\n%s\nwant, after the greeting:\n%s", strings.Join(stdout, "\n"), strings.Join(want, "\n"))
	}
	if n := strings.Count(stderr, "syntax failed:"); n != 1 || !strings.Contains(stderr, "error[OAK-P1002]: 1:4: ") {
		t.Errorf("want the syntax error once on standard error, at 1:4, got %d:\n%s", n, stderr)
	}
	if !strings.Contains(stderr, "undefined variable: undefined_thing") || strings.Contains(stderr, "identifier not found") {
		t.Errorf("standard error:\n%s", stderr)
	}
	if status != 1 {
		t.Errorf("exit status %d, want 1: an input failed", status)
	}

	// A session without an error exits 0 and writes nothing to standard
	// error.
	if _, stderr, status := replSession(t, "40 + 2\n:exit\n"); status != 0 || stderr != "" {
		t.Errorf("a session without an error: exit status %d, standard error:\n%s", status, stderr)
	}
}

// A session that reads a pipe ends on a signal as the other commands do,
// whatever it is evaluating: the loop of `spin` has no end. The review's
// session ignored the first interrupt.
func TestREPLEndsOnASignalWhenItReadsAPipe(t *testing.T) {
	for _, c := range interruptions {
		t.Run(c.sig.String(), func(t *testing.T) {
			t.Chdir(t.TempDir())
			command := startOak(t, t.TempDir(), nil, "repl")
			if _, err := io.WriteString(command.stdin, "spin: (): i32 { i: u32 = 0\n  while i < 10 { i = 0 }\n  0 }\nspin()\n"); err != nil {
				t.Fatal(err)
			}
			// The declaration is answered, and then the call is read.
			command.awaitLine("🌳>   >   > : fn() -> i32")
			time.Sleep(200 * time.Millisecond)
			sent := command.signal(c.sig)
			if status := command.status(); status != c.status {
				t.Errorf("exit status %d, want %d; standard error:\n%s", status, c.status, command.stderr.String())
			}
			if took := time.Since(sent); took > 5*time.Second {
				t.Errorf("the session ended %s after the signal", took)
			}
		})
	}
	// SIGHUP too, at an idle prompt.
	t.Chdir(t.TempDir())
	command := startOak(t, t.TempDir(), nil, "repl")
	if _, err := io.WriteString(command.stdin, "40 + 2\n"); err != nil {
		t.Fatal(err)
	}
	command.awaitLine("🌳> 42")
	command.signal(syscall.SIGHUP)
	if status := command.status(); status != 129 {
		t.Errorf("SIGHUP: exit status %d, want 129", status)
	}
}

// TestREPLAgreesWithTheBuiltProgram asks a session and a built program the
// same questions. The session evaluates each expression, and what it prints
// is written into a program as the value the same expression must have:
// `oak run` exits 0 only if the compiled program computes every one of
// them. The expressions are the ones the review found printed or computed
// differently (cli-dx finding 7, compiler-pipeline F6), with their
// neighbors: unsigned 64-bit values above the signed range, wraps at every
// width, the machine-sized integers, an element of an array, a field of a
// record and a call of a generic function.
func TestREPLAgreesWithTheBuiltProgram(t *testing.T) {
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("no C compiler on PATH")
	}
	declarations := []string{
		"Pair: type = struct { low: u8, high: u64 }",
		"w: u64 = 0",
		"top: u64 = 18446744073709551615",
		"zero: uint = 0",
		"least: i64 = -9223372036854775807",
		"xs: [2]u64 = [2]u64{18446744073709551615, 1}",
		"pair: Pair = Pair { low: 255, high: 18446744073709551615 }",
		"plus[T]: (a: T, b: T): T { a + b }",
	}
	cases := []struct{ typ, expression string }{
		{"u64", "w - 1"},
		{"u64", "top + 1"},
		{"u64", "top * 2"},
		{"u64", "top / 3"},
		{"u64", "top % 10"},
		{"u64", "top >> 63"},
		{"Bool", "top > u64(1)"},
		{"u32", "u32(0) - u32(1)"},
		{"u16", "u16(65535) + u16(1)"},
		{"u8", "u8(200) + u8(100)"},
		{"i8", "i8(-128) - i8(1)"},
		{"i32", "i32(2147483647) + i32(1)"},
		{"i64", "least + 1"},
		{"i64", "(least - 1) - 1"},
		{"i64", "(least - 1) / -1 + 1"},
		{"uint", "zero - 1"},
		{"u64", "xs[0]"},
		{"u64", "pair.high"},
		{"u8", "pair.low"},
		{"u8", "plus[u8](u8(255), u8(1))"},
		{"u64", "plus[u64](top, u64(2))"},
	}
	session := repl.NewSession(t.TempDir())
	for _, declaration := range declarations {
		if _, err := session.Submit(declaration); err != nil {
			t.Fatalf("%s: %v", declaration, err)
		}
	}
	var body strings.Builder
	for i, c := range cases {
		outcome, err := session.Submit(c.expression)
		if err != nil {
			t.Fatalf("%s: %v", c.expression, err)
		}
		fmt.Fprintf(&body, "  expected_%d: %s = %s\n  assert_eq(%s, expected_%d)\n", i, c.typ, outcome.Text, c.expression, i)
	}
	program := strings.Join(declarations, "\n") + "\nmain: (): i32 {\n" + body.String() + "  0\n}\n"
	file := filepath.Join(t.TempDir(), "agree.oak")
	if err := os.WriteFile(file, []byte(program), 0o644); err != nil {
		t.Fatal(err)
	}
	if status, log := oak(t, "run", file); status != 0 {
		t.Errorf("the built program disagrees with the session: exit status %d\n%s\n%s", status, log, program)
	}
}
