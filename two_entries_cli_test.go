//go:build darwin || linux

package main

import (
	"bytes"
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/SCKelemen/oak/internal/ice"
)

// The command has two ways in (main.go). A process that was started with
// SIGINT at its default enters through the command-line library's entry
// point, which notes SIGINT and SIGTERM. A process that was started
// ignoring SIGINT does not, since a signal that is noted is no longer
// ignored (docs/spec/115-tooling.md section 1, "A signal the command was
// started ignoring"): it runs the application itself and does around it
// what that entry point does.
//
// The two are held to each other here with no signal sent. For the
// library's own commands, a usage error, an unknown command, a command
// that succeeds, one that fails with each exit status of `oak help
// exit-codes` that is not a signal's, one that panics, and one that
// writes to both streams, the two processes end with the same status and
// have written the same bytes.

// entered runs `oak args...` to its end in a process that was started
// ignoring SIGINT, or with it at its default, and returns its exit status
// and what it wrote to standard output and to standard error.
func entered(t *testing.T, ignoring bool, tmp, input string, env []string, args ...string) (int, string, string) {
	t.Helper()
	executable, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), startLimit)
	defer cancel()
	cmd := exec.CommandContext(ctx, executable, args...)
	cmd.Env = append(append(os.Environ(),
		"TMPDIR="+tmp, "TMP="+tmp, "TEMP="+tmp, "OAKCACHE=off", "OAKPROOFCACHE=off",
		// "0" and not the empty string: the test binary turns the Go
		// stack of an internal error on when it is not told otherwise.
		ice.BacktraceEnv+"=0",
		standsInEnv+"=1", startSignalsEnv+"="+startedWith(syscall.SIGINT, ignoring)), env...)
	cmd.Stdin = strings.NewReader(input)
	var stdout, stderr bytes.Buffer
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	status := 0
	if err := cmd.Run(); err != nil {
		var exit *exec.ExitError
		if !errors.As(err, &exit) || exit.ExitCode() < 0 {
			t.Fatalf("oak %s: %v\n%s", strings.Join(args, " "), err, stderr.String())
		}
		status = exit.ExitCode()
	}
	return status, stdout.String(), stderr.String()
}

// reportingProgram is what the C compiler of a row leaves as its output:
// a program that says, on both streams, whether it was started ignoring
// SIGINT, and exits with a status of its own. A shell does not set a
// trap for a signal it was started ignoring, so the interrupt the program
// sends itself is caught where it was started with the default, and
// ignored where it was not.
const reportingCompiler = `#!/bin/sh
# A C compiler of a test (two_entries_cli_test.go).
out=
while [ $# -gt 0 ]; do
  if [ "$1" = "-o" ]; then out=$2; fi
  shift
done
[ -n "$out" ] || exit 0
cat > "$out" <<'PROGRAM'
#!/bin/sh
trap 'echo "the program caught the interrupt it sent itself"' INT
kill -INT $$
echo "the program has gone on"
echo "and this is its standard error" >&2
exit 3
PROGRAM
chmod 700 "$out"
`

func TestTheTwoWaysIntoTheCommandAgree(t *testing.T) {
	const program = "main: (): i32 = {\n  k: i32 = 40\n  k + 2\n}\n"
	root := writeTree(t, map[string]string{
		"good/oak.mod":      "module example.com/app\n",
		"good/main.oak":     "package main\n\n" + program,
		"one/main.oak":      program,
		"broken/main.oak":   "main: (): i32 = {\n  k: i32 = true\n  k\n}\n",
		"laws/true.oak":     "low_bit: (x: u8): u8 = x & u8(1)\n\nlow_bit_small: theorem (x: u8) { low_bit(x) <= u8(1) }\n",
		"laws/false.oak":    "all_small: theorem (x: u8) { x < u8(200) }\n",
		"untidy/untidy.oak": "main: (): i32 = 42   \n\n\n",
		"unread/main.oak":   "main: (): i32 = {\n  \"\n",
		"api/same.json":     "{\n  \"module\": \"example.com/app\",\n  \"version\": \"0.0.0\",\n  \"packages\": {\n    \"example.com/app\": {\n      \"package\": \"example.com/app\",\n      \"version\": \"0.0.0\",\n      \"exports\": {}\n    }\n  }\n}\n",
		"scratch/.keep":     "",
	})
	if err := os.Remove(filepath.Join(root, "scratch", ".keep")); err != nil {
		t.Fatal(err)
	}
	path := func(name string) string { return filepath.Join(root, filepath.FromSlash(name)) }
	compiler := writeScript(t, "cc", reportingCompiler)
	for _, sample := range []struct {
		name   string
		args   []string
		input  string
		env    []string
		status int
		// differs is set for the one sample whose output says what the
		// process was started with.
		differs bool
	}{
		// The command-line library's own commands.
		{name: "help", args: []string{"help"}},
		{name: "help for a command", args: []string{"help", "build"}},
		{name: "a help topic", args: []string{"help", "exit-codes"}},
		{name: "version", args: []string{"version"}},
		{name: "the version flag", args: []string{"--version"}},
		{name: "a completion script", args: []string{"autocomplete", "zsh"}},
		// What the library refuses before a command runs.
		{name: "an unknown command", args: []string{"frobnicate"}, status: 2},
		{name: "an unknown flag", args: []string{"vet", "--no-such-flag"}, status: 2},
		{name: "a missing argument", args: []string{"mod", "why"}, status: 2},
		{name: "a bad flag value", args: []string{"build", "--opt", "9", path("one/main.oak")}, status: 2},
		{name: "a flag of the old spelling", args: []string{"build", "-target", "linux/arm64"}, status: 2},
		// A command that succeeds, and commands that fail with 1 and 2.
		{name: "a check that passes", args: []string{"vet", path("good")}},
		{name: "the single-file mode", args: []string{path("one/main.oak")}},
		{name: "a variable of the environment", args: []string{"env", "OAKCACHE"}},
		{name: "a check that fails", args: []string{"vet", path("broken/main.oak")}, status: 1},
		{name: "a file oak fmt would change", args: []string{"fmt", "-l", path("untidy/untidy.oak")}},
		{name: "a file oak fmt leaves alone", args: []string{"fmt", path("unread/main.oak")}, status: 1},
		{name: "a usage error of the command's own", args: []string{"clean"}, status: 2},
		{name: "a decided theorem", args: []string{"prove", "--solver", "go", path("laws/true.oak")}},
		{name: "a refuted theorem", args: []string{"prove", "--solver", "go", path("laws/false.oak")}, status: 1},
		{name: "a package that does not compile", args: []string{"prove", "--solver", "go", path("broken/main.oak")}, status: 2},
		// The session: with no argument, and one that reads an input that
		// fails.
		{name: "a session without input", args: nil},
		{name: "a session whose input fails", args: []string{"repl"}, input: "no_such_name\n", status: 1},
		// The language server with no client.
		{name: "the language server without a client", args: []string{"lsp"}},
		// Both streams.
		{name: "both streams", args: []string{"mod", "bump", path("api/same.json"), path("good")}, status: 1},
		// A panic in a command, which is an internal error.
		{name: "an internal error", args: []string{"vet", path("good")}, env: []string{injectPanicEnv + "=" + ice.TypeCheck.String()}, status: 70},
		// The status of the program `oak run` ran, with what the program
		// wrote. The program says what it was started with, and so do
		// the two processes that started it.
		{name: "the program of oak run", args: []string{"run", path("one/main.oak")}, env: []string{"OAK_CC=" + compiler}, status: 3, differs: true},
	} {
		t.Run(sample.name, func(t *testing.T) {
			t.Parallel()
			type outcome struct {
				status         int
				stdout, stderr string
			}
			var got [2]outcome
			for i, ignoring := range []bool{false, true} {
				tmp := t.TempDir()
				status, stdout, stderr := entered(t, ignoring, tmp, sample.input, sample.env, sample.args...)
				// A path of the command's own temporary directory is
				// the one thing that is another in the second process.
				stdout, stderr = strings.ReplaceAll(stdout, tmp, "$TMPDIR"), strings.ReplaceAll(stderr, tmp, "$TMPDIR")
				got[i] = outcome{status, stdout, stderr}
				if status != sample.status {
					t.Errorf("started ignoring SIGINT: %v: exit status %d, want %d\nstandard output:\n%s\nstandard error:\n%s", ignoring, status, sample.status, stdout, stderr)
				}
			}
			if sample.differs {
				for i, want := range []string{"the program caught the interrupt it sent itself\nthe program has gone on\n", "the program has gone on\n"} {
					if got[i].stdout != want || got[i].stderr != "and this is its standard error\n" {
						t.Errorf("started ignoring SIGINT: %v: standard output %q, want %q; standard error %q", i == 1, got[i].stdout, want, got[i].stderr)
					}
				}
				return
			}
			if got[0] != got[1] {
				t.Errorf("the process that was started ignoring SIGINT and the one that was not differ.\nwith the default: exit status %d\nstandard output:\n%s\nstandard error:\n%s\nstarted ignoring it: exit status %d\nstandard output:\n%s\nstandard error:\n%s",
					got[0].status, got[0].stdout, got[0].stderr, got[1].status, got[1].stdout, got[1].stderr)
			}
			if got[0].stdout == "" && got[0].stderr == "" && sample.name != "the language server without a client" {
				t.Errorf("the sample wrote nothing, so it holds nothing of what the entry reports")
			}
		})
	}
	// The limit of `oak prove` ends the process through the supervisor,
	// whichever way it came in. The solver is one that has no answer
	// while the limit runs, so the limit is what ends the command,
	// wherever it finds it.
	t.Run("a time limit", func(t *testing.T) {
		t.Parallel()
		solver := new(besideSolverCache)
		t.Cleanup(solver.remove)
		solver.build(t)
		for _, ignoring := range []bool{false, true} {
			env := append([]string{newBeside(t).env()}, solver.env...)
			status, _, stderr := entered(t, ignoring, t.TempDir(), "", env, "prove", "--solver", "self", "--timeout", (2 * time.Second).String(), solver.laws)
			if status != proveTimeoutStatus {
				t.Errorf("started ignoring SIGINT: %v: exit status %d, want %d\n%s", ignoring, status, proveTimeoutStatus, stderr)
			}
		}
	})
}
