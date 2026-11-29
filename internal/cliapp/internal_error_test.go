package cliapp

import (
	"bytes"
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"testing"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/internal/ice"
)

// handlerFailure panics from a function whose name the tests look for in a
// stack.
//
//go:noinline
func handlerFailure(value any) {
	panic(value)
}

// testApp is a command line with handlers that fail in the ways the
// boundary has to tell apart. scratch is a directory the panicking handler
// creates and removes with a deferred call, as the commands do.
func testApp(scratch string, opts ...clix.AppOption) *clix.App {
	root := clix.NewCommand("oak")
	root.Run = func(ctx *clix.Context) error {
		handlerFailure("root handler")
		return nil
	}
	add := func(parent *clix.Command, name string, run clix.Handler) *clix.Command {
		cmd := clix.NewCommand(name)
		cmd.Run = run
		parent.AddCommand(cmd)
		return cmd
	}
	add(root, "ok", func(ctx *clix.Context) error { return nil })
	add(root, "fails", func(ctx *clix.Context) error { return Status(1) })
	add(root, "usage", func(ctx *clix.Context) error { return clix.UsageErrorf("bad argument") })
	add(root, "check", func(ctx *clix.Context) error {
		if err := os.Mkdir(scratch, 0o700); err != nil {
			return err
		}
		defer os.RemoveAll(scratch)
		ice.Enter(ice.TypeCheck)
		handlerFailure(errors.New("checker invariant\nwith a second line"))
		return nil
	})
	add(root, "workers", func(ctx *clix.Context) error {
		ice.Enter(ice.Prove)
		var relay ice.Relay
		var wait sync.WaitGroup
		wait.Add(1)
		go func() {
			defer wait.Done()
			defer relay.Catch(nil)
			handlerFailure("worker invariant")
		}()
		wait.Wait()
		relay.Rethrow()
		return nil
	})
	group := clix.NewCommand("group")
	root.AddCommand(group)
	add(group, "sub", func(ctx *clix.Context) error {
		handlerFailure("subcommand handler")
		return nil
	})
	return New(root, opts...)
}

// runApp runs args and returns the exit status App.Main would end the
// process with, and what was written to standard output and standard
// error.
func runApp(t *testing.T, scratch string, args ...string) (int, string, string) {
	t.Helper()
	var stdout, stderr bytes.Buffer
	app := testApp(scratch, clix.WithAppOut(&stdout), clix.WithAppErr(&stderr), clix.WithAppVersion("9.8.7"))
	code := Exit(&stderr, app.Run(context.Background(), args))
	return code, stdout.String(), stderr.String()
}

// A panic in a handler is one OAK-I0001 line and the internal-error
// status: no Go stack, the handler's deferred cleanup done, and the phase
// back where it was (docs/spec/15-diagnostics.md §13.1).
func TestHandlerPanicIsAnInternalError(t *testing.T) {
	t.Setenv(ice.BacktraceEnv, "")
	if InternalError != 70 {
		t.Fatalf("InternalError = %d; the status is documented as 70 (docs/spec/115-tooling.md section 1, oak help exit-codes)", InternalError)
	}
	outer := ice.Enter(ice.Lower)
	defer ice.Resume(outer)
	scratch := filepath.Join(t.TempDir(), "scratch")
	for _, c := range []struct {
		args []string
		want string
	}{
		{[]string{"check"}, "error[OAK-I0001]: internal compiler error in type checking: checker invariant with a second line (oak 9.8.7, "},
		{[]string{"workers"}, "error[OAK-I0001]: internal compiler error in theorem proving: worker invariant (oak 9.8.7, "},
		{[]string{"group", "sub"}, "error[OAK-I0001]: internal compiler error in the command driver: subcommand handler (oak 9.8.7, "},
		{[]string{}, "error[OAK-I0001]: internal compiler error in the command driver: root handler (oak 9.8.7, "},
	} {
		code, stdout, stderr := runApp(t, scratch, c.args...)
		if code != InternalError {
			t.Errorf("oak %s: exit %d, want %d", strings.Join(c.args, " "), code, InternalError)
		}
		if stdout != "" {
			t.Errorf("oak %s: standard output %q", strings.Join(c.args, " "), stdout)
		}
		if !strings.HasPrefix(stderr, c.want) || strings.Count(stderr, "\n") != 1 || !strings.HasSuffix(stderr, "(OAK_BACKTRACE=1 prints the Go stack)\n") {
			t.Errorf("oak %s: want one line starting %q, got:\n%s", strings.Join(c.args, " "), c.want, stderr)
		}
		if !strings.Contains(stderr, "please report it at "+ice.ReportURL) {
			t.Errorf("oak %s: the line does not ask for a report:\n%s", strings.Join(c.args, " "), stderr)
		}
		if strings.Contains(stderr, "goroutine") || strings.Contains(stderr, "panic:") {
			t.Errorf("oak %s: a Go stack without %s:\n%s", strings.Join(c.args, " "), ice.BacktraceEnv, stderr)
		}
		if _, err := os.Stat(scratch); !errors.Is(err, os.ErrNotExist) {
			t.Errorf("oak %s: the handler's scratch directory is still there (%v)", strings.Join(c.args, " "), err)
		}
		if ice.Current() != ice.Lower {
			t.Errorf("oak %s: the boundary left the phase at %v", strings.Join(c.args, " "), ice.Current())
		}
	}
}

// The boundary changes nothing for a handler that returns: success, a
// command's own status, and a usage error are what they were, and the
// phase a handler entered does not outlive it.
func TestHandlerWithoutPanic(t *testing.T) {
	outer := ice.Enter(ice.Lower)
	defer ice.Resume(outer)
	for _, c := range []struct {
		arg    string
		code   int
		stderr string
	}{
		{"ok", 0, ""},
		{"fails", 1, ""},
		{"usage", 2, "bad argument\n"},
		{"unknown", 2, "unexpected arguments: unknown\n"},
	} {
		code, _, stderr := runApp(t, filepath.Join(t.TempDir(), "scratch"), c.arg)
		if code != c.code || !strings.Contains(stderr, c.stderr) || strings.Contains(stderr, "OAK-I0001") {
			t.Errorf("oak %s: exit %d with %q, want %d with %q", c.arg, code, stderr, c.code, c.stderr)
		}
		if ice.Current() != ice.Lower {
			t.Errorf("oak %s: the phase is %v after the command", c.arg, ice.Current())
		}
	}
}

// OAK_BACKTRACE adds the Go stack after the line: the handler's own frames
// for a panic on its goroutine, the worker's for a panic handed over.
func TestHandlerPanicBacktraceOnRequest(t *testing.T) {
	t.Setenv(ice.BacktraceEnv, "1")
	scratch := filepath.Join(t.TempDir(), "scratch")
	for _, arg := range []string{"check", "workers"} {
		code, _, stderr := runApp(t, scratch, arg)
		line, stack, _ := strings.Cut(stderr, "\n")
		if code != InternalError || !strings.HasPrefix(line, "error[OAK-I0001]: internal compiler error in ") {
			t.Errorf("oak %s: exit %d, first line %q", arg, code, line)
		}
		if !strings.HasPrefix(stack, "\ngoroutine ") || !strings.Contains(stack, "cliapp.handlerFailure") {
			t.Errorf("oak %s: with %s=1 the stack of the panic must follow the line:\n%s", arg, ice.BacktraceEnv, stderr)
		}
	}
}

// Without the version extension the version is the build information's.
func TestInternalErrorVersionFallback(t *testing.T) {
	t.Setenv(ice.BacktraceEnv, "")
	var stderr bytes.Buffer
	app := testApp(filepath.Join(t.TempDir(), "scratch"), clix.WithAppErr(&stderr))
	if code := Exit(&stderr, app.Run(context.Background(), []string{"check"})); code != InternalError || !strings.Contains(stderr.String(), "(oak "+ice.Version()+", ") {
		t.Errorf("exit %d:\n%s", code, stderr.String())
	}
}

// exitOnPanicChild marks the process TestExitOnPanic starts.
const exitOnPanicChild = "OAK_CLIAPP_TEST_EXIT_ON_PANIC"

// A panic outside every handler ends the process with the same line and
// the same status. The test runs itself as the process that panics.
func TestExitOnPanic(t *testing.T) {
	if os.Getenv(exitOnPanicChild) != "" {
		defer ExitOnPanic(os.Stderr)
		handlerFailure("outside every handler")
		return
	}
	for _, backtrace := range []string{"", "1"} {
		child := exec.Command(os.Args[0], "-test.run=^TestExitOnPanic$")
		child.Env = append(os.Environ(), exitOnPanicChild+"=1", ice.BacktraceEnv+"="+backtrace)
		var stderr bytes.Buffer
		child.Stderr = &stderr
		err := child.Run()
		var exit *exec.ExitError
		if !errors.As(err, &exit) || exit.ExitCode() != InternalError {
			t.Fatalf("%s=%q: the process ended with %v, want exit status %d:\n%s", ice.BacktraceEnv, backtrace, err, InternalError, stderr.String())
		}
		line, stack, _ := strings.Cut(stderr.String(), "\n")
		if !strings.HasPrefix(line, "error[OAK-I0001]: internal compiler error in the command driver: outside every handler (oak "+ice.Version()+", ") {
			t.Errorf("%s=%q: first line %q", ice.BacktraceEnv, backtrace, line)
		}
		switch backtrace {
		case "":
			if stack != "" {
				t.Errorf("a Go stack without %s:\n%s", ice.BacktraceEnv, stderr.String())
			}
		default:
			if !strings.HasPrefix(stack, "\ngoroutine ") || !strings.Contains(stack, "cliapp.handlerFailure") {
				t.Errorf("with %s=1 the stack must follow the line:\n%s", ice.BacktraceEnv, stderr.String())
			}
		}
	}
}
