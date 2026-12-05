package main

import (
	"context"
	"os"
	"os/signal"
	"syscall"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/internal/childproc"
	"github.com/SCKelemen/oak/internal/cliapp"
)

func main() {
	// The last resort of the internal-error path
	// (docs/spec/15-diagnostics.md §13.1). Every command handler has its
	// own boundary (cliapp.New); a panic outside one ends here, with the
	// same line and the same exit status.
	defer cliapp.ExitOnPanic(os.Stderr)
	app := newApp()
	// A single-dash long flag (-target) is refused with the spelling to use
	// before clix reads it as a cluster of short flags (cliapp.RetiredFlag).
	if err := cliapp.RetiredFlag(app.Root, os.Args[1:]); err != nil {
		os.Exit(cliapp.Exit(app.Err, err))
	}
	// A SIGINT the process was started ignoring stays ignored
	// (docs/spec/115-tooling.md section 1, "A signal the command was
	// started ignoring"), and clix's entry point would note it.
	if childproc.StartedIgnoring(os.Interrupt) {
		os.Exit(runIgnoringInterrupt(app, os.Args[1:]))
	}
	app.Main(context.Background())
}

// runIgnoringInterrupt runs the application for a process that was
// started ignoring SIGINT, as a shell without job control starts a command
// of the background, and returns the exit status.
//
// clix's App.Main notes SIGINT and SIGTERM before it runs a command. A
// signal that is noted is no longer ignored: the handler the runtime
// installs for it takes the signal the process was to ignore, App.Main
// cancels the command's context on it, and the status is 130 once the
// command has returned. So such a process does not enter through App.Main.
// It runs the application as App.Main does with SIGINT left alone: SIGTERM
// cancels the context the commands are given, and is the exit status, 143,
// once the command has returned; a second SIGTERM has its default effect;
// an error is reported as App.Main reports it (cliapp.Exit).
func runIgnoringInterrupt(app *clix.App, args []string) int {
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	signals := make(chan os.Signal, 1)
	signal.Notify(signals, syscall.SIGTERM)
	defer signal.Stop(signals)
	done, terminated := make(chan struct{}), make(chan bool, 1)
	go func() {
		select {
		case <-signals:
			signal.Stop(signals)
			cancel()
			terminated <- true
		case <-done:
			terminated <- false
		}
	}()
	err := app.Run(ctx, args)
	close(done)
	code := cliapp.Exit(app.Err, err)
	if <-terminated {
		code = 143
	}
	return code
}
