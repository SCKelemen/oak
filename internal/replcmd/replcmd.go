// Package replcmd implements `oak repl`, the interactive session, which is
// also what `oak` runs with no arguments.
package replcmd

import (
	"fmt"
	"io"
	"os"
	"os/signal"
	"os/user"
	"syscall"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/internal/childproc"
	"github.com/SCKelemen/oak/internal/cliapp"
	"github.com/SCKelemen/oak/repl"
)

// NewCommand returns `oak repl`.
func NewCommand() *clix.Command {
	cmd := clix.NewCommand("repl")
	cmd.Short = "start the interactive session"
	cmd.Usage = "oak repl"
	cmd.Run = func(ctx *clix.Context) error {
		return Start(ctx.App.In, ctx.App.Out, ctx.App.Err)
	}
	return cmd
}

// Start greets the user and runs the session on in until it ends: values
// and prompts on out, errors on errOut. The error it returns carries the
// session's exit status (docs/spec/115-tooling.md section 1, "The
// session"): 1 for a session that was not interactive and had an input
// that failed.
func Start(in io.Reader, out, errOut io.Writer) error {
	// The greeting names the user when the system knows one.
	if usr, err := user.Current(); err == nil && usr.Username != "" {
		fmt.Fprintf(out, "Hello %s, welcome to Oak 🌳\n", usr.Username)
	} else {
		fmt.Fprintf(out, "Hello, welcome to Oak 🌳\n")
	}
	fmt.Fprintf(out, "Type Oak code, :help for the directives, :exit to leave\n")

	// The session acts on the signals itself (repl/interrupt.go). The
	// command-line library took the interrupt before any command ran, to
	// end the process with 130 once the command returns; in an interactive
	// session the interrupt key stops an evaluation and is not the end, so
	// the session takes the signal back.
	if repl.Interactive(in) {
		signal.Reset(os.Interrupt)
	}
	signals := make(chan os.Signal, 4)
	var handled []os.Signal
	for _, sig := range []os.Signal{os.Interrupt, syscall.SIGTERM, syscall.SIGHUP} {
		// A signal the command was started ignoring stays ignored (SIGINT
		// in the background of a shell, SIGHUP under nohup). What it was
		// started with is asked of the supervisor, which read it before
		// anything had noted a signal: os/signal reports a signal as
		// ignored only until then.
		if !childproc.StartedIgnoring(sig) {
			handled = append(handled, sig)
		}
	}
	if len(handled) != 0 {
		signal.Notify(signals, handled...)
		defer signal.Stop(signals)
	}
	// A signal that ends the session ends the process through
	// internal/childproc, which ends the program the session started
	// (Lean, for `:lean check`) before it exits.
	return cliapp.Status(repl.Run(repl.Options{In: in, Out: out, Err: errOut, Signals: signals, Exit: childproc.Exit}))
}
