// Package replcmd implements `oak repl`, the interactive session, which is
// also what `oak` runs with no arguments.
package replcmd

import (
	"fmt"
	"io"
	"os/user"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/repl"
)

// NewCommand returns `oak repl`.
func NewCommand() *clix.Command {
	cmd := clix.NewCommand("repl")
	cmd.Short = "start the interactive session"
	cmd.Usage = "oak repl"
	cmd.Run = func(ctx *clix.Context) error {
		return Start(ctx.App.In, ctx.App.Out)
	}
	return cmd
}

// Start greets the user and runs the session on in and out until it ends.
func Start(in io.Reader, out io.Writer) error {
	usr, err := user.Current()
	if err != nil {
		return err
	}
	fmt.Fprintf(out, "Hello %s, welcome to Oak 🌳\n", usr.Username)
	fmt.Fprintf(out, "Type Oak code or 'exit' to quit\n")
	repl.Start(in, out)
	return nil
}
