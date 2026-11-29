package main

import (
	"context"
	"os"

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
	app.Main(context.Background())
}
