package main

import (
	"context"
	"os"

	"github.com/SCKelemen/oak/internal/cliapp"
)

func main() {
	app := newApp()
	// A single-dash long flag (-target) is refused with the spelling to use
	// before clix reads it as a cluster of short flags (cliapp.RetiredFlag).
	if err := cliapp.RetiredFlag(app.Root, os.Args[1:]); err != nil {
		os.Exit(cliapp.Exit(app.Err, err))
	}
	app.Main(context.Background())
}
