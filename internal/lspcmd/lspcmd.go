// Package lspcmd implements `oak lsp`: the language server over stdio
// (docs/spec/115-tooling.md section 4), which editors start.
package lspcmd

import (
	"fmt"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/lsp/server"
)

// NewCommand returns `oak lsp`.
func NewCommand() *clix.Command {
	cmd := clix.NewCommand("lsp")
	cmd.Short = "run the language server over stdio (editors start this)"
	cmd.Usage = "oak lsp"
	cmd.Run = func(ctx *clix.Context) error {
		if err := server.ServeStdio(); err != nil {
			return fmt.Errorf("oak lsp: %w", err)
		}
		return nil
	}
	return cmd
}
