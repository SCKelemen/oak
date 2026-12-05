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
	cmd.Usage = "oak lsp [--stdio]"
	// Language clients name the transport on the command line:
	// vscode-languageclient appends --stdio for a stdio server, and some
	// clients pass --clientProcessId. Stdio is the only transport, so both
	// are accepted and change nothing; rejecting them kept the VS Code
	// extension from starting the server.
	var stdio bool
	var clientProcessID string
	cmd.Flags.BoolVar(clix.BoolVarOptions{FlagOptions: clix.FlagOptions{Name: "stdio", Usage: "serve over stdin and stdout (the only transport; accepted for language clients)"}, Value: &stdio})
	cmd.Flags.StringVar(clix.StringVarOptions{FlagOptions: clix.FlagOptions{Name: "clientProcessId", Usage: "<pid> the editor's process id (accepted for language clients; unused)"}, Value: &clientProcessID})
	cmd.Run = func(ctx *clix.Context) error {
		if err := server.ServeStdio(); err != nil {
			return fmt.Errorf("oak lsp: %w", err)
		}
		return nil
	}
	return cmd
}
