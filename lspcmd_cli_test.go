package main

import (
	"fmt"
	"os"
	"testing"
)

// TestLspAcceptsLanguageClientFlags checks `oak lsp --stdio`: the VS Code
// extension's language client appends --stdio for a stdio server (and some
// clients pass --clientProcessId), and rejecting the flag kept the editor
// from starting the server at all.
func TestLspAcceptsLanguageClientFlags(t *testing.T) {
	reader, writer, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	saved := os.Stdin
	os.Stdin = reader
	t.Cleanup(func() { os.Stdin = saved })
	exit := `{"jsonrpc":"2.0","method":"exit"}`
	fmt.Fprintf(writer, "Content-Length: %d\r\n\r\n%s", len(exit), exit)
	writer.Close()
	if code, out := oak(t, "lsp", "--stdio", "--clientProcessId=1"); code != 0 {
		t.Fatalf("oak lsp --stdio --clientProcessId=1: exit %d\n%s", code, out)
	}
}
