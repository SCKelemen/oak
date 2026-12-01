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
	// A client that leaves in order: the server answers an exit that no
	// shutdown came before with status 1, as the protocol says it must
	// (Language Server Protocol 3.17, "Exit Notification"), and this test
	// is about the flags, not about a client that goes away mid-session.
	// https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/#exit
	for _, message := range []string{
		`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"processId":null,"rootUri":null,"capabilities":{}}}`,
		`{"jsonrpc":"2.0","method":"initialized","params":{}}`,
		`{"jsonrpc":"2.0","id":2,"method":"shutdown"}`,
		`{"jsonrpc":"2.0","method":"exit"}`,
	} {
		fmt.Fprintf(writer, "Content-Length: %d\r\n\r\n%s", len(message), message)
	}
	writer.Close()
	if code, out := oak(t, "lsp", "--stdio", "--clientProcessId=1"); code != 0 {
		t.Fatalf("oak lsp --stdio --clientProcessId=1: exit %d\n%s", code, out)
	}
}
