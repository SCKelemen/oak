package server

import (
	"encoding/json"
	"fmt"
	"path/filepath"
	"runtime/debug"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/parser"
)

// The server reads what is being typed, at every change, and a document
// may nest as deep and hold as many mistakes as a file can be long. The
// parser's limits (docs/spec/10-syntax.md section 15) are what keeps the
// server alive: two megabytes of `[` in a buffer ended it with a Go stack
// overflow, which no recover catches, and with it every other document of
// the session.
//
// The test opens a document nested as deep as the parser accepts, changes
// it to one nested a hundred times deeper, to one of a hundred thousand
// mistakes, to one of two thousand guard clauses in a row and to one of a
// line of four thousand additions, which are flat and draw nothing, and
// back, and closes it. The server answers each change with the diagnostics
// of that text, and a request after them, on a stack of 64 MiB, one eighth
// of what a goroutine's stack can grow to.
func TestServerHoldsTheParsersLimits(t *testing.T) {
	const (
		limit     = parser.MaxNestingDepth
		clauses   = 2000
		additions = 4000
	)
	nested := func(parentheses int) string {
		return "package main\n\nmain: (): i32 = " + strings.Repeat("(", parentheses) + "0" + strings.Repeat(")", parentheses) + "\n"
	}
	atTheLimit := nested(limit - 2) // the function is level 1, its value level 2
	pastTheLimit := nested(100 * limit)
	mistakes := "package main\n\n" + strings.Repeat("}\n", 100000)
	var guards strings.Builder
	guards.WriteString("package main\n\npick: (x: u32): u32 {\n")
	for i := 0; i < clauses; i++ {
		fmt.Fprintf(&guards, "  x == u32(%d) ? { return u32(%d) }\n", i, i+1)
	}
	guards.WriteString("  u32(0)\n}\n\nmain: (): i32 = 0\n")

	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/app\n")
	path := filepath.Join(root, "main.oak")
	writeFile(t, path, atTheLimit)
	uri := fileURI(path)

	previous := debug.SetMaxStack(64 << 20)
	defer debug.SetMaxStack(previous)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	version := 1
	change := func(text string) []map[string]interface{} {
		version++
		c.notify("textDocument/didChange", map[string]interface{}{
			"textDocument":   map[string]interface{}{"uri": uri, "version": version},
			"contentChanges": []map[string]interface{}{{"text": text}},
		})
		return c.awaitDiagnostics(uri)
	}

	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": version, "text": atTheLimit}})
	if diags := c.awaitDiagnostics(uri); len(diags) != 0 {
		t.Fatalf("a document at the limit draws %d diagnostic(s): %v", len(diags), diags[0])
	}

	diags := change(pastTheLimit)
	if len(diags) != 1 || diags[0]["code"] != parser.CodeNestingLimit {
		t.Fatalf("a document past the limit: want %s alone, got %d diagnostic(s): %.300v", parser.CodeNestingLimit, len(diags), diags)
	}
	// The parenthesis that stands one level past the limit is as many as
	// the limit has levels: on line 3, after the 16 characters before the
	// first.
	var at struct {
		Start struct{ Line, Character int }
	}
	encoded, _ := json.Marshal(diags[0]["range"])
	if err := json.Unmarshal(encoded, &at); err != nil || at.Start.Line != 2 || at.Start.Character != 16+limit-1 {
		t.Errorf("the limit is reported at line %d, character %d, want line 2, character %d", at.Start.Line, at.Start.Character, 16+limit-1)
	}

	diags = change(mistakes)
	if len(diags) != parser.MaxSyntaxErrors {
		t.Fatalf("a document of 100000 mistakes: %d diagnostics, want %d", len(diags), parser.MaxSyntaxErrors)
	}
	note := fmt.Sprintf("note: %d syntax errors is the limit for one file", parser.MaxSyntaxErrors)
	for i, d := range diags {
		if last := i == len(diags)-1; strings.Contains(fmt.Sprint(d["message"]), note) != last {
			t.Errorf("diagnostic %d of %d: the note that the parser stopped belongs to the last one alone: %v", i+1, len(diags), d["message"])
		}
	}

	// What stands in a row is not nested, however much of it: statements
	// that follow one another, and the operators of a line.
	if diags := change(guards.String()); len(diags) != 0 {
		t.Fatalf("a document of %d guard clauses in a row draws %d diagnostic(s): %v", clauses, len(diags), diags[0])
	}
	if diags := change("package main\n\nmain: (): i32 = " + strings.Repeat("0 + ", additions) + "0\n"); len(diags) != 0 {
		t.Fatalf("a document of a line of %d additions draws %d diagnostic(s): %v", additions, len(diags), diags[0])
	}

	if diags := change(atTheLimit); len(diags) != 0 {
		t.Fatalf("back at the limit, the document draws %d diagnostic(s): %v", len(diags), diags[0])
	}
	// The server is still there for a request.
	if symbols := c.request("textDocument/documentSymbol", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri}}); !strings.Contains(string(symbols), "main") {
		t.Errorf("document symbols after the changes: %s", symbols)
	}
	c.notify("textDocument/didClose", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri}})
	if diags := c.awaitDiagnostics(uri); len(diags) != 0 {
		t.Errorf("closing the document leaves %d diagnostic(s)", len(diags))
	}
}
