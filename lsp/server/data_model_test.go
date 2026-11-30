package server

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
)

// The server reports what `oak build` reports: its analysis runs under the
// host target's data model (docs/spec/90-backend.md §2a), so the first value
// past `int` draws its range error (OAK-T1501) in the editor as it does in
// the build. The analysis used a 64-bit `int` and published nothing for it.
func TestServerChecksIntAtTheBuildWidth(t *testing.T) {
	intBits, _ := target.Host().DataModel()
	last := uint64(1)<<(intBits-1) - 1
	source := func(value uint64) string {
		return fmt.Sprintf("package main\n\nmain: (): i32 = {\n  x: int = %d\n  0\n}\n", value)
	}
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/app\n")
	path := filepath.Join(root, "main.oak")
	writeFile(t, path, source(last))
	uri := fileURI(path)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source(last)}})
	if diags := c.awaitDiagnostics(uri); len(diags) != 0 {
		t.Fatalf("the largest %d-bit int must draw no diagnostic: %v", intBits, diags)
	}
	c.notify("textDocument/didChange", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "version": 2}, "contentChanges": []map[string]interface{}{{"text": source(last + 1)}}})
	diags := c.awaitDiagnostics(uri)
	if len(diags) != 1 {
		t.Fatalf("%d does not fit a %d-bit int; published %v", last+1, intBits, diags)
	}
	if diags[0]["severity"].(float64) != 1 || !strings.Contains(fmt.Sprint(diags[0]["message"]), "does not fit in type int") {
		t.Fatalf("diagnostic = %v, want the literal's range error", diags[0])
	}
}
