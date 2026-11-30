package server

import (
	"path/filepath"
	"strings"
	"testing"
)

// A program that begins `import(std)` has the bootstrap library spliced in,
// and the checks report on the library's own loops and guards. Thirty-one
// of those diagnostics named no file, so the server took them for the
// document's, the only file of its directory, and published them there at
// lines of the spliced text: line 4449 of a document of five lines. A
// diagnostic inside the library names the library's file now
// (docs/spec/15-diagnostics.md section 10), and the document has none.
func TestLibraryDiagnosticsAreNotPublishedInTheDocument(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/app\n")
	mainPath := filepath.Join(root, "main.oak")
	source := "import(std)\n\nf: (): i32 = 1\n\nmain: (): i32 = f()\n"
	writeFile(t, mainPath, source)
	uri := fileURI(mainPath)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source}})

	lines := strings.Count(source, "\n")
	diags := c.awaitDiagnostics(uri)
	outside := 0
	for _, d := range diags {
		start, _ := d["range"].(map[string]interface{})["start"].(map[string]interface{})
		if line, _ := start["line"].(float64); int(line) >= lines {
			if outside == 0 {
				t.Errorf("a diagnostic is published at line %d of a document of %d lines: %v %v", int(line)+1, lines, d["code"], d["message"])
			}
			outside++
		}
	}
	if outside != 0 {
		t.Errorf("%d diagnostics are published outside the document", outside)
	}
	if len(diags) != outside {
		t.Errorf("the program has nothing to report, and %d diagnostics are published inside it: %v", len(diags)-outside, diags)
	}
}
