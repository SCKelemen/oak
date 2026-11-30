package server

import (
	"path/filepath"
	"strings"
	"testing"
)

// A defect of a manifest is reported at its line of oak.mod
// (docs/spec/15-diagnostics.md section 10), a file that is seldom open.
// With only source files open it is published in the first of them, with
// its place in the manifest at the head of the message; with the manifest
// open it is at its line there, and in no source file.
func TestAManifestDiagnosticReachesTheEditor(t *testing.T) {
	files := map[string]string{
		"oak.mod":  "module example.com/app\noak 0.1.0\nmodule example.com/again\n",
		"main.oak": "package main\n\nmain: (): i32 = 0\n",
	}
	open := func(names ...string) map[string][]map[string]interface{} {
		t.Helper()
		root := t.TempDir()
		for name, text := range files {
			writeFile(t, filepath.Join(root, name), text)
		}
		c := startServer(t)
		c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
		c.notify("initialized", map[string]interface{}{})
		published := map[string][]map[string]interface{}{}
		var uris []string
		for _, name := range names {
			uri := fileURI(filepath.Join(root, name))
			uris = append(uris, uri)
			c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": files[name]}})
			// Each open analyzes the package again and publishes every
			// open document of it.
			for uri, entries := range c.awaitDiagnosticsMap(uris...) {
				published[filepath.Base(strings.TrimPrefix(uri, "file://"))] = entries
			}
		}
		return published
	}

	entries := open("main.oak")["main.oak"]
	if len(entries) != 1 || entries[0]["code"] != "OAK-M0112" {
		t.Fatalf("want the manifest's error in the open source file, got %v", entries)
	}
	if message, _ := entries[0]["message"].(string); !strings.HasPrefix(message, "oak.mod:3:1: duplicate module directive") {
		t.Errorf("the message is %q, want the place in the manifest and the defect", message)
	}

	published := open("main.oak", "oak.mod")
	if len(published["main.oak"]) != 0 {
		t.Errorf("with the manifest open, its error is also published in main.oak: %v", published["main.oak"])
	}
	manifest := published["oak.mod"]
	if len(manifest) != 1 || manifest[0]["message"] != "duplicate module directive" {
		t.Fatalf("want the error in the open manifest, got %v", manifest)
	}
	at := manifest[0]["range"].(map[string]interface{})["start"].(map[string]interface{})
	if at["line"] != float64(2) || at["character"] != float64(0) {
		t.Errorf("the error is at %v of the manifest, want line 3, column 1", at)
	}
}
