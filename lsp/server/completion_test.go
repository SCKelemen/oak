package server

import (
	"encoding/json"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/lsp"
)

// TestServerCompletion checks textDocument/completion
// (docs/spec/115-tooling.md section 4) on a document being typed: after
// `geo.` the imported package's exported members and not its private ones,
// after `p.` the record's fields, after `(.` the variants in scope, and
// otherwise the names in scope, the builtin types and the keywords,
// filtered by the prefix. The broken document does not compile, so the
// items come from the last version that did.
func TestServerCompletion(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/app\n")
	writeFile(t, filepath.Join(root, "geo", "geo.oak"), "package geo\n\npub Shape: type = Dot | Line: i32\n\npub make: (x: i32): i32 = helper(x)\n\npub area: (s: Shape): i32 = s ? .Dot => 0 | .Line(n) => n\n\nhelper: (x: i32): i32 = x + 1\n")
	mainPath := filepath.Join(root, "main.oak")
	source := "package main\n\ngeo := import(\"example.com/app/geo\")\n\nP: type = struct { v: i32, w: i32 }\n\ntwice: (v: i32): i32 = v * 2\n\nmain: (): i32 = {\n  p: P = P { v: 1, w: 2 }\n  total: i32 = geo.make(p.v) + twice(p.w)\n  total\n}\n"
	writeFile(t, mainPath, source)
	uri := fileURI(mainPath)

	c := startServer(t)
	result := c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	var init struct {
		Capabilities struct {
			Completion struct {
				TriggerCharacters []string `json:"triggerCharacters"`
			} `json:"completionProvider"`
		} `json:"capabilities"`
	}
	if err := json.Unmarshal(result, &init); err != nil || len(init.Capabilities.Completion.TriggerCharacters) != 1 || init.Capabilities.Completion.TriggerCharacters[0] != "." {
		t.Fatalf("initialize must offer completion on '.': %s (%v)", result, err)
	}
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source}})
	if diags := c.awaitDiagnostics(uri); len(diags) != 0 {
		t.Fatalf("the package must compile first: %v", diags)
	}

	// Mid-edit: the document stops compiling at the cursor.
	broken := strings.Replace(source, "  total\n}", "  x := geo.\n  y := p.\n  z := geo.area(.\n  tw\n}", 1)
	c.notify("textDocument/didChange", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "version": 2}, "contentChanges": []map[string]interface{}{{"text": broken}}})
	if diags := c.awaitDiagnostics(uri); len(diags) == 0 {
		t.Fatal("the edit must not compile")
	}
	complete := func(line, character int) map[string]completionItem {
		t.Helper()
		raw := c.request("textDocument/completion", map[string]interface{}{"textDocument": map[string]string{"uri": uri}, "position": lsp.Position{Line: line, Character: character}})
		var list struct {
			Items []completionItem `json:"items"`
		}
		if err := json.Unmarshal(raw, &list); err != nil {
			t.Fatalf("completion = %s (%v)", raw, err)
		}
		items := map[string]completionItem{}
		for i, item := range list.Items {
			if i > 0 && list.Items[i-1].Label >= item.Label {
				t.Fatalf("items must be sorted and distinct: %q then %q", list.Items[i-1].Label, item.Label)
			}
			items[item.Label] = item
		}
		return items
	}

	// Line 11 is `  x := geo.`, line 12 `  y := p.`, line 13
	// `  z := geo.area(.`, line 14 `  tw`.
	members := complete(11, len("  x := geo."))
	if members["make"].Kind != completionFunction || members["area"].Kind != completionFunction || members["Shape"].Kind != completionStruct {
		t.Fatalf("geo. must offer its exported members: %v", members)
	}
	if _, private := members["helper"]; private {
		t.Fatalf("geo. must not offer a private member: %v", members)
	}
	if !strings.Contains(members["make"].Detail, "i32") {
		t.Fatalf("a member's detail is its checked type: %+v", members["make"])
	}

	fields := complete(12, len("  y := p."))
	if len(fields) != 2 || fields["v"].Kind != completionField || fields["w"].Detail != "i32" {
		t.Fatalf("p. must offer P's fields: %v", fields)
	}

	variants := complete(13, len("  z := geo.area(."))
	if variants["Dot"].Kind != completionEnumMember || variants["Line"].Kind != completionEnumMember {
		t.Fatalf("(. must offer the variants in scope: %v", variants)
	}

	scope := complete(14, len("  tw"))
	if len(scope) != 1 || scope["twice"].Kind != completionFunction || scope["twice"].Detail != "(v: i32): i32" {
		t.Fatalf("tw must complete to twice alone: %v", scope)
	}
	everything := complete(14, len("  "))
	for _, want := range []string{"p", "total", "x", "y", "twice", "main", "P", "geo", "i32", "Bool", "while"} {
		if _, ok := everything[want]; !ok {
			t.Errorf("the empty prefix must offer %q", want)
		}
	}
	if everything["p"].Detail != "P" || everything["total"].Detail != "i32" {
		t.Errorf("a parsed local keeps its type: p %+v, total %+v", everything["p"], everything["total"])
	}
	if everything["geo"].Kind != completionModule || everything["while"].Kind != completionKeyword {
		t.Errorf("kinds: geo %d, while %d", everything["geo"].Kind, everything["while"].Kind)
	}
	for label := range everything {
		if strings.Contains(label, "__") {
			t.Errorf("an internal name is not spellable: %q", label)
		}
	}
}
