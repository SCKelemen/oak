package server

import (
	"encoding/json"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/lsp"
)

func completionSortKey(item completionItem) string {
	if item.SortText != "" {
		return item.SortText
	}
	return item.Label
}

// TestServerCompletion checks textDocument/completion
// (docs/spec/115-tooling.md section 4) on a document being typed: after
// `geo.` the imported package's exported members and not its private ones,
// after `p.` the record's fields, after `(.` the variants in scope, and
// otherwise the names in scope, the builtin types and the keywords,
// filtered by the prefix and ranked by SortText tier. The broken document
// does not compile, so the items come from live syntax plus the last
// version that compiled.
func TestServerCompletion(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/app\n")
	writeFile(t, filepath.Join(root, "geo", "geo.oak"), "package geo\n\npub Shape: type = Dot | Line: i32\n\n// Builds an integer value.\npub make: (x: i32): i32 = helper(x)\n\npub area: (s: Shape): i32 = s ? .Dot => 0 | .Line(n) => n\n\nhelper: (x: i32): i32 = x + 1\n")
	mainPath := filepath.Join(root, "main.oak")
	source := "package main\n\ngeo := import(\"example.com/app/geo\")\n\nP: type = struct { v: i32, w: i32 }\n\n// Doubles its input.\ntwice: (v: i32): i32 = v * 2\n\nmain: (): i32 = {\n  p: P = P { v: 1, w: 2 }\n  total: i32 = geo.make(p.v) + twice(p.w)\n  total\n}\n"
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
	completeList := func(line, character int) []completionItem {
		t.Helper()
		raw := c.request("textDocument/completion", map[string]interface{}{"textDocument": map[string]string{"uri": uri}, "position": lsp.Position{Line: line, Character: character}})
		var list struct {
			Items []completionItem `json:"items"`
		}
		if err := json.Unmarshal(raw, &list); err != nil {
			t.Fatalf("completion = %s (%v)", raw, err)
		}
		seen := map[string]bool{}
		for i, item := range list.Items {
			if seen[item.Label] {
				t.Fatalf("duplicate completion item label: %q", item.Label)
			}
			seen[item.Label] = true
			if i > 0 && completionSortKey(list.Items[i-1]) > completionSortKey(item) {
				t.Fatalf("items must be sorted by sortText: %+v then %+v", list.Items[i-1], item)
			}
		}
		return list.Items
	}
	complete := func(line, character int) map[string]completionItem {
		t.Helper()
		items := map[string]completionItem{}
		for _, item := range completeList(line, character) {
			items[item.Label] = item
		}
		return items
	}

	// Line 12 is `  x := geo.`, line 13 `  y := p.`, line 14
	// `  z := geo.area(.`, line 15 `  tw`.
	members := complete(12, len("  x := geo."))
	if members["make"].Kind != completionFunction || members["area"].Kind != completionFunction || members["Shape"].Kind != completionStruct {
		t.Fatalf("geo. must offer its exported members: %v", members)
	}
	if _, private := members["helper"]; private {
		t.Fatalf("geo. must not offer a private member: %v", members)
	}
	if !strings.Contains(members["make"].Detail, "i32") {
		t.Fatalf("a member's detail is its checked type: %+v", members["make"])
	}
	if !strings.Contains(members["make"].Documentation, "Builds an integer value") {
		t.Fatalf("a member's documentation must include its doc comment: %+v", members["make"])
	}

	fields := complete(13, len("  y := p."))
	if len(fields) != 2 || fields["v"].Kind != completionField || fields["w"].Detail != "i32" {
		t.Fatalf("p. must offer P's fields: %v", fields)
	}

	variants := complete(14, len("  z := geo.area(."))
	if variants["Dot"].Kind != completionEnumMember || variants["Line"].Kind != completionEnumMember {
		t.Fatalf("(. must offer the variants in scope: %v", variants)
	}

	scope := complete(15, len("  tw"))
	if len(scope) != 1 || scope["twice"].Kind != completionFunction || scope["twice"].Detail != "(v: i32): i32" {
		t.Fatalf("tw must complete to twice alone: %v", scope)
	}
	if !strings.Contains(scope["twice"].Documentation, "Doubles its input") {
		t.Fatalf("twice must include its doc comment: %+v", scope["twice"])
	}

	everythingList := completeList(15, len("  "))
	everything := map[string]completionItem{}
	for _, it := range everythingList {
		everything[it.Label] = it
	}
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
	// Verify SortText priority tiers: local (0_) < package (1_) < import (2_) < builtin/keyword (4_).
	if !strings.HasPrefix(everything["p"].SortText, "0_") ||
		!strings.HasPrefix(everything["twice"].SortText, "1_") ||
		!strings.HasPrefix(everything["geo"].SortText, "2_") ||
		!strings.HasPrefix(everything["while"].SortText, "4_") {
		t.Errorf("unexpected SortText tiers: p=%q twice=%q geo=%q while=%q",
			everything["p"].SortText, everything["twice"].SortText, everything["geo"].SortText, everything["while"].SortText)
	}
	for label := range everything {
		if strings.Contains(label, "__") {
			t.Errorf("an internal name is not spellable: %q", label)
		}
	}
}

// TestCompletionNewlyAddedImports verifies LE-11: completing immediately after
// adding a new stdlib import (`strs := import("strings")` or `import("strings")`)
// or a new local module import works even before the file compiles (when
// OAK-M0107 rejects the unused import or the user is mid-keystroke).
func TestCompletionNewlyAddedImports(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/newimp\n")
	writeFile(t, filepath.Join(root, "mathutil", "mathutil.oak"), strings.Join([]string{
		"package mathutil",
		"",
		"// Adds two numbers.",
		"pub add_pair: (a: i32, b: i32): i32 = a + b",
		"secret_fn: (): i32 = 0",
		"",
	}, "\n"))
	mainPath := filepath.Join(root, "main.oak")
	// Never compiled cleanly before: includes brand-new stdlib + local imports.
	source := strings.Join([]string{
		"package main",
		"",
		`strs := import("strings")`,
		`import("bytes")`,
		`mu := import("example.com/newimp/mathutil")`,
		"",
		"main: (): i32 = {",
		"  a := strs.",
		"  b := bytes.",
		"  c := mu.",
		"  0",
		"}",
		"",
	}, "\n")
	writeFile(t, mainPath, source)
	uri := fileURI(mainPath)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source}})
	if diags := c.awaitDiagnostics(uri); len(diags) == 0 {
		t.Fatal("mid-keystroke file must fail compilation")
	}

	complete := func(line, col int) map[string]completionItem {
		t.Helper()
		raw := c.request("textDocument/completion", map[string]interface{}{"textDocument": map[string]string{"uri": uri}, "position": lsp.Position{Line: line, Character: col}})
		var list struct {
			Items []completionItem `json:"items"`
		}
		if err := json.Unmarshal(raw, &list); err != nil {
			t.Fatalf("completion = %s (%v)", raw, err)
		}
		out := map[string]completionItem{}
		for _, it := range list.Items {
			out[it.Label] = it
		}
		return out
	}

	// `strs.` immediately after `strs := import("strings")`
	strsItems := complete(7, len("  a := strs."))
	if len(strsItems) == 0 {
		t.Fatal("strs. after newly added strings import returned 0 items")
	}
	if _, ok := strsItems["has_prefix"]; !ok {
		t.Fatalf("strs. must include exported strings.has_prefix, got %d items", len(strsItems))
	}
	if strsItems["has_prefix"].Kind != completionFunction {
		t.Errorf("strs.has_prefix kind = %d, want function", strsItems["has_prefix"].Kind)
	}

	// `bytes.` immediately after `import("bytes")`
	bytesItems := complete(8, len("  b := bytes."))
	if len(bytesItems) == 0 {
		t.Fatal("bytes. after newly added bytes import returned 0 items")
	}
	if _, ok := bytesItems["equal"]; !ok {
		t.Fatalf("bytes. must include exported bytes.equal, got %d items", len(bytesItems))
	}

	// `mu.` immediately after `mu := import("example.com/newimp/mathutil")`
	muItems := complete(9, len("  c := mu."))
	if muItems["add_pair"].Kind != completionFunction {
		t.Fatalf("mu. must include exported add_pair: %+v", muItems)
	}
	if !strings.Contains(muItems["add_pair"].Documentation, "Adds two numbers") {
		t.Errorf("mu.add_pair missing doc comment: %+v", muItems["add_pair"])
	}
	if _, priv := muItems["secret_fn"]; priv {
		t.Fatalf("mu. must not offer private secret_fn: %+v", muItems)
	}
}

// TestCompletionExcludesCommentsAndStrings verifies LE-11: cursor inside line
// comments, block comments, closed strings, and unclosed strings returns 0 items.
func TestCompletionExcludesCommentsAndStrings(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/cs\n")
	writeFile(t, filepath.Join(root, "geo", "geo.oak"), "package geo\n\npub make: (x: i32): i32 = x\n")
	mainPath := filepath.Join(root, "main.oak")
	clean := "package main\n\ngeo := import(\"example.com/cs/geo\")\n\nmain: (): i32 = geo.make(1)\n"
	writeFile(t, mainPath, clean)
	uri := fileURI(mainPath)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": clean}})
	c.awaitDiagnostics(uri)

	edited := strings.Join([]string{
		"package main",
		"",
		`geo := import("example.com/cs/geo")`,
		"",
		"main: (): i32 = {",
		"  // see geo.",
		"  /* block geo. */",
		`  s := "geo."`,
		`  u := "geo.`,
		"  geo.make(1)",
		"}",
		"",
	}, "\n")
	c.notify("textDocument/didChange", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "version": 2}, "contentChanges": []map[string]interface{}{{"text": edited}}})
	c.awaitDiagnostics(uri)

	cases := []struct {
		name string
		line int
		col  int
	}{
		{"line comment", 5, len("  // see geo.")},
		{"block comment", 6, len("  /* block geo.")},
		{"closed string", 7, len(`  s := "geo.`)},
		{"unclosed string", 8, len(`  u := "geo.`)},
	}
	for _, tc := range cases {
		raw := c.request("textDocument/completion", map[string]interface{}{
			"textDocument": map[string]string{"uri": uri},
			"position":     lsp.Position{Line: tc.line, Character: tc.col},
		})
		var list struct {
			Items []completionItem `json:"items"`
		}
		if err := json.Unmarshal(raw, &list); err != nil {
			t.Fatalf("%s: unmarshal = %v", tc.name, err)
		}
		if len(list.Items) != 0 {
			t.Errorf("%s: expected 0 completion items inside comment/string, got %+v", tc.name, list.Items)
		}
	}
}

// TestCompletionCallReceiverNotVariants verifies LE-11: `call().` never offers
// sum variants; when the call returns a transparent struct it offers its fields,
// and when it returns an opaque struct or scalar it returns 0 items.
func TestCompletionCallReceiverNotVariants(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/callrecv\n")
	writeFile(t, filepath.Join(root, "geo", "geo.oak"), strings.Join([]string{
		"package geo",
		"",
		"pub Shape: type = Dot | Line: i32",
		"pub(opaque) SecretPoint: type = struct { sx: i32, sy: i32 }",
		"pub OpenPoint: type = struct { x: i32, y: i32 }",
		"pub secret_origin: (): SecretPoint = SecretPoint { sx: 0, sy: 0 }",
		"pub open_origin: (): OpenPoint = OpenPoint { x: 0, y: 0 }",
		"pub num: (): i32 = 42",
		"",
	}, "\n"))
	mainPath := filepath.Join(root, "main.oak")
	clean := strings.Join([]string{
		"package main",
		"",
		`geo := import("example.com/callrecv/geo")`,
		"",
		"main: (): i32 = {",
		"  a := geo.secret_origin()",
		"  b := geo.open_origin()",
		"  c := geo.num()",
		"  b.x + c",
		"}",
		"",
	}, "\n")
	writeFile(t, mainPath, clean)
	uri := fileURI(mainPath)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": clean}})
	if diags := c.awaitDiagnostics(uri); len(diags) != 0 {
		t.Fatalf("clean build failed: %v", diags)
	}

	edited := strings.Replace(clean, "  b.x + c", "  p1 := geo.secret_origin().\n  p2 := geo.open_origin().\n  p3 := geo.num().\n  b.x + c", 1)
	c.notify("textDocument/didChange", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "version": 2}, "contentChanges": []map[string]interface{}{{"text": edited}}})
	c.awaitDiagnostics(uri)

	complete := func(line, col int) []completionItem {
		t.Helper()
		raw := c.request("textDocument/completion", map[string]interface{}{"textDocument": map[string]string{"uri": uri}, "position": lsp.Position{Line: line, Character: col}})
		var list struct {
			Items []completionItem `json:"items"`
		}
		if err := json.Unmarshal(raw, &list); err != nil {
			t.Fatalf("completion = %s (%v)", raw, err)
		}
		return list.Items
	}

	// Opaque struct call result -> 0 items (never Dot/Line variants, never opaque fields).
	if items := complete(8, len("  p1 := geo.secret_origin().")); len(items) != 0 {
		t.Fatalf("opaque call(). must return 0 items, got %+v", items)
	}
	// Transparent struct call result -> fields x and y (and never Dot/Line variants).
	openItems := complete(9, len("  p2 := geo.open_origin()."))
	got := map[string]completionItem{}
	for _, it := range openItems {
		got[it.Label] = it
	}
	if len(got) != 2 || got["x"].Kind != completionField || got["y"].Kind != completionField {
		t.Fatalf("open_origin(). must offer x and y fields only, got %+v", openItems)
	}
	// Scalar call result -> 0 items (never variants).
	if items := complete(10, len("  p3 := geo.num().")); len(items) != 0 {
		t.Fatalf("scalar call(). must return 0 items, got %+v", items)
	}
}

// TestCompletionPriorityUnicodeAndRemovedDecls checks:
//  1. With import(std), local variables sort before prelude names via SortText.
//  2. Unicode identifiers complete properly.
//  3. Removed declarations from the current document or imported local package
//     are filtered out even while using a stale checked model.
func TestCompletionPriorityUnicodeAndRemovedDecls(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/prio\n")
	depPath := filepath.Join(root, "dep", "dep.oak")
	depOrig := "package dep\n\npub keep_dep: (): i32 = 1\npub gone_dep: (): i32 = 2\n"
	writeFile(t, depPath, depOrig)

	mainPath := filepath.Join(root, "main.oak")
	source := strings.Join([]string{
		"package main",
		"",
		"import(std)",
		`dep := import("example.com/prio/dep")`,
		"",
		"gone_local_fn: (): i32 = 1",
		"keep_local_fn: (): i32 = 2",
		"",
		"main: (): i32 = {",
		"  z_local: i32 = gone_local_fn() + keep_local_fn() + dep.keep_dep() + dep.gone_dep()",
		"  αβ: i32 = z_local",
		"  αβ",
		"}",
		"",
	}, "\n")
	writeFile(t, mainPath, source)
	uri := fileURI(mainPath)
	depURI := fileURI(depPath)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source}})
	if diags := c.awaitDiagnostics(uri); len(diags) != 0 {
		t.Fatalf("clean compile failed: %v", diags)
	}

	// Edit dep.oak in-memory to remove `gone_dep`.
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": depURI, "languageId": "oak", "version": 1, "text": "package dep\n\npub keep_dep: (): i32 = 1\n"}})
	c.awaitDiagnostics(depURI)

	// Edit main.oak: remove `gone_local_fn`, add broken lines for completion checks.
	edited := strings.Join([]string{
		"package main",
		"",
		"import(std)",
		`dep := import("example.com/prio/dep")`,
		"",
		"keep_local_fn: (): i32 = 2",
		"",
		"main: (): i32 = {",
		"  z_local: i32 = keep_local_fn() + dep.keep_dep()",
		"  αβ: i32 = z_local",
		"  ",
		"  α",
		"  x := dep.",
		"  αβ",
		"}",
		"",
	}, "\n")
	c.notify("textDocument/didChange", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "version": 2}, "contentChanges": []map[string]interface{}{{"text": edited}}})
	c.awaitDiagnostics(uri)

	complete := func(line, col int) []completionItem {
		t.Helper()
		raw := c.request("textDocument/completion", map[string]interface{}{"textDocument": map[string]string{"uri": uri}, "position": lsp.Position{Line: line, Character: col}})
		var list struct {
			Items []completionItem `json:"items"`
		}
		if err := json.Unmarshal(raw, &list); err != nil {
			t.Fatalf("completion = %s (%v)", raw, err)
		}
		return list.Items
	}

	// 1. Locals sort before prelude items when import(std) is open, and `gone_local_fn` is filtered out.
	all := complete(10, len("  "))
	zIdx, preludeIdx := -1, -1
	for i, it := range all {
		if it.Label == "gone_local_fn" {
			t.Fatalf("removed declaration gone_local_fn must not be offered from stale model")
		}
		if it.Label == "z_local" {
			zIdx = i
		}
		if strings.HasPrefix(it.SortText, "3_") && preludeIdx == -1 {
			preludeIdx = i
		}
	}
	if zIdx < 0 || preludeIdx < 0 {
		t.Fatalf("expected z_local (%d) and prelude items (%d) in %d results", zIdx, preludeIdx, len(all))
	}
	if zIdx >= preludeIdx {
		t.Fatalf("local z_local (index %d, sortText=%q) must sort before prelude items (first at %d, sortText=%q)",
			zIdx, all[zIdx].SortText, preludeIdx, all[preludeIdx].SortText)
	}

	// 2. Unicode identifier completion (`α` -> `αβ`).
	unicodeItems := complete(11, lsp.UTF8ToUTF16Offset("  α", len("  α")))
	foundUnicode := false
	for _, it := range unicodeItems {
		if it.Label == "αβ" {
			foundUnicode = true
		}
	}
	if !foundUnicode {
		t.Fatalf("Unicode prefix 'α' must complete to 'αβ', got %+v", unicodeItems)
	}

	// 3. Removed `pub gone_dep` from dep.oak must not appear in `dep.`.
	depItems := complete(12, len("  x := dep."))
	foundKeep := false
	for _, it := range depItems {
		if it.Label == "gone_dep" {
			t.Fatalf("removed member gone_dep must not be offered on dep.")
		}
		if it.Label == "keep_dep" {
			foundKeep = true
		}
	}
	if !foundKeep {
		t.Fatalf("dep. must still offer keep_dep, got %+v", depItems)
	}
}
