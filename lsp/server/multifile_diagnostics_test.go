package server

import (
	"encoding/json"
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
)

// awaitDiagnosticsMap collects one publishDiagnostics notification for each
// URI in uris (in whatever order the server sends them).
func (c *client) awaitDiagnosticsMap(uris ...string) map[string][]map[string]interface{} {
	c.t.Helper()
	want := make(map[string]bool, len(uris))
	for _, u := range uris {
		want[u] = true
	}
	got := make(map[string][]map[string]interface{}, len(uris))
	for len(got) < len(want) {
		msg := c.read()
		var envelope struct {
			Method string `json:"method"`
			Params struct {
				URI         string                   `json:"uri"`
				Diagnostics []map[string]interface{} `json:"diagnostics"`
			} `json:"params"`
		}
		if err := json.Unmarshal(msg, &envelope); err != nil {
			c.t.Fatal(err)
		}
		if envelope.Method == "textDocument/publishDiagnostics" && want[envelope.Params.URI] {
			got[envelope.Params.URI] = envelope.Params.Diagnostics
		}
	}
	return got
}

// TestMultiFilePackagePublishesMissingMemberOAKM0105 verifies that in a
// multi-file package importing another package, OAK-M0105 (missing imported
// member) is published on the exact offending file URI, line, and column,
// leaves clean sibling files empty, and clears once the error is fixed.
func TestMultiFilePackagePublishesMissingMemberOAKM0105(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/app\noak 0.1.0\n")
	writeFile(t, filepath.Join(root, "geometry", "shape.oak"), strings.Join([]string{
		"package geometry",
		"",
		"pub area: (w: i32, h: i32): i32 = w * h",
		"secret: (x: i32): i32 = x + 1",
		"",
	}, "\n"))

	mainPath := filepath.Join(root, "main.oak")
	helperPath := filepath.Join(root, "helper.oak")

	mainBroken := strings.Join([]string{
		"package main",
		"",
		`geo := import("example.com/app/geometry")`,
		"",
		"main: (): i32 = geo.Missing(2, 3) + helper_val()",
		"",
	}, "\n")
	mainClean := strings.Replace(mainBroken, "geo.Missing(2, 3)", "geo.area(2, 3)", 1)
	helperClean := strings.Join([]string{
		"package main",
		"",
		"helper_val: (): i32 = 1",
		"",
	}, "\n")
	helperBroken := strings.Join([]string{
		"package main",
		"",
		`geo := import("example.com/app/geometry")`,
		"",
		"helper_val: (): i32 = geo.AlsoMissing(4, 5)",
		"",
	}, "\n")

	writeFile(t, mainPath, mainBroken)
	writeFile(t, helperPath, helperClean)
	mainURI := fileURI(mainPath)
	helperURI := fileURI(helperPath)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})

	// Open both files of the multi-file package.
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": mainURI, "languageId": "oak", "version": 1, "text": mainBroken},
	})
	_ = c.awaitDiagnostics(mainURI)

	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": helperURI, "languageId": "oak", "version": 1, "text": helperClean},
	})
	published := c.awaitDiagnosticsMap(mainURI, helperURI)

	// main.oak must receive OAK-M0105 on line 4 (0-based), col 19 (the '.' of geo.Missing).
	mainDiags := published[mainURI]
	if len(mainDiags) != 1 {
		t.Fatalf("main.oak diagnostics = %v, want exactly 1 OAK-M0105 diagnostic", mainDiags)
	}
	d := mainDiags[0]
	if d["code"] != "OAK-M0105" {
		t.Fatalf("code = %v, want OAK-M0105 (full: %v)", d["code"], d)
	}
	if d["severity"] != float64(1) {
		t.Fatalf("severity = %v, want 1", d["severity"])
	}
	start := d["range"].(map[string]interface{})["start"].(map[string]interface{})
	wantCol := float64(strings.Index("main: (): i32 = geo.Missing(2, 3) + helper_val()", "."))
	if start["line"] != float64(4) || start["character"] != wantCol {
		t.Fatalf("range.start = %v, want line=4 character=%v", start, wantCol)
	}
	msg := fmt.Sprint(d["message"])
	if !strings.Contains(msg, "has no member Missing") {
		t.Fatalf("message = %q, want mention of missing member", msg)
	}
	if strings.Contains(msg, mainPath) {
		t.Fatalf("message must not embed absolute file path: %q", msg)
	}
	// helper.oak is clean and must receive no diagnostics.
	if len(published[helperURI]) != 0 {
		t.Fatalf("clean sibling helper.oak got unexpected diagnostics: %v", published[helperURI])
	}

	// Fix main.oak -> diagnostic clears on both files.
	c.notify("textDocument/didChange", map[string]interface{}{
		"textDocument":   map[string]interface{}{"uri": mainURI, "version": 2},
		"contentChanges": []map[string]interface{}{{"text": mainClean}},
	})
	published = c.awaitDiagnosticsMap(mainURI, helperURI)
	if len(published[mainURI]) != 0 || len(published[helperURI]) != 0 {
		t.Fatalf("fixed multi-file package must clear diagnostics: main=%v helper=%v", published[mainURI], published[helperURI])
	}

	// Now introduce OAK-M0105 in helper.oak instead -> must publish only on helper.oak.
	c.notify("textDocument/didChange", map[string]interface{}{
		"textDocument":   map[string]interface{}{"uri": helperURI, "version": 2},
		"contentChanges": []map[string]interface{}{{"text": helperBroken}},
	})
	published = c.awaitDiagnosticsMap(mainURI, helperURI)
	if len(published[mainURI]) != 0 {
		t.Fatalf("clean main.oak got unexpected diagnostics when helper.oak failed: %v", published[mainURI])
	}
	helperDiags := published[helperURI]
	if len(helperDiags) != 1 || helperDiags[0]["code"] != "OAK-M0105" {
		t.Fatalf("helper.oak diagnostics = %v, want 1 OAK-M0105", helperDiags)
	}
	hStart := helperDiags[0]["range"].(map[string]interface{})["start"].(map[string]interface{})
	wantHelperCol := float64(strings.Index("helper_val: (): i32 = geo.AlsoMissing(4, 5)", "."))
	if hStart["line"] != float64(4) || hStart["character"] != wantHelperCol {
		t.Fatalf("helper.oak range.start = %v, want line=4 character=%v", hStart, wantHelperCol)
	}

	// Fix helper.oak -> clears cleanly.
	c.notify("textDocument/didChange", map[string]interface{}{
		"textDocument":   map[string]interface{}{"uri": helperURI, "version": 3},
		"contentChanges": []map[string]interface{}{{"text": helperClean}},
	})
	published = c.awaitDiagnosticsMap(mainURI, helperURI)
	if len(published[mainURI]) != 0 || len(published[helperURI]) != 0 {
		t.Fatalf("fixed helper.oak must clear diagnostics: main=%v helper=%v", published[mainURI], published[helperURI])
	}
}

// TestMultiFilePackagePublishesSyntaxAndModuleDiagnostics covers finding 5's
// multi-file package scenarios: syntax error in a sibling file (OAK-P1002),
// unexported member (OAK-M0106) with help text, unused import (OAK-M0107)
// with help text, and clearing diagnostics after fixes.
func TestMultiFilePackagePublishesSyntaxAndModuleDiagnostics(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/lsp2\noak 0.1.0\n")
	writeFile(t, filepath.Join(root, "geometry", "shape.oak"), strings.Join([]string{
		"package geometry",
		"",
		"pub area: (w: i32, h: i32): i32 = w * h",
		"secret: (x: i32): i32 = x + 1",
		"",
	}, "\n"))

	mainPath := filepath.Join(root, "main.oak")
	helperPath := filepath.Join(root, "helper.oak")

	mainUnusedImport := strings.Join([]string{
		"package main",
		"",
		`geo := import("example.com/lsp2/geometry")`,
		"",
		"main: (): i32 = bump(1)",
		"",
	}, "\n")
	mainUnexported := strings.Join([]string{
		"package main",
		"",
		`geo := import("example.com/lsp2/geometry")`,
		"",
		"main: (): i32 = geo.secret(1) + bump(1)",
		"",
	}, "\n")
	mainClean := strings.Join([]string{
		"package main",
		"",
		`geo := import("example.com/lsp2/geometry")`,
		"",
		"main: (): i32 = geo.area(2, 3) + bump(1)",
		"",
	}, "\n")
	helperSyntaxErr := strings.Join([]string{
		"package main",
		"",
		"bump: (n: i32): i32 = n +",
	}, "\n")
	helperClean := strings.Join([]string{
		"package main",
		"",
		"bump: (n: i32): i32 = n + 1",
		"",
	}, "\n")

	writeFile(t, mainPath, mainUnusedImport)
	writeFile(t, helperPath, helperSyntaxErr)
	mainURI := fileURI(mainPath)
	helperURI := fileURI(helperPath)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})

	// 1. Open both files while helper.oak has a syntax error (OAK-P1002).
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": mainURI, "languageId": "oak", "version": 1, "text": mainUnusedImport},
	})
	_ = c.awaitDiagnostics(mainURI)
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": helperURI, "languageId": "oak", "version": 1, "text": helperSyntaxErr},
	})
	published := c.awaitDiagnosticsMap(mainURI, helperURI)

	helperDiags := published[helperURI]
	if len(helperDiags) == 0 {
		t.Fatalf("syntax error in helper.oak must be published, got none")
	}
	if code := fmt.Sprint(helperDiags[0]["code"]); !strings.HasPrefix(code, "OAK-P1") {
		t.Fatalf("helper.oak code = %q, want OAK-P1xxx (full: %v)", code, helperDiags[0])
	}
	synStart := helperDiags[0]["range"].(map[string]interface{})["start"].(map[string]interface{})
	if synStart["line"] != float64(2) {
		t.Fatalf("helper.oak syntax error line = %v, want 2", synStart["line"])
	}

	// 2. Fix helper.oak syntax error -> helper.oak clears, and main.oak now
	// reports OAK-M0107 (unused import) with help text.
	c.notify("textDocument/didChange", map[string]interface{}{
		"textDocument":   map[string]interface{}{"uri": helperURI, "version": 2},
		"contentChanges": []map[string]interface{}{{"text": helperClean}},
	})
	published = c.awaitDiagnosticsMap(mainURI, helperURI)
	if len(published[helperURI]) != 0 {
		t.Fatalf("fixed helper.oak must have no diagnostics, got %v", published[helperURI])
	}
	if len(published[mainURI]) != 1 || published[mainURI][0]["code"] != "OAK-M0107" {
		t.Fatalf("main.oak diagnostics = %v, want 1 OAK-M0107", published[mainURI])
	}
	if msg := fmt.Sprint(published[mainURI][0]["message"]); !strings.Contains(msg, "help: remove the import") {
		t.Fatalf("OAK-M0107 message missing help text: %q", msg)
	}

	// 3. Edit main.oak to reference unexported member geo.secret -> OAK-M0106
	// published on main.oak with help text.
	c.notify("textDocument/didChange", map[string]interface{}{
		"textDocument":   map[string]interface{}{"uri": mainURI, "version": 2},
		"contentChanges": []map[string]interface{}{{"text": mainUnexported}},
	})
	published = c.awaitDiagnosticsMap(mainURI, helperURI)
	if len(published[helperURI]) != 0 {
		t.Fatalf("clean helper.oak got unexpected diagnostics: %v", published[helperURI])
	}
	if len(published[mainURI]) != 1 || published[mainURI][0]["code"] != "OAK-M0106" {
		t.Fatalf("main.oak diagnostics = %v, want 1 OAK-M0106", published[mainURI])
	}
	if msg := fmt.Sprint(published[mainURI][0]["message"]); !strings.Contains(msg, "is not exported") || !strings.Contains(msg, "help: mark the declaration pub") {
		t.Fatalf("OAK-M0106 message missing expected text/help: %q", msg)
	}

	// 4. Fix main.oak -> all diagnostics clear.
	c.notify("textDocument/didChange", map[string]interface{}{
		"textDocument":   map[string]interface{}{"uri": mainURI, "version": 3},
		"contentChanges": []map[string]interface{}{{"text": mainClean}},
	})
	published = c.awaitDiagnosticsMap(mainURI, helperURI)
	if len(published[mainURI]) != 0 || len(published[helperURI]) != 0 {
		t.Fatalf("fixed package must clear all diagnostics: main=%v helper=%v", published[mainURI], published[helperURI])
	}
}

// TestMultiFilePackagePublishesImportCycleWithNote checks that OAK-M0104
// (import cycle) carries its file location and note into the LSP diagnostic.
func TestMultiFilePackagePublishesImportCycleWithNote(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/cyc\noak 0.1.0\n")
	aPath := filepath.Join(root, "a", "a.oak")
	aOtherPath := filepath.Join(root, "a", "other.oak")
	bPath := filepath.Join(root, "b", "b.oak")

	aSrc := "package a\n\nimport(\"example.com/cyc/b\")\n\npub fa: (): i32 = b.fb()\n"
	aOtherSrc := "package a\n\npub one: (): i32 = 1\n"
	bSrc := "package b\n\nimport(\"example.com/cyc/a\")\n\npub fb: (): i32 = a.one()\n"

	writeFile(t, aPath, aSrc)
	writeFile(t, aOtherPath, aOtherSrc)
	writeFile(t, bPath, bSrc)

	aURI := fileURI(aPath)
	aOtherURI := fileURI(aOtherPath)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": aURI, "languageId": "oak", "version": 1, "text": aSrc},
	})
	_ = c.awaitDiagnostics(aURI)
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": aOtherURI, "languageId": "oak", "version": 1, "text": aOtherSrc},
	})
	published := c.awaitDiagnosticsMap(aURI, aOtherURI)
	if len(published[aURI]) != 1 || published[aURI][0]["code"] != "OAK-M0104" {
		t.Fatalf("a.oak diagnostics = %v, want 1 OAK-M0104", published[aURI])
	}
	if msg := fmt.Sprint(published[aURI][0]["message"]); !strings.Contains(msg, "import cycle:") || !strings.Contains(msg, "note: packages form a directed acyclic graph") {
		t.Fatalf("OAK-M0104 message = %q", msg)
	}
	if len(published[aOtherURI]) != 0 {
		t.Fatalf("sibling other.oak should not receive a.oak's cycle diagnostic: %v", published[aOtherURI])
	}
}

// TestLSPPublishesRelatedInformationNotesAndHelp verifies that borrow
// diagnostics with secondary labels, notes, and help publish LSP
// relatedInformation with the secondary range plus note/help text in message.
func TestLSPPublishesRelatedInformationNotesAndHelp(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/borrow\noak 0.1.0\n")
	mainPath := filepath.Join(root, "main.oak")
	helperPath := filepath.Join(root, "helper.oak")

	mainSrc := strings.Join([]string{
		"package main",
		"",
		"main: (): i32 = {",
		"  buf: [4]i32 = [1, 2, 3, 4]",
		"  w: [*]i32 = span(&buf)",
		"  v: []i32 = view(&buf)",
		"  w[0] = v[0]",
		"  helper_zero()",
		"}",
		"",
	}, "\n")
	helperSrc := "package main\n\nhelper_zero: (): i32 = 0\n"

	writeFile(t, mainPath, mainSrc)
	writeFile(t, helperPath, helperSrc)
	mainURI := fileURI(mainPath)
	helperURI := fileURI(helperPath)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": mainURI, "languageId": "oak", "version": 1, "text": mainSrc},
	})
	_ = c.awaitDiagnostics(mainURI)
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": helperURI, "languageId": "oak", "version": 1, "text": helperSrc},
	})
	published := c.awaitDiagnosticsMap(mainURI, helperURI)
	if len(published[helperURI]) != 0 {
		t.Fatalf("clean helper.oak got diagnostics: %v", published[helperURI])
	}
	diags := published[mainURI]
	if len(diags) == 0 {
		t.Fatal("expected borrow conflict diagnostic on main.oak")
	}
	foundRelated := false
	for _, d := range diags {
		rel, ok := d["relatedInformation"].([]interface{})
		if !ok || len(rel) == 0 {
			continue
		}
		first := rel[0].(map[string]interface{})
		loc := first["location"].(map[string]interface{})
		if loc["uri"] != mainURI {
			t.Fatalf("relatedInformation uri = %v, want %v", loc["uri"], mainURI)
		}
		relStart := loc["range"].(map[string]interface{})["start"].(map[string]interface{})
		if relStart["line"] != float64(4) {
			t.Fatalf("relatedInformation line = %v, want 4 (the span binding)", relStart["line"])
		}
		if msg := fmt.Sprint(d["message"]); !strings.Contains(msg, "help:") && !strings.Contains(msg, "note:") {
			t.Fatalf("expected note or help in borrow diagnostic message: %q", msg)
		}
		foundRelated = true
	}
	if !foundRelated {
		t.Fatalf("borrow conflict diagnostic missing relatedInformation: %v", diags)
	}
}

// TestLSPDiagnosticsRenderingDetails unit-tests secondary labels, advice,
// explicit relatedInformation, codeDescription, tags, hint severity, legacy
// title-file fallback, and multi-file manifest error placement.
func TestLSPDiagnosticsRenderingDetails(t *testing.T) {
	dir := t.TempDir()
	mainPath := filepath.Join(dir, "main.oak")
	helperPath := filepath.Join(dir, "helper.oak")
	writeFile(t, mainPath, "package main\n")
	writeFile(t, helperPath, "package main\n")

	primary := lsp.Range{Start: lsp.Position{Line: 5, Character: 2}, End: lsp.Position{Line: 5, Character: 10}}
	secondary := lsp.Range{Start: lsp.Position{Line: 3, Character: 2}, End: lsp.Position{Line: 3, Character: 9}}

	rich := diagnostic.NewDiagnosticWithCode(primary, "borrowchecker", "OAK-B0104", "conflicting view")
	rich.File = mainPath
	rich.SetPrimary(primary, "cannot take view here")
	rich.AddSecondary(secondary, `writable span "w" keeps exclusive access here`)
	rich.AddNote("views and spans cannot overlap")
	rich.AddHelp("finish using w before taking a view")
	rich.CodeDescription = &diagnostic.CodeDescription{Href: "https://oak.example/codes/OAK-B0104"}
	rich.AddTag(diagnostic.TagUnnecessary)
	rich.AddRelatedInformation(lsp.Location{URI: helperPath, Range: secondary}, "declared in sibling")

	hint := diagnostic.NewHint(primary, "compiler", "unused helper")
	hint.File = mainPath

	legacyEmbedded := diagnostic.NewDiagnosticWithCode(primary, "compiler", "OAK-M0105", mainPath+": package foo has no member Bar")
	manifestErr := diagnostic.NewDiagnosticWithCode(lsp.Range{}, "compiler", "OAK-M0112", filepath.Join(dir, "oak.mod")+": bad directive")
	stdlibInfo := diagnostic.NewInformation(primary, "typechecker", "stdlib note")
	stdlibInfo.File = "<stdlib>/std.oak"
	stdlibInfo.Package = "std"

	all := []*diagnostic.Diagnostic{rich, hint, legacyEmbedded, manifestErr, stdlibInfo}

	mainOut := lspDiagnostics(all, mainPath, dir, true)
	if len(mainOut) != 4 {
		t.Fatalf("mainOut count = %d, want 4: %v", len(mainOut), mainOut)
	}
	// Check rich diagnostic.
	if got := fmt.Sprint(mainOut[0]["message"]); !strings.Contains(got, "conflicting view") ||
		!strings.Contains(got, "cannot take view here") ||
		!strings.Contains(got, "note: views and spans cannot overlap") ||
		!strings.Contains(got, "help: finish using w before taking a view") {
		t.Fatalf("rich message = %q", got)
	}
	if desc, _ := mainOut[0]["codeDescription"].(map[string]string); desc["href"] != "https://oak.example/codes/OAK-B0104" {
		t.Fatalf("codeDescription = %v", mainOut[0]["codeDescription"])
	}
	if tags, _ := mainOut[0]["tags"].([]int); len(tags) != 1 || tags[0] != int(diagnostic.TagUnnecessary) {
		t.Fatalf("tags = %v", mainOut[0]["tags"])
	}
	rel, _ := mainOut[0]["relatedInformation"].([]map[string]interface{})
	if len(rel) != 2 {
		t.Fatalf("relatedInformation len = %d, want 2: %v", len(rel), rel)
	}
	if loc := rel[0]["location"].(wireLocation); loc.URI != fileURI(mainPath) || loc.Range.Start.Line != 3 {
		t.Fatalf("secondary label relatedInformation = %+v", rel[0])
	}
	if loc := rel[1]["location"].(wireLocation); loc.URI != fileURI(helperPath) {
		t.Fatalf("explicit relatedInformation = %+v", rel[1])
	}
	// Check hint severity.
	if mainOut[1]["severity"] != 4 {
		t.Fatalf("hint severity = %v, want 4", mainOut[1]["severity"])
	}
	// Check legacy embedded file prefix stripped.
	if got := fmt.Sprint(mainOut[2]["message"]); got != "package foo has no member Bar" {
		t.Fatalf("legacy embedded message = %q, want prefix stripped", got)
	}
	// Check manifest error routed to first open document only.
	if mainOut[3]["code"] != "OAK-M0112" {
		t.Fatalf("manifest error = %v", mainOut[3])
	}

	// Second open document in the same multi-file directory must NOT receive
	// main.oak's diagnostics, manifest duplicates, or stdlib diagnostics.
	helperOut := lspDiagnostics(all, helperPath, dir, false)
	if len(helperOut) != 0 {
		t.Fatalf("helperOut must be empty, got %v", helperOut)
	}
}
