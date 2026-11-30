package server

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"time"
	"unicode/utf8"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/fmtcmd"
	"github.com/SCKelemen/oak/lsp"
)

// hoverMarkdown extracts the decoded contents.value string from a hover reply
// so assertions see unescaped characters like `->` rather than `\u003e`.
func hoverMarkdown(t *testing.T, raw json.RawMessage) string {
	t.Helper()
	var h struct {
		Contents struct {
			Value string `json:"value"`
		} `json:"contents"`
	}
	if err := json.Unmarshal(raw, &h); err != nil {
		t.Fatalf("unmarshal hover %s: %v", raw, err)
	}
	return h.Contents.Value
}

func TestTruncatePreservesValidUTF8(t *testing.T) {
	cases := []struct {
		in    string
		limit int
		want  string
	}{
		{"hello", 10, "hello"},
		{"hello", 5, "hello"},
		{"hello", 3, "hel…"},
		{"αβγδε", 3, "αβγ…"},
		{"😀😁😂😃", 2, "😀😁…"},
		{"a😀b", 2, "a😀…"},
		{"", 0, ""},
		{"abc", 0, "…"},
	}
	for _, tc := range cases {
		got := truncate(tc.in, tc.limit)
		if !utf8.ValidString(got) {
			t.Errorf("truncate(%q, %d) produced invalid UTF-8: %q", tc.in, tc.limit, got)
		}
		if got != tc.want {
			t.Errorf("truncate(%q, %d) = %q, want %q", tc.in, tc.limit, got, tc.want)
		}
	}
}

func TestHoverNilDeclarationVariantsDoNotCrash(t *testing.T) {
	root := t.TempDir()
	path := filepath.Join(root, "main.oak")
	// Finding 2a triggers: untyped top-level, untyped local, stray '=' before
	// theorem, and a long multi-byte UTF-8 initializer exercising truncate.
	source := strings.Join([]string{
		"a := (x: u8)",
		"t := theorem (x: u8) { x == x }",
		`long_utf8 := "` + strings.Repeat("α😀", 40) + `"`,
		"",
		"main: (): i32 = {",
		"  b := (y: u8)",
		"  0",
		"}",
		"",
	}, "\n")
	writeFile(t, path, source)
	uri := fileURI(path)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source},
	})
	c.awaitDiagnostics(uri)

	for _, pos := range []lsp.Position{
		{Line: 0, Character: 0},
		{Line: 1, Character: 0},
		{Line: 2, Character: 1},
		{Line: 5, Character: 2},
	} {
		raw := c.request("textDocument/hover", map[string]interface{}{
			"textDocument": map[string]string{"uri": uri},
			"position":     pos,
		})
		if !utf8.Valid(raw) {
			t.Fatalf("hover at %+v returned invalid UTF-8: %q", pos, raw)
		}
	}
}

func TestTestFilesAreCheckedAndHovered(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/mf2\noak 0.1.0\n")
	mainPath := filepath.Join(root, "main.oak")
	testPath := filepath.Join(root, "main_test.oak")

	mainSrc := "package main\n\nhelper: (): i32 = 42\n\nmain: (): i32 = helper()\n"
	testClean := "package main\n\nimport(testing)\n\nTestHelper: (): () {\n  test_check(helper() == 42, u32(1))\n}\n"
	testBroken := "package main\n\nimport(testing)\n\nTestHelper: (): () {\n  bad: i32 = true\n  test_check(helper() == bad, u32(1))\n}\n"

	writeFile(t, mainPath, mainSrc)
	writeFile(t, testPath, testClean)
	mainURI := fileURI(mainPath)
	testURI := fileURI(testPath)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})

	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": mainURI, "languageId": "oak", "version": 1, "text": mainSrc},
	})
	if diags := c.awaitDiagnostics(mainURI); len(diags) != 0 {
		t.Fatalf("clean main.oak diagnostics = %v", diags)
	}
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": testURI, "languageId": "oak", "version": 1, "text": testClean},
	})
	published := c.awaitDiagnosticsMap(mainURI, testURI)
	if len(published[mainURI]) != 0 || len(published[testURI]) != 0 {
		t.Fatalf("clean test package diagnostics = %v", published)
	}

	// Hover on test_check and helper inside main_test.oak must return checked types.
	hoverCheck := hoverMarkdown(t, c.request("textDocument/hover", map[string]interface{}{
		"textDocument": map[string]string{"uri": testURI},
		"position":     lsp.Position{Line: 5, Character: 4},
	}))
	if !strings.Contains(hoverCheck, "test_check") || !strings.Contains(hoverCheck, "Bool") {
		t.Fatalf("hover test_check = %q, want checked signature containing Bool", hoverCheck)
	}
	hoverHelper := hoverMarkdown(t, c.request("textDocument/hover", map[string]interface{}{
		"textDocument": map[string]string{"uri": testURI},
		"position":     lsp.Position{Line: 5, Character: 14},
	}))
	if !strings.Contains(hoverHelper, "helper: fn() -> i32") {
		t.Fatalf("hover helper in test file = %q, want checked type", hoverHelper)
	}

	// Inject a type error into main_test.oak (unsaved) -> OAK-T1101 on main_test.oak,
	// while main.oak stays clean.
	c.notify("textDocument/didChange", map[string]interface{}{
		"textDocument":   map[string]interface{}{"uri": testURI, "version": 2},
		"contentChanges": []map[string]interface{}{{"text": testBroken}},
	})
	published = c.awaitDiagnosticsMap(mainURI, testURI)
	if len(published[mainURI]) != 0 {
		t.Fatalf("clean main.oak got unexpected diagnostics: %v", published[mainURI])
	}
	testDiags := published[testURI]
	if len(testDiags) == 0 {
		t.Fatal("broken main_test.oak must publish diagnostics")
	}
	foundTypeErr := false
	for _, d := range testDiags {
		if d["code"] == "OAK-T1101" {
			start := d["range"].(map[string]interface{})["start"].(map[string]interface{})
			if start["line"] == float64(5) {
				foundTypeErr = true
			}
		}
	}
	if !foundTypeErr {
		t.Fatalf("expected OAK-T1101 on line 5 of main_test.oak, got %v", testDiags)
	}

	// Fix main_test.oak -> clears cleanly.
	c.notify("textDocument/didChange", map[string]interface{}{
		"textDocument":   map[string]interface{}{"uri": testURI, "version": 3},
		"contentChanges": []map[string]interface{}{{"text": testClean}},
	})
	published = c.awaitDiagnosticsMap(mainURI, testURI)
	if len(published[mainURI]) != 0 || len(published[testURI]) != 0 {
		t.Fatalf("fixed test file must clear diagnostics: %v", published)
	}
}

func TestFlatDirectoryFallback(t *testing.T) {
	t.Run("stdlib_style_package_imports", func(t *testing.T) {
		dir := t.TempDir()
		alphaPath := filepath.Join(dir, "alpha.oak")
		betaPath := filepath.Join(dir, "beta.oak")

		alphaClean := strings.Join([]string{
			"package alpha",
			"",
			`import("bytes")`,
			"",
			"pub check_fit: (n: u32): Bool = bytes.range_fits(n, u32(0), u32(1))",
			"",
		}, "\n")
		alphaBroken := strings.Replace(alphaClean, "): Bool =", "): u32 =", 1)
		betaSrc := "package beta\n\npub answer: (): i32 = 42\n"

		writeFile(t, alphaPath, alphaClean)
		writeFile(t, betaPath, betaSrc)
		alphaURI := fileURI(alphaPath)

		c := startServer(t)
		c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
		c.notify("initialized", map[string]interface{}{})

		c.notify("textDocument/didOpen", map[string]interface{}{
			"textDocument": map[string]interface{}{"uri": alphaURI, "languageId": "oak", "version": 1, "text": alphaClean},
		})
		if diags := c.awaitDiagnostics(alphaURI); len(diags) != 0 {
			t.Fatalf("clean file in flat directory must have no diagnostics: %v", diags)
		}

		// Hover must use the per-file checked model (showing fn(u32) -> Bool).
		hover := hoverMarkdown(t, c.request("textDocument/hover", map[string]interface{}{
			"textDocument": map[string]string{"uri": alphaURI},
			"position":     lsp.Position{Line: 4, Character: 5},
		}))
		if !strings.Contains(hover, "check_fit: fn(u32) -> Bool") {
			t.Fatalf("hover in flat directory = %q, want checked signature", hover)
		}

		// Inject a type error -> OAK-T1101 on line 4.
		c.notify("textDocument/didChange", map[string]interface{}{
			"textDocument":   map[string]interface{}{"uri": alphaURI, "version": 2},
			"contentChanges": []map[string]interface{}{{"text": alphaBroken}},
		})
		diags := c.awaitDiagnostics(alphaURI)
		if len(diags) == 0 || diags[0]["code"] != "OAK-T1101" {
			t.Fatalf("broken file in flat directory diagnostics = %v, want OAK-T1101", diags)
		}
		if line := diags[0]["range"].(map[string]interface{})["start"].(map[string]interface{})["line"]; line != float64(4) {
			t.Fatalf("diagnostic line = %v, want 4", line)
		}

		// Fix -> clears cleanly.
		c.notify("textDocument/didChange", map[string]interface{}{
			"textDocument":   map[string]interface{}{"uri": alphaURI, "version": 3},
			"contentChanges": []map[string]interface{}{{"text": alphaClean}},
		})
		if diags := c.awaitDiagnostics(alphaURI); len(diags) != 0 {
			t.Fatalf("fixed file in flat directory must clear diagnostics: %v", diags)
		}
	})

	t.Run("examples_flat_dir_stdlib_ring", func(t *testing.T) {
		repoRoot, err := filepath.Abs(filepath.Join("..", ".."))
		if err != nil {
			t.Fatal(err)
		}
		ringBytes, err := os.ReadFile(filepath.Join(repoRoot, "examples", "stdlib_ring.oak"))
		if err != nil {
			t.Fatalf("read examples/stdlib_ring.oak: %v", err)
		}
		recBytes, err := os.ReadFile(filepath.Join(repoRoot, "examples", "record_composition.oak"))
		if err != nil {
			t.Fatalf("read examples/record_composition.oak: %v", err)
		}

		flatDir := t.TempDir()
		ringPath := filepath.Join(flatDir, "stdlib_ring.oak")
		writeFile(t, ringPath, string(ringBytes))
		writeFile(t, filepath.Join(flatDir, "record_composition.oak"), string(recBytes))
		ringURI := fileURI(ringPath)

		c := startServer(t)
		c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
		c.notify("initialized", map[string]interface{}{})

		// Clean open: zero diagnostics (no OAK-M0103 and no spliced stdlib diagnostics).
		c.notify("textDocument/didOpen", map[string]interface{}{
			"textDocument": map[string]interface{}{"uri": ringURI, "languageId": "oak", "version": 1, "text": string(ringBytes)},
		})
		if diags := c.awaitDiagnostics(ringURI); len(diags) != 0 {
			t.Fatalf("clean examples/stdlib_ring.oak in flat dir got diagnostics: %v", diags)
		}
		hover := hoverMarkdown(t, c.request("textDocument/hover", map[string]interface{}{
			"textDocument": map[string]string{"uri": ringURI},
			"position":     lsp.Position{Line: 2, Character: 1},
		}))
		if !strings.Contains(hover, "main: fn() -> i32") {
			t.Fatalf("hover main in examples/stdlib_ring.oak = %q, want checked type", hover)
		}

		// Inject a type error at the end of stdlib_ring.oak.
		brokenLine := strings.Count(string(ringBytes), "\n")
		brokenText := string(ringBytes) + "broken_fn: (): i32 = true\n"
		c.notify("textDocument/didChange", map[string]interface{}{
			"textDocument":   map[string]interface{}{"uri": ringURI, "version": 2},
			"contentChanges": []map[string]interface{}{{"text": brokenText}},
		})
		diags := c.awaitDiagnostics(ringURI)
		found := false
		for _, d := range diags {
			if d["code"] == "OAK-T1101" {
				start := d["range"].(map[string]interface{})["start"].(map[string]interface{})
				if start["line"] == float64(brokenLine) {
					found = true
				}
			}
		}
		if !found {
			t.Fatalf("expected OAK-T1101 at line %d on examples/stdlib_ring.oak, got %v", brokenLine, diags)
		}
	})
}

func TestUnopenedWorkspaceDiagnosticsAndWatchedFiles(t *testing.T) {
	root := t.TempDir()
	modPath := filepath.Join(root, "oak.mod")
	mainPath := filepath.Join(root, "main.oak")
	utilPath := filepath.Join(root, "util.oak")
	geoPath := filepath.Join(root, "geo", "geo.oak")

	modGood := "module example.com/mf\noak 0.1.0\n"
	modBad := "modul example.com/mf\n"
	mainSrc := "package main\n\ngeo := import(\"example.com/mf/geo\")\n\nmain: (): i32 = geo.make(1) + util_val()\n"
	utilClean := "package main\n\nutil_val: (): i32 = 2\n"
	utilBroken := "package main\n\nutil_val: (): i32 = true\n"
	geoClean := "package geo\n\npub make: (x: i32): i32 = x + 1\n"
	geoTypeErr := "package geo\n\npub make: (x: i32): i32 = true\n"
	geoSyntaxErr := "package geo\n\npub make: (x: i32): i32 = x +\n"

	writeFile(t, modPath, modGood)
	writeFile(t, mainPath, mainSrc)
	writeFile(t, utilPath, utilBroken) // broken unopened sibling
	writeFile(t, geoPath, geoClean)

	mainURI := fileURI(mainPath)
	utilURI := fileURI(utilPath)
	geoURI := fileURI(geoPath)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})

	// 1. Open ONLY main.oak while unopened sibling util.oak has a type error.
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": mainURI, "languageId": "oak", "version": 1, "text": mainSrc},
	})
	published := c.awaitDiagnosticsMap(utilURI, mainURI)
	if len(published[utilURI]) == 0 || published[utilURI][0]["code"] != "OAK-T1101" {
		t.Fatalf("unopened sibling util.oak diagnostics = %v, want OAK-T1101", published[utilURI])
	}

	// Fix util.oak on disk and send workspace/didChangeWatchedFiles -> util.oak clears!
	writeFile(t, utilPath, utilClean)
	c.notify("workspace/didChangeWatchedFiles", map[string]interface{}{
		"changes": []map[string]interface{}{{"uri": utilURI, "type": 2}},
	})
	published = c.awaitDiagnosticsMap(utilURI, mainURI)
	if len(published[utilURI]) != 0 || len(published[mainURI]) != 0 {
		t.Fatalf("after fixing util.oak via watched files: util=%v main=%v", published[utilURI], published[mainURI])
	}

	// 2. Introduce type error in unopened dependency geo/geo.oak -> published on geoURI!
	writeFile(t, geoPath, geoTypeErr)
	c.notify("workspace/didChangeWatchedFiles", map[string]interface{}{
		"changes": []map[string]interface{}{{"uri": geoURI, "type": 2}},
	})
	published = c.awaitDiagnosticsMap(geoURI, mainURI)
	if len(published[geoURI]) == 0 || published[geoURI][0]["code"] != "OAK-T1101" {
		t.Fatalf("unopened dependency geo.oak type error = %v, want OAK-T1101", published[geoURI])
	}

	// 3. Introduce syntax error in unopened dependency geo/geo.oak -> OAK-P1xxx on geoURI!
	writeFile(t, geoPath, geoSyntaxErr)
	c.notify("workspace/didChangeWatchedFiles", map[string]interface{}{
		"changes": []map[string]interface{}{{"uri": geoURI, "type": 2}},
	})
	published = c.awaitDiagnosticsMap(geoURI, mainURI)
	if len(published[geoURI]) == 0 || !strings.HasPrefix(fmt.Sprint(published[geoURI][0]["code"]), "OAK-P1") {
		t.Fatalf("unopened dependency geo.oak syntax error = %v, want OAK-P1xxx", published[geoURI])
	}

	// Fix geo/geo.oak on disk -> geoURI clears!
	writeFile(t, geoPath, geoClean)
	c.notify("workspace/didChangeWatchedFiles", map[string]interface{}{
		"changes": []map[string]interface{}{{"uri": geoURI, "type": 2}},
	})
	published = c.awaitDiagnosticsMap(geoURI, mainURI)
	if len(published[geoURI]) != 0 || len(published[mainURI]) != 0 {
		t.Fatalf("after fixing geo.oak: geo=%v main=%v", published[geoURI], published[mainURI])
	}

	// 4. Break oak.mod -> OAK-M0112 published on open main.oak; fixing clears it!
	writeFile(t, modPath, modBad)
	c.notify("workspace/didChangeWatchedFiles", map[string]interface{}{
		"changes": []map[string]interface{}{{"uri": fileURI(modPath), "type": 2}},
	})
	diags := c.awaitDiagnostics(mainURI)
	if len(diags) == 0 || diags[0]["code"] != "OAK-M0112" {
		t.Fatalf("broken oak.mod diagnostics = %v, want OAK-M0112", diags)
	}
	writeFile(t, modPath, modGood)
	c.notify("workspace/didChangeWatchedFiles", map[string]interface{}{
		"changes": []map[string]interface{}{{"uri": fileURI(modPath), "type": 2}},
	})
	if diags := c.awaitDiagnostics(mainURI); len(diags) != 0 {
		t.Fatalf("fixed oak.mod must clear diagnostics, got %v", diags)
	}
}

func TestCrossPackageStalenessOnEditSaveAndClose(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/stale\noak 0.1.0\n")
	geoPath := filepath.Join(root, "geo", "geo.oak")
	mainPath := filepath.Join(root, "main.oak")

	geoClean := "package geo\n\npub make: (x: i32): i32 = x + 1\n"
	geoChangedSig := "package geo\n\npub make: (x: Bool): i32 = 1\n"
	mainSrc := "package main\n\ngeo := import(\"example.com/stale/geo\")\n\nmain: (): i32 = geo.make(10)\n"

	writeFile(t, geoPath, geoClean)
	writeFile(t, mainPath, mainSrc)
	geoURI := fileURI(geoPath)
	mainURI := fileURI(mainPath)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})

	// Open both packages cleanly.
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": geoURI, "languageId": "oak", "version": 1, "text": geoClean},
	})
	if diags := c.awaitDiagnostics(geoURI); len(diags) != 0 {
		t.Fatalf("clean geo.oak diagnostics = %v", diags)
	}
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": mainURI, "languageId": "oak", "version": 1, "text": mainSrc},
	})
	if diags := c.awaitDiagnostics(mainURI); len(diags) != 0 {
		t.Fatalf("clean main.oak diagnostics = %v", diags)
	}

	// 1. Breaking edit to geo.oak (unsaved) must immediately refresh main.oak!
	c.notify("textDocument/didChange", map[string]interface{}{
		"textDocument":   map[string]interface{}{"uri": geoURI, "version": 2},
		"contentChanges": []map[string]interface{}{{"text": geoChangedSig}},
	})
	published := c.awaitDiagnosticsMap(geoURI, mainURI)
	if len(published[geoURI]) != 0 {
		t.Fatalf("geo.oak itself is valid, got %v", published[geoURI])
	}
	if len(published[mainURI]) == 0 {
		t.Fatal("breaking edit to geo.oak must immediately publish error on open main.oak")
	}

	// 2. Closing geo.oak without saving discards its unsaved buffer and must
	// immediately refresh main.oak back to clean (matching geo.oak on disk)!
	c.notify("textDocument/didClose", map[string]interface{}{
		"textDocument": map[string]string{"uri": geoURI},
	})
	published = c.awaitDiagnosticsMap(geoURI, mainURI)
	if len(published[geoURI]) != 0 {
		t.Fatalf("closing geo.oak must clear its diagnostics: %v", published[geoURI])
	}
	if len(published[mainURI]) != 0 {
		t.Fatalf("closing unsaved geo.oak must immediately clear stale errors on main.oak: %v", published[mainURI])
	}

	// 3. Re-open geo.oak, save a breaking version to disk + didSave -> main.oak refreshes!
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": geoURI, "languageId": "oak", "version": 1, "text": geoClean},
	})
	_ = c.awaitDiagnostics(geoURI)
	writeFile(t, geoPath, geoChangedSig)
	c.notify("textDocument/didSave", map[string]interface{}{
		"textDocument": map[string]string{"uri": geoURI},
		"text":         geoChangedSig,
	})
	published = c.awaitDiagnosticsMap(geoURI, mainURI)
	if len(published[mainURI]) == 0 {
		t.Fatal("didSave on geo.oak must immediately refresh main.oak with error")
	}
}

func TestDidCloseEvictsDirectoryCaches(t *testing.T) {
	var out bytes.Buffer
	s := newServer(strings.NewReader(""), &out, io.Discard)
	s.initialized = true

	// Set up a normal package dir (two files) and a flat dir (two disagreeing files).
	pkgDir := t.TempDir()
	writeFile(t, filepath.Join(pkgDir, "oak.mod"), "module example.com/evict\n")
	p1 := filepath.Join(pkgDir, "main.oak")
	p2 := filepath.Join(pkgDir, "helper.oak")
	src1 := "package main\n\nmain: (): i32 = helper()\n"
	src2 := "package main\n\nhelper: (): i32 = 1\n"
	writeFile(t, p1, src1)
	writeFile(t, p2, src2)

	flatDir := t.TempDir()
	f1 := filepath.Join(flatDir, "a.oak")
	f2 := filepath.Join(flatDir, "b.oak")
	fsrc1 := "package alpha\n\npub fa: (): i32 = 1\n"
	fsrc2 := "package beta\n\npub fb: (): i32 = 2\n"
	writeFile(t, f1, fsrc1)
	writeFile(t, f2, fsrc2)

	v1 := 1
	s.didOpen(p1, fileURI(p1), &v1, src1)
	s.didOpen(p2, fileURI(p2), &v1, src2)
	s.didOpen(f1, fileURI(f1), &v1, fsrc1)

	if s.models[pkgDir] == nil || s.checked[pkgDir] == nil {
		t.Fatal("expected pkgDir models and checked caches to be populated")
	}
	if s.fileModels[f1] == nil || s.fileChecked[f1] == nil {
		t.Fatal("expected flatDir per-file caches to be populated")
	}

	// Closing p1 leaves p2 open in pkgDir -> pkgDir cache remains.
	s.didClose(p1, fileURI(p1))
	if s.models[pkgDir] == nil || s.checked[pkgDir] == nil {
		t.Fatal("pkgDir cache must remain while p2 is still open")
	}

	// Closing p2 evicts pkgDir caches completely.
	s.didClose(p2, fileURI(p2))
	if _, ok := s.models[pkgDir]; ok {
		t.Fatal("pkgDir entry in s.models must be evicted after last doc closes")
	}
	if _, ok := s.checked[pkgDir]; ok {
		t.Fatal("pkgDir entry in s.checked must be evicted after last doc closes")
	}

	// Closing f1 evicts flatDir models, checked, and per-file caches.
	s.didClose(f1, fileURI(f1))
	if len(s.docs) != 0 || len(s.models) != 0 || len(s.checked) != 0 ||
		len(s.fileModels) != 0 || len(s.fileChecked) != 0 ||
		len(s.docVersions) != 0 || len(s.docURIs) != 0 || len(s.publishedFiles) != 0 {
		t.Fatalf("expected all caches empty after closing all docs: docs=%d models=%d checked=%d fileModels=%d fileChecked=%d versions=%d uris=%d published=%d",
			len(s.docs), len(s.models), len(s.checked), len(s.fileModels), len(s.fileChecked), len(s.docVersions), len(s.docURIs), len(s.publishedFiles))
	}
}

func TestHostileSiblingFileGuards(t *testing.T) {
	mainSrc := "package main\n\nmain: (): i32 = 42\n"

	cases := []struct {
		name     string
		setup    func(t *testing.T, dir string)
		wantText string
	}{
		{
			name: "fifo_oak",
			setup: func(t *testing.T, dir string) {
				if err := syscall.Mkfifo(filepath.Join(dir, "pipe.oak"), 0o600); err != nil {
					t.Skipf("mkfifo unsupported: %v", err)
				}
			},
			wantText: "pipe.oak",
		},
		{
			name: "dev_zero_symlink",
			setup: func(t *testing.T, dir string) {
				if _, err := os.Stat("/dev/zero"); err != nil {
					t.Skip("/dev/zero unavailable")
				}
				if err := os.Symlink("/dev/zero", filepath.Join(dir, "zero.oak")); err != nil {
					t.Fatal(err)
				}
			},
			wantText: "zero.oak",
		},
		{
			name: "symlink_loop",
			setup: func(t *testing.T, dir string) {
				if err := os.Symlink("loop.oak", filepath.Join(dir, "loop.oak")); err != nil {
					t.Fatal(err)
				}
			},
			wantText: "loop.oak",
		},
		{
			name: "oversized_oak",
			setup: func(t *testing.T, dir string) {
				bigPath := filepath.Join(dir, "huge.oak")
				f, err := os.Create(bigPath)
				if err != nil {
					t.Fatal(err)
				}
				if err := f.Truncate(MaxSourceBytes + 1); err != nil {
					f.Close()
					t.Fatal(err)
				}
				if err := f.Close(); err != nil {
					t.Fatal(err)
				}
			},
			wantText: "huge.oak",
		},
		{
			name: "fifo_oakasm",
			setup: func(t *testing.T, dir string) {
				if err := syscall.Mkfifo(filepath.Join(dir, "pipe.oakasm"), 0o600); err != nil {
					t.Skipf("mkfifo unsupported: %v", err)
				}
			},
			wantText: "pipe.oakasm",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			writeFile(t, filepath.Join(dir, "oak.mod"), "module example.com/hostile\n")
			mainPath := filepath.Join(dir, "main.oak")
			writeFile(t, mainPath, mainSrc)
			tc.setup(t, dir)
			uri := fileURI(mainPath)

			c := startServer(t)
			c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
			c.notify("initialized", map[string]interface{}{})

			start := time.Now()
			c.notify("textDocument/didOpen", map[string]interface{}{
				"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": mainSrc},
			})
			diags := c.awaitDiagnostics(uri)
			if elapsed := time.Since(start); elapsed > 2*time.Second {
				t.Fatalf("guard took %v, expected < 2s", elapsed)
			}
			if len(diags) != 1 || diags[0]["severity"] != float64(1) {
				t.Fatalf("expected 1 error diagnostic, got %v", diags)
			}
			if msg := fmt.Sprint(diags[0]["message"]); !strings.Contains(msg, tc.wantText) {
				t.Fatalf("diagnostic message = %q, want mention of %q", msg, tc.wantText)
			}

			// Server must remain responsive to hover and definition (even though
			// definition scans sibling .oak files!).
			hover := c.request("textDocument/hover", map[string]interface{}{
				"textDocument": map[string]string{"uri": uri},
				"position":     lsp.Position{Line: 2, Character: 1},
			})
			if !strings.Contains(string(hover), "main") {
				t.Fatalf("hover after hostile sibling = %s", hover)
			}
			_ = c.request("textDocument/definition", map[string]interface{}{
				"textDocument": map[string]string{"uri": uri},
				"position":     lsp.Position{Line: 2, Character: 1},
			})
		})
	}
}

func TestOutOfRangeAndStdlibFilelessDiagnosticsNeverPublished(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "main.oak")
	text := "import(std)\n\nf: (): i32 = 1\n\nmain: (): i32 = f()\n"
	writeFile(t, path, text)

	outOfRange := diagnostic.NewInformation(
		lsp.Range{Start: lsp.Position{Line: 3579, Character: 10}, End: lsp.Position{Line: 3579, Character: 20}},
		"typechecker",
		"unsigned + wraps",
	)
	outOfRange.Code = "OAK-T0701"

	stdlibFile := diagnostic.NewInformation(
		lsp.Range{Start: lsp.Position{Line: 2, Character: 0}, End: lsp.Position{Line: 2, Character: 5}},
		"typechecker",
		"stdlib warning",
	)
	stdlibFile.File = "<stdlib>/json.oak"
	stdlibFile.Code = "OAK-T0701"

	inRange := diagnostic.NewDiagnosticWithCode(
		lsp.Range{Start: lsp.Position{Line: 2, Character: 0}, End: lsp.Position{Line: 2, Character: 5}},
		"typechecker",
		"OAK-T1101",
		"real user error",
	)

	got := lspDiagnosticsForDoc([]*diagnostic.Diagnostic{outOfRange, stdlibFile, inRange}, path, dir, text, true, fileURI)
	if len(got) != 1 || got[0]["code"] != "OAK-T1101" {
		t.Fatalf("lspDiagnosticsForDoc = %v, want only the 1 in-range user diagnostic", got)
	}
}

func TestDocumentFormatting(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/fmt\n")
	path := filepath.Join(root, "main.oak")

	// Messy whitespace: CRLF, trailing spaces/tabs, 3 blank lines, no final newline,
	// and an astral emoji on the last line to test exact UTF-16 end position.
	messy := "package main\r\n\r\n\r\n\r\nmain: (): i32 = 42   \t\r\n// 😀 end  "
	canonical := string(fmtcmd.CanonicalWhitespace([]byte(messy)))
	unparseable := "package main\n\n\nmain: (): i32 = {   \n  x := \n"

	writeFile(t, path, messy)
	uri := fileURI(path)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})

	// 1. Messy valid file -> single full-document TextEdit with exact UTF-16 end.
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": messy},
	})
	_ = c.awaitDiagnostics(uri)

	raw := c.request("textDocument/formatting", map[string]interface{}{
		"textDocument": map[string]string{"uri": uri},
		"options":      map[string]interface{}{"tabSize": 2, "insertSpaces": true},
	})
	var edits []wireTextEdit
	if err := json.Unmarshal(raw, &edits); err != nil {
		t.Fatalf("unmarshal formatting edits: %v (%s)", err, raw)
	}
	if len(edits) != 1 {
		t.Fatalf("formatting edits = %v, want exactly 1 edit", edits)
	}
	// Last line is "// 😀 end  ": "// " (3) + "😀" (2) + " end  " (6) = 11 UTF-16 units on line 5.
	wantEnd := wirePosition{Line: 5, Character: 11}
	if edits[0].Range.Start != (wirePosition{Line: 0, Character: 0}) || edits[0].Range.End != wantEnd {
		t.Fatalf("edit range = %+v, want start={0,0} end=%+v", edits[0].Range, wantEnd)
	}
	if edits[0].NewText != canonical {
		t.Fatalf("edit newText = %q, want %q", edits[0].NewText, canonical)
	}
	applied, ok := applyRangeEdit(messy, edits[0].Range, edits[0].NewText)
	if !ok || applied != canonical {
		t.Fatalf("applying edit produced %q (ok=%v), want %q", applied, ok, canonical)
	}

	// 2. Already canonical file -> empty edit array [].
	c.notify("textDocument/didChange", map[string]interface{}{
		"textDocument":   map[string]interface{}{"uri": uri, "version": 2},
		"contentChanges": []map[string]interface{}{{"text": canonical}},
	})
	_ = c.awaitDiagnostics(uri)
	raw = c.request("textDocument/formatting", map[string]interface{}{
		"textDocument": map[string]string{"uri": uri},
		"options":      map[string]interface{}{"tabSize": 2, "insertSpaces": true},
	})
	if string(raw) != "[]" {
		t.Fatalf("canonical formatting = %s, want []", raw)
	}

	// 3. Unparseable file with messy whitespace -> refuses rewrite and returns [].
	c.notify("textDocument/didChange", map[string]interface{}{
		"textDocument":   map[string]interface{}{"uri": uri, "version": 3},
		"contentChanges": []map[string]interface{}{{"text": unparseable}},
	})
	_ = c.awaitDiagnostics(uri)
	raw = c.request("textDocument/formatting", map[string]interface{}{
		"textDocument": map[string]string{"uri": uri},
		"options":      map[string]interface{}{"tabSize": 2, "insertSpaces": true},
	})
	if string(raw) != "[]" {
		t.Fatalf("unparseable formatting = %s, want []", raw)
	}
}

func TestLayoutAwareSymbolsHoverAndDefinition(t *testing.T) {
	dir := t.TempDir()
	writeFile(t, filepath.Join(dir, "oak.mod"), "module example.com/layouttest\n")

	layoutSrc := strings.Join([]string{
		"package main",
		"",
		"twice: (v: i32): i32",
		"  v * 2",
		"",
		"count: (n: i32): i32",
		"  total: i32 = 0",
		"  i: i32 = 0",
		"  while i < n",
		"    total = total + i",
		"    i = i + 1",
		"  total",
		"",
		"main: (): i32",
		"  k: i32 = count(5)",
		"  twice(k)",
		"",
	}, "\n")

	bracedSrc := strings.Join([]string{
		"package main",
		"",
		"twice: (v: i32): i32 = v * 2",
		"",
		"count: (n: i32): i32 {",
		"  total: i32 = 0",
		"  i: i32 = 0",
		"  while i < n {",
		"    total = total + i",
		"    i = i + 1",
		"  }",
		"  total",
		"}",
		"",
		"main: (): i32 {",
		"  k: i32 = count(5)",
		"  twice(k)",
		"}",
		"",
	}, "\n")

	layoutPath := filepath.Join(dir, "main.oak")
	writeFile(t, layoutPath, layoutSrc)
	layoutURI := fileURI(layoutPath)

	bracedDir := t.TempDir()
	writeFile(t, filepath.Join(bracedDir, "oak.mod"), "module example.com/bracedtest\n")
	bracedPath := filepath.Join(bracedDir, "main.oak")
	writeFile(t, bracedPath, bracedSrc)
	bracedURI := fileURI(bracedPath)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})

	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": layoutURI, "languageId": "oak", "version": 1, "text": layoutSrc},
	})
	if diags := c.awaitDiagnostics(layoutURI); len(diags) != 0 {
		t.Fatalf("layout document diagnostics = %v", diags)
	}
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": bracedURI, "languageId": "oak", "version": 1, "text": bracedSrc},
	})
	if diags := c.awaitDiagnostics(bracedURI); len(diags) != 0 {
		t.Fatalf("braced document diagnostics = %v", diags)
	}

	type sym struct {
		Name  string    `json:"name"`
		Kind  int       `json:"kind"`
		Range wireRange `json:"range"`
	}
	var layoutSyms, bracedSyms []sym
	if err := json.Unmarshal(c.request("textDocument/documentSymbol", map[string]interface{}{"textDocument": map[string]string{"uri": layoutURI}}), &layoutSyms); err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(c.request("textDocument/documentSymbol", map[string]interface{}{"textDocument": map[string]string{"uri": bracedURI}}), &bracedSyms); err != nil {
		t.Fatal(err)
	}
	if len(layoutSyms) != 3 || len(bracedSyms) != 3 {
		t.Fatalf("symbols mismatch: layout=%+v braced=%+v", layoutSyms, bracedSyms)
	}
	for i := range layoutSyms {
		if layoutSyms[i].Name != bracedSyms[i].Name || layoutSyms[i].Kind != bracedSyms[i].Kind {
			t.Fatalf("symbol %d mismatch: layout=%+v braced=%+v", i, layoutSyms[i], bracedSyms[i])
		}
		if i > 0 && layoutSyms[i-1].Range.End.Line >= layoutSyms[i].Range.Start.Line {
			t.Fatalf("layout symbol %d range overlaps next: %+v vs %+v", i-1, layoutSyms[i-1], layoutSyms[i])
		}
	}

	// Hover and definition on parameter `n` inside `while i < n` (line 8, col 12)
	// and local `total` (line 11, col 2).
	hoverN := c.request("textDocument/hover", map[string]interface{}{
		"textDocument": map[string]string{"uri": layoutURI},
		"position":     lsp.Position{Line: 8, Character: 12},
	})
	if !strings.Contains(string(hoverN), "n: i32 (parameter)") {
		t.Fatalf("layout hover on parameter n = %s, want n: i32 (parameter)", hoverN)
	}
	defN := c.request("textDocument/definition", map[string]interface{}{
		"textDocument": map[string]string{"uri": layoutURI},
		"position":     lsp.Position{Line: 8, Character: 12},
	})
	var loc wireLocation
	if err := json.Unmarshal(defN, &loc); err != nil || loc.URI != layoutURI || loc.Range.Start.Line != 5 {
		t.Fatalf("layout definition on parameter n = %s (%v), want line 5", defN, err)
	}

	hoverTotal := c.request("textDocument/hover", map[string]interface{}{
		"textDocument": map[string]string{"uri": layoutURI},
		"position":     lsp.Position{Line: 11, Character: 2},
	})
	if !strings.Contains(string(hoverTotal), "total: i32") {
		t.Fatalf("layout hover on local total = %s, want total: i32", hoverTotal)
	}
	defTotal := c.request("textDocument/definition", map[string]interface{}{
		"textDocument": map[string]string{"uri": layoutURI},
		"position":     lsp.Position{Line: 11, Character: 2},
	})
	if err := json.Unmarshal(defTotal, &loc); err != nil || loc.URI != layoutURI || loc.Range.Start.Line != 6 {
		t.Fatalf("layout definition on local total = %s (%v), want line 6", defTotal, err)
	}
}

func TestSemanticTokensLinearOn8000MultilineComments(t *testing.T) {
	const commentCount = 8000
	var b strings.Builder
	b.Grow(commentCount*32 + 64)
	b.WriteString("package main\n")
	for i := 0; i < commentCount; i++ {
		b.WriteString("/* block comment\n   second line */\n")
	}
	b.WriteString("main: (): i32 = 0\n")

	s := newServer(strings.NewReader(""), io.Discard, io.Discard)
	path := "/virtual/comments.oak"
	s.docs[path] = b.String()

	start := time.Now()
	data := s.semanticTokens(path)
	elapsed := time.Since(start)

	if len(data)%5 != 0 {
		t.Fatalf("semantic token data length %d is not a multiple of 5", len(data))
	}
	commentTokens := 0
	for i := 0; i+4 < len(data); i += 5 {
		if data[i+2] == 0 {
			t.Fatalf("token %d has zero length", i/5)
		}
		if data[i+3] == tokComment {
			commentTokens++
		}
	}
	if commentTokens != commentCount {
		t.Fatalf("comment token count = %d, want %d", commentTokens, commentCount)
	}
	// Quadratic lineLength took ~3.5s without -race; linear pass takes ~10-40ms even under -race.
	if elapsed > 500*time.Millisecond {
		t.Fatalf("tokenizing %d multiline block comments took %v (want < 500ms)", commentCount, elapsed)
	}
	t.Logf("tokenized %d multiline block comments in %v", commentCount, elapsed)
}
