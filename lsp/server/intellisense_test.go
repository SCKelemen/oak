package server

import (
	"encoding/json"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/lsp"
)

func hoverText(t *testing.T, c *client, uri string, line, char int) string {
	t.Helper()
	raw := c.request("textDocument/hover", map[string]interface{}{
		"textDocument": map[string]string{"uri": uri},
		"position":     lsp.Position{Line: line, Character: char},
	})
	if string(raw) == "null" {
		return ""
	}
	var h struct {
		Contents struct {
			Kind  string `json:"kind"`
			Value string `json:"value"`
		} `json:"contents"`
	}
	if err := json.Unmarshal(raw, &h); err != nil {
		t.Fatalf("hover decode failed: %s (%v)", raw, err)
	}
	return h.Contents.Value
}

func defLocation(t *testing.T, c *client, uri string, line, char int) (lsp.Location, bool) {
	t.Helper()
	raw := c.request("textDocument/definition", map[string]interface{}{
		"textDocument": map[string]string{"uri": uri},
		"position":     lsp.Position{Line: line, Character: char},
	})
	if string(raw) == "null" {
		return lsp.Location{}, false
	}
	var loc lsp.Location
	if err := json.Unmarshal(raw, &loc); err != nil {
		t.Fatalf("definition decode failed: %s (%v)", raw, err)
	}
	return loc, true
}

// TestRichHoverAndMidEditResilience verifies LE-10 hover across:
// - inferred locals (decl site and use site, never an AST dump),
// - qualified imported members,
// - import aliases (both `alias := import(...)` and `import(".../pkg")`),
// - sum variants (`.Line(3)` and match arm `.Line(n)`),
// - record fields (`p.x` and cross-package `b.width`),
// - theorems (`theorem <name>(...): Bool`),
// - preceding `//` doc comments in Markdown,
// - checked types surviving a mid-edit error in another function!
func TestRichHoverAndMidEditResilience(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/hello\noak 0.1.0\n")
	writeFile(t, filepath.Join(root, "geometry", "point.oak"), strings.Join([]string{
		"package geometry",
		"",
		"// A 2D point.",
		"pub Point: type = struct {",
		"  // Horizontal coordinate.",
		"  x: i32,",
		"  y: i32,",
		"}",
		"",
		"// Constructs a new Point.",
		"pub make: (x: i32, y: i32): Point = Point { x: x, y: y }",
		"",
		"pub manhattan: (p: Point): i32 = p.x + p.y",
		"",
	}, "\n"))
	writeFile(t, filepath.Join(root, "geometry", "shape.oak"), strings.Join([]string{
		"package geometry",
		"",
		"// Geometric shapes.",
		"pub Shape: type = Dot | Line: i32",
		"",
		"pub length: (s: Shape): i32 = s ? .Dot => 0 | .Line(n) => n",
		"",
	}, "\n"))
	writeFile(t, filepath.Join(root, "counter", "counter.oak"), strings.Join([]string{
		"package counter",
		"",
		`import("example.com/hello/geometry")`,
		"",
		"pub scaled_length: (s: geometry.Shape): i32 = geometry.length(s) * 2",
		"",
	}, "\n"))

	mainPath := filepath.Join(root, "main.oak")
	source := strings.Join([]string{
		"package main",
		"",
		`geo := import("example.com/hello/geometry")`,
		`import("example.com/hello/counter")`,
		"",
		"// Addition commutes for u8.",
		"add_commutes: theorem (x: u8, y: u8) { x + y == y + x }",
		"",
		"// Entry point.",
		"main: (): i32 = {",
		"  p := geo.make(-20, 15)",
		"  a := geo.manhattan(p)",
		"  px := p.x",
		"  b := counter.scaled_length(.Line(3))",
		"  a + px + b",
		"}",
		"",
	}, "\n")
	writeFile(t, mainPath, source)
	uri := fileURI(mainPath)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source}})
	if diags := c.awaitDiagnostics(uri); len(diags) != 0 {
		t.Fatalf("clean project must compile without diagnostics: %v", diags)
	}

	assertHover := func(label string, line, char int, wantSubstrings ...string) string {
		t.Helper()
		got := hoverText(t, c, uri, line, char)
		for _, want := range wantSubstrings {
			if !strings.Contains(got, want) {
				t.Errorf("%s: hover = %q, want substring %q", label, got, want)
			}
		}
		return got
	}

	// 1. Inferred local `p` at declaration site (line 10, col 2) and use site (line 11, col 21).
	pDeclHover := assertHover("inferred local p decl", 10, 2, "p: example.com/hello/geometry.Point")
	if strings.Contains(pDeclHover, ":=") {
		t.Errorf("inferred local hover must not dump AST expression: %q", pDeclHover)
	}
	assertHover("inferred local p use", 11, strings.Index("  a := geo.manhattan(p)", "p"), "p: example.com/hello/geometry.Point")

	// 2. Qualified member `make` in `geo.make` (line 10) with doc comment!
	assertHover("qualified member geo.make", 10, strings.Index("  p := geo.make(-20, 15)", "make"),
		"make: fn(i32, i32) -> example.com/hello/geometry.Point", "Constructs a new Point.")

	// 3. Import aliases (`geo` at import & use site, `counter` at use site).
	assertHover("import alias geo decl", 2, 0, `import geo = "example.com/hello/geometry"`)
	assertHover("import alias geo use", 10, strings.Index("  p := geo.make(-20, 15)", "geo"), `import geo = "example.com/hello/geometry"`)
	assertHover("import alias counter use", 13, strings.Index("  b := counter.scaled_length(.Line(3))", "counter"), `import counter = "example.com/hello/counter"`)

	// 4. Record field `x` in `p.x` (line 12) with field doc comment!
	assertHover("record field p.x", 12, strings.Index("  px := p.x", ".x")+1, "x: i32", "Horizontal coordinate.")

	// 5. Sum variant `.Line` in `.Line(3)` (line 13).
	assertHover("variant .Line", 13, strings.Index("  b := counter.scaled_length(.Line(3))", "Line"), "Shape::Line(i32)")

	// 6. Theorem shows `theorem add_commutes(x: u8, y: u8): Bool` + doc comment (NOT plain `fn`).
	thmHover := assertHover("theorem hover", 6, 0, "theorem add_commutes(x: u8, y: u8): Bool", "Addition commutes for u8.")
	if strings.Contains(thmHover, "fn(") {
		t.Errorf("theorem hover must not display plain fn(...): %q", thmHover)
	}

	// 7. Function doc comment appears below signature.
	assertHover("main doc comment", 9, 0, "main:", "Entry point.")

	// 8. Mid-edit error in another function: hover STILL shows checked types from checkedModel!
	broken := source + "\nbroken_fn: (): i32 = true\n"
	c.notify("textDocument/didChange", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "version": 2}, "contentChanges": []map[string]interface{}{{"text": broken}}})
	if diags := c.awaitDiagnostics(uri); len(diags) == 0 {
		t.Fatal("broken_fn must produce a diagnostic")
	}
	pBroken := assertHover("mid-edit inferred local p", 10, 2, "p: example.com/hello/geometry.Point")
	if strings.Contains(pBroken, ":=") {
		t.Errorf("mid-edit hover on p must still show checked type, not AST dump: %q", pBroken)
	}
	assertHover("mid-edit geo.make", 10, strings.Index("  p := geo.make(-20, 15)", "make"),
		"make: fn(i32, i32) -> example.com/hello/geometry.Point")
	assertHover("mid-edit p.x", 12, strings.Index("  px := p.x", ".x")+1, "x: i32")
}

// TestCrossPackageFieldAndVariantDefinition verifies LE-10 go-to-definition for:
// - cross-package `alias.member` (same module + `replace` module + `vendor/` module),
// - record field `p.x` (same-package and cross-package struct),
// - sum variant `.Line` (cross-package and match pattern),
// - same-package declarations, parameters, and locals.
func TestCrossPackageFieldAndVariantDefinition(t *testing.T) {
	root := t.TempDir()
	extDir := filepath.Join(t.TempDir(), "extmod")
	writeFile(t, filepath.Join(extDir, "oak.mod"), "module example.com/ext\noak 0.1.0\n")
	extFile := filepath.Join(extDir, "ext.oak")
	writeFile(t, extFile, "package ext\n\npub bonus: (v: i32): i32 = v + 10\n")

	writeFile(t, filepath.Join(root, "oak.mod"), strings.Join([]string{
		"module example.com/app",
		"oak 0.1.0",
		"require example.com/ext 0.1.0",
		"replace example.com/ext => " + extDir,
		"",
	}, "\n"))

	pointPath := filepath.Join(root, "geometry", "point.oak")
	writeFile(t, pointPath, strings.Join([]string{
		"package geometry",
		"",
		"pub Point: type = struct { x: i32, y: i32 }",
		"",
		"pub make: (x: i32, y: i32): Point = Point { x: x, y: y }",
		"",
	}, "\n"))
	shapePath := filepath.Join(root, "geometry", "shape.oak")
	writeFile(t, shapePath, strings.Join([]string{
		"package geometry",
		"",
		"pub Shape: type = Dot | Line: i32",
		"",
		"pub length: (s: Shape): i32 = s ? .Dot => 0 | .Line(n) => n",
		"",
	}, "\n"))

	mainPath := filepath.Join(root, "main.oak")
	source := strings.Join([]string{
		"package main",
		"",
		`geo := import("example.com/app/geometry")`,
		`ext := import("example.com/ext")`,
		"",
		"LocalBox: type = struct { val: i32 }",
		"",
		"main: (): i32 = {",
		"  p := geo.make(1, 2)",
		"  lb := LocalBox { val: 3 }",
		"  a := p.x + lb.val",
		"  b := geo.length(.Line(4))",
		"  c := ext.bonus(a)",
		"  a + b + c",
		"}",
		"",
	}, "\n")
	writeFile(t, mainPath, source)
	uri := fileURI(mainPath)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source}})
	if diags := c.awaitDiagnostics(uri); len(diags) != 0 {
		t.Fatalf("clean compile failed: %v", diags)
	}

	// 1. Cross-package `geo.make` -> geometry/point.oak line 4.
	loc, ok := defLocation(t, c, uri, 8, strings.Index("  p := geo.make(1, 2)", "make"))
	if !ok || !strings.HasSuffix(loc.URI, "point.oak") || loc.Range.Start.Line != 4 {
		t.Fatalf("definition geo.make = %+v (ok=%v), want point.oak:4", loc, ok)
	}

	// 2. Replaced dependency `ext.bonus` -> extDir/ext.oak line 2.
	loc, ok = defLocation(t, c, uri, 12, strings.Index("  c := ext.bonus(a)", "bonus"))
	if !ok || !strings.HasSuffix(loc.URI, "ext.oak") || loc.Range.Start.Line != 2 {
		t.Fatalf("definition ext.bonus = %+v (ok=%v), want ext.oak:2", loc, ok)
	}

	// 3. Cross-package struct field `p.x` -> geometry/point.oak line 2, col of `x`.
	loc, ok = defLocation(t, c, uri, 10, strings.Index("  a := p.x + lb.val", ".x")+1)
	if !ok || !strings.HasSuffix(loc.URI, "point.oak") || loc.Range.Start.Line != 2 {
		t.Fatalf("definition p.x = %+v (ok=%v), want point.oak:2", loc, ok)
	}

	// 4. Same-package struct field `lb.val` -> main.oak line 5.
	loc, ok = defLocation(t, c, uri, 10, strings.Index("  a := p.x + lb.val", "val"))
	if !ok || loc.URI != uri || loc.Range.Start.Line != 5 {
		t.Fatalf("definition lb.val = %+v (ok=%v), want main.oak:5", loc, ok)
	}

	// 5. Cross-package variant `.Line` -> geometry/shape.oak line 2.
	loc, ok = defLocation(t, c, uri, 11, strings.Index("  b := geo.length(.Line(4))", "Line"))
	if !ok || !strings.HasSuffix(loc.URI, "shape.oak") || loc.Range.Start.Line != 2 {
		t.Fatalf("definition .Line = %+v (ok=%v), want shape.oak:2", loc, ok)
	}

	// 6. Local variable `p` at line 10 -> declaration on line 8.
	loc, ok = defLocation(t, c, uri, 10, strings.Index("  a := p.x + lb.val", "p.x"))
	if !ok || loc.URI != uri || loc.Range.Start.Line != 8 {
		t.Fatalf("definition local p = %+v (ok=%v), want main.oak:8", loc, ok)
	}
}

// TestNestedDocumentSymbols verifies LE-14 & LE-21 nested outline symbols:
// - struct fields,
// - ADT sum variants,
// - interface methods,
// - protocol states & transitions with `detail: "protocol"`,
// - theorems with `detail: "theorem"`.
func TestNestedDocumentSymbols(t *testing.T) {
	root := t.TempDir()
	path := filepath.Join(root, "main.oak")
	source := strings.Join([]string{
		"package main",
		"",
		"Point: type = struct { x: i32, y: i32 }",
		"",
		"Shape: type = Dot | Line: i32",
		"",
		"Reader: interface = fn (self) read(n: i32) -> i32",
		"",
		"Conn: protocol = {",
		"  initial Closed",
		"  open: Closed -> Open",
		"  close: Open -> Closed",
		"}",
		"",
		"add_commutes: theorem (x: u8, y: u8) { x + y == y + x }",
		"",
		"main: (): i32 = 0",
		"",
	}, "\n")
	writeFile(t, path, source)
	uri := fileURI(path)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source}})
	c.awaitDiagnostics(uri)

	raw := c.request("textDocument/documentSymbol", map[string]interface{}{"textDocument": map[string]string{"uri": uri}})
	type docSym struct {
		Name     string   `json:"name"`
		Kind     int      `json:"kind"`
		Detail   string   `json:"detail"`
		Children []docSym `json:"children"`
	}
	var syms []docSym
	if err := json.Unmarshal(raw, &syms); err != nil {
		t.Fatalf("documentSymbol decode = %s (%v)", raw, err)
	}
	byName := map[string]docSym{}
	for _, sym := range syms {
		byName[sym.Name] = sym
	}

	// Struct Point -> fields x, y (kind 8).
	pt := byName["Point"]
	if pt.Kind != 23 || len(pt.Children) != 2 || pt.Children[0].Name != "x" || pt.Children[0].Kind != 8 || pt.Children[1].Name != "y" {
		t.Errorf("Point symbol = %+v, want struct with fields x, y", pt)
	}

	// Sum ADT Shape -> variants Dot, Line (kind 22).
	sh := byName["Shape"]
	if sh.Kind != 10 || len(sh.Children) != 2 || sh.Children[0].Name != "Dot" || sh.Children[0].Kind != 22 || sh.Children[1].Name != "Line" || sh.Children[1].Detail != "i32" {
		t.Errorf("Shape symbol = %+v, want enum with Dot, Line(i32)", sh)
	}

	// Interface Reader -> method read (kind 6).
	rd := byName["Reader"]
	if rd.Kind != 11 || len(rd.Children) != 1 || rd.Children[0].Name != "read" || rd.Children[0].Kind != 6 {
		t.Errorf("Reader symbol = %+v, want interface with method read", rd)
	}

	// Protocol Conn -> detail "protocol" + states Closed/Open & transitions open/close.
	cn := byName["Conn"]
	if cn.Detail != "protocol" {
		t.Errorf("Conn detail = %q, want \"protocol\"", cn.Detail)
	}
	connChildren := map[string]docSym{}
	for _, ch := range cn.Children {
		connChildren[ch.Name] = ch
	}
	for _, want := range []string{"Closed", "Open", "open", "close"} {
		if _, ok := connChildren[want]; !ok {
			t.Errorf("Conn children missing %q: %+v", want, cn.Children)
		}
	}

	// Theorem add_commutes -> detail "theorem".
	th := byName["add_commutes"]
	if th.Detail != "theorem" {
		t.Errorf("add_commutes detail = %q, want \"theorem\"", th.Detail)
	}
}

// TestSemanticTokensProofProtocolAndTypes verifies LE-14 / Finding 16:
//   - theorem, protocol, forall, exists, tag, literals, kernel, effects, forbids,
//     laws, dispatch, measured, where, in, try, return, operator, opaque, open, order
//     are classified as tokKeyword (NOT tokFunction),
//   - `main` in `package main` is tokNamespace,
//   - `.Variant` (including `.Line(3)`) is tokEnumMember,
//   - `geo.larger[i32](a, 1)` classifies `larger` as tokFunction,
//   - all extended builtin types (ptr, f8e4m3, f8e5m2, f16, bf16, u128, string,
//     byte, rune, any, never) are tokType.
func TestSemanticTokensProofProtocolAndTypes(t *testing.T) {
	root := t.TempDir()
	path := filepath.Join(root, "main.oak")
	source := strings.Join([]string{
		"package main",
		"",
		`geo := import("example.com/hello/geometry")`,
		"open import(\"example.com/hello/other\")",
		"pub(opaque) Positive: type = i32 where value > 0",
		"j: tag = { name: string }",
		`m: literals = { "GET " }`,
		"Conn: protocol = { initial Closed, open_step: Closed -> Open }",
		"t1: theorem (x: u8) { forall (y: u8) { exists (z: u8) { x == y } } }",
		"f1: (a: ptr, b: f8e4m3, c: f8e5m2, d: f16, e: bf16, f: u128, g: byte, h: rune, i: any, k: never): i32 (kernel) effects { IO } forbids { Alloc } laws { associative } dispatch { sve: f2 } measured(a) operator(+) = {",
		"  order tree { 0 }",
		"  v := try geo.larger[i32](1, 2)",
		"  s := .Line(3)",
		"  in",
		"  return v",
		"}",
		"",
	}, "\n")
	writeFile(t, path, source)
	uri := fileURI(path)

	c := startServer(t)
	initRaw := c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	var initResp struct {
		Capabilities struct {
			SemanticTokens struct {
				Legend struct {
					TokenTypes []string `json:"tokenTypes"`
				} `json:"legend"`
			} `json:"semanticTokensProvider"`
		} `json:"capabilities"`
	}
	if err := json.Unmarshal(initRaw, &initResp); err != nil {
		t.Fatalf("initialize decode: %v", err)
	}
	legend := initResp.Capabilities.SemanticTokens.Legend.TokenTypes
	if len(legend) <= tokEnumMember || legend[tokEnumMember] != "enumMember" {
		t.Fatalf("legend must include enumMember at index %d: %v", tokEnumMember, legend)
	}

	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source}})
	c.awaitDiagnostics(uri)

	raw := c.request("textDocument/semanticTokens/full", map[string]interface{}{"textDocument": map[string]string{"uri": uri}})
	var payload struct {
		Data []int `json:"data"`
	}
	if err := json.Unmarshal(raw, &payload); err != nil || len(payload.Data)%5 != 0 {
		t.Fatalf("semanticTokens = %s (%v)", raw, err)
	}

	type tokRec struct {
		line int
		text string
		kind int
	}
	lines := strings.Split(source, "\n")
	line, start := 0, 0
	var recs []tokRec
	byText := map[string]int{}
	for i := 0; i+4 < len(payload.Data); i += 5 {
		if payload.Data[i] != 0 {
			line += payload.Data[i]
			start = payload.Data[i+1]
		} else {
			start += payload.Data[i+1]
		}
		tokText := lines[line][start : start+payload.Data[i+2]]
		recs = append(recs, tokRec{line: line, text: tokText, kind: payload.Data[i+3]})
		byText[tokText] = payload.Data[i+3]
	}

	// `main` on line 0 (`package main`) must be tokNamespace!
	foundPkgMain := false
	for _, r := range recs {
		if r.line == 0 && r.text == "main" {
			foundPkgMain = true
			if r.kind != tokNamespace {
				t.Errorf("package main: kind = %d (%s), want tokNamespace", r.kind, legend[r.kind])
			}
		}
	}
	if !foundPkgMain {
		t.Error("did not find token for `main` in `package main`")
	}

	// Every contextual / proof / protocol keyword must be tokKeyword.
	keywords := []string{
		"theorem", "protocol", "forall", "exists", "tag", "literals", "kernel",
		"effects", "forbids", "laws", "dispatch", "measured", "where", "in",
		"try", "return", "operator", "opaque", "open", "order",
	}
	for _, kw := range keywords {
		got, ok := byText[kw]
		if !ok {
			t.Errorf("keyword %q not emitted in semantic tokens", kw)
			continue
		}
		if got != tokKeyword {
			t.Errorf("keyword %q classified as %s (%d), want keyword", kw, legend[got], got)
		}
	}

	// All extended builtin types must be tokType.
	builtins := []string{"ptr", "f8e4m3", "f8e5m2", "f16", "bf16", "u128", "string", "byte", "rune", "any", "never"}
	for _, bt := range builtins {
		got, ok := byText[bt]
		if !ok {
			t.Errorf("builtin type %q not emitted in semantic tokens", bt)
			continue
		}
		if got != tokType {
			t.Errorf("builtin type %q classified as %s (%d), want type", bt, legend[got], got)
		}
	}

	// `.Line(3)` -> `Line` must be tokEnumMember (NOT tokFunction).
	if got := byText["Line"]; got != tokEnumMember {
		t.Errorf("variant .Line(3) classified as %s (%d), want enumMember", legend[got], got)
	}

	// `geo.larger[i32](1, 2)` -> `larger` must be tokFunction (NOT tokProperty).
	if got := byText["larger"]; got != tokFunction {
		t.Errorf("generic call geo.larger[i32](...) classified as %s (%d), want function", legend[got], got)
	}
}

// TestSignatureHelp verifies LE-21 `textDocument/signatureHelp`:
//   - advertised in initialize with triggerCharacters `(` and `,`,
//   - local/package function calls, cross-package calls, generic calls, nested
//     calls, and newly added stdlib calls with exact activeParameter index.
func TestSignatureHelp(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/sig\n")
	writeFile(t, filepath.Join(root, "geo", "geo.oak"), strings.Join([]string{
		"package geo",
		"",
		"// Makes a point from coordinates.",
		"pub make: (x: i32, y: i32): i32 = x + y",
		"pub larger[T]: (a: T, b: T): T = a < b ? b | a",
		"",
	}, "\n"))
	mainPath := filepath.Join(root, "main.oak")
	source := strings.Join([]string{
		"package main",
		"",
		`geo := import("example.com/sig/geo")`,
		`strs := import("strings")`,
		"",
		"// Sums three numbers.",
		"sum3: (a: i32, b: i32, c: i32): i32 = a + b + c",
		"",
		"main: (): i32 = {",
		"  r1 := sum3(1, 2, 3)",
		"  r2 := geo.make(10, 20)",
		"  r3 := geo.larger[i32](r1, r2)",
		"  r4 := sum3(geo.make(1, 2), 3, 4)",
		"  r5 := strs.has_prefix(",
		"  r1 + r2 + r3 + r4",
		"}",
		"",
	}, "\n")
	writeFile(t, mainPath, source)
	uri := fileURI(mainPath)

	c := startServer(t)
	initRaw := c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	var initResp struct {
		Capabilities struct {
			SignatureHelp struct {
				TriggerCharacters []string `json:"triggerCharacters"`
			} `json:"signatureHelpProvider"`
		} `json:"capabilities"`
	}
	if err := json.Unmarshal(initRaw, &initResp); err != nil {
		t.Fatalf("initialize decode: %v", err)
	}
	triggers := strings.Join(initResp.Capabilities.SignatureHelp.TriggerCharacters, "")
	if triggers != "(," {
		t.Fatalf("signatureHelpProvider.triggerCharacters = %v, want [( ,]", initResp.Capabilities.SignatureHelp.TriggerCharacters)
	}

	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source}})
	c.awaitDiagnostics(uri)

	askSig := func(line, col int) wireSignatureHelp {
		t.Helper()
		raw := c.request("textDocument/signatureHelp", map[string]interface{}{
			"textDocument": map[string]string{"uri": uri},
			"position":     lsp.Position{Line: line, Character: col},
		})
		if string(raw) == "null" {
			t.Fatalf("signatureHelp(%d, %d) returned null", line, col)
		}
		var out wireSignatureHelp
		if err := json.Unmarshal(raw, &out); err != nil {
			t.Fatalf("signatureHelp decode = %s (%v)", raw, err)
		}
		return out
	}

	// 1. Local function sum3: arg 0 and arg 2.
	s0 := askSig(9, len("  r1 := sum3("))
	if len(s0.Signatures) != 1 || s0.ActiveParameter != 0 || len(s0.Signatures[0].Parameters) != 3 || !strings.Contains(s0.Signatures[0].Documentation, "Sums three numbers") {
		t.Fatalf("sum3 arg0 = %+v", s0)
	}
	s2 := askSig(9, len("  r1 := sum3(1, 2, "))
	if s2.ActiveParameter != 2 {
		t.Fatalf("sum3 arg2 activeParameter = %d, want 2", s2.ActiveParameter)
	}

	// 2. Cross-package geo.make arg 1.
	gm := askSig(10, len("  r2 := geo.make(10, "))
	if len(gm.Signatures) != 1 || gm.ActiveParameter != 1 || len(gm.Signatures[0].Parameters) != 2 || !strings.Contains(gm.Signatures[0].Label, "make(x: i32, y: i32)") || !strings.Contains(gm.Signatures[0].Documentation, "Makes a point") {
		t.Fatalf("geo.make arg1 = %+v", gm)
	}

	// 3. Generic cross-package call geo.larger[i32](r1, |).
	gl := askSig(11, len("  r3 := geo.larger[i32](r1, "))
	if len(gl.Signatures) != 1 || gl.ActiveParameter != 1 || !strings.Contains(gl.Signatures[0].Label, "larger[T]") {
		t.Fatalf("geo.larger arg1 = %+v", gl)
	}

	// 4. Nested call: inside outer sum3 after inner geo.make(1, 2), -> activeParameter == 1 (inner comma ignored!).
	nested := askSig(12, len("  r4 := sum3(geo.make(1, 2), "))
	if len(nested.Signatures) != 1 || !strings.HasPrefix(nested.Signatures[0].Label, "sum3(") || nested.ActiveParameter != 1 {
		t.Fatalf("nested call signatureHelp = %+v", nested)
	}

	// 5. Stdlib call on newly imported `strs.has_prefix(`.
	stdSig := askSig(13, len("  r5 := strs.has_prefix("))
	if len(stdSig.Signatures) != 1 || stdSig.ActiveParameter != 0 || !strings.HasPrefix(stdSig.Signatures[0].Label, "has_prefix(") || len(stdSig.Signatures[0].Parameters) < 2 {
		t.Fatalf("strs.has_prefix signatureHelp = %+v", stdSig)
	}
}

// TestReferences verifies LE-21 `textDocument/references`:
// - advertised in initialize,
// - finds references across files in the current package,
// - respects local vs top-level scope (shadowing excluded),
// - excludes comments, strings, `package` clauses, member accesses, and record field labels,
// - respects `includeDeclaration`.
func TestReferences(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/refs\n")
	utilPath := filepath.Join(root, "util.oak")
	utilSrc := strings.Join([]string{
		"package main",
		"",
		"twice: (v: i32): i32 = v * 2",
		"",
		"other: (twice: i32): i32 = twice + 1",
		"",
	}, "\n")
	mainPath := filepath.Join(root, "main.oak")
	mainSrc := strings.Join([]string{
		"package main",
		"",
		"Box: type = struct { twice: i32 }",
		"",
		"main: (): i32 = {",
		"  // twice(99) in comment",
		`  s := "twice"`,
		"  b := Box { twice: 1 }",
		"  x := twice(10) + b.twice",
		"  y := x + twice(x)",
		"  y",
		"}",
		"",
	}, "\n")
	writeFile(t, utilPath, utilSrc)
	writeFile(t, mainPath, mainSrc)
	mainURI := fileURI(mainPath)

	c := startServer(t)
	initRaw := c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	var initResp struct {
		Capabilities struct {
			References bool `json:"referencesProvider"`
		} `json:"capabilities"`
	}
	if err := json.Unmarshal(initRaw, &initResp); err != nil || !initResp.Capabilities.References {
		t.Fatalf("initialize must advertise referencesProvider: %s (%v)", initRaw, err)
	}
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": mainURI, "languageId": "oak", "version": 1, "text": mainSrc}})
	c.awaitDiagnostics(mainURI)

	findRefs := func(line, col int, includeDecl bool) []lsp.Location {
		t.Helper()
		raw := c.request("textDocument/references", map[string]interface{}{
			"textDocument": map[string]string{"uri": mainURI},
			"position":     lsp.Position{Line: line, Character: col},
			"context":      map[string]bool{"includeDeclaration": includeDecl},
		})
		var locs []lsp.Location
		if err := json.Unmarshal(raw, &locs); err != nil {
			t.Fatalf("references decode = %s (%v)", raw, err)
		}
		return locs
	}

	// 1. Top-level `twice` with includeDeclaration=true:
	//    util.oak:2 (decl), main.oak:8 (`twice(10)`), main.oak:9 (`twice(x)`).
	//    Must NOT include comment (line 5), string (line 6), record field decl/literal/access (lines 2, 7, 8),
	//    or shadowed parameter in util.oak:4!
	refsWithDecl := findRefs(8, strings.Index("  x := twice(10) + b.twice", "twice"), true)
	if len(refsWithDecl) != 3 {
		t.Fatalf("references(twice, includeDecl=true) = %+v, want exactly 3", refsWithDecl)
	}
	refsNoDecl := findRefs(8, strings.Index("  x := twice(10) + b.twice", "twice"), false)
	if len(refsNoDecl) != 2 {
		t.Fatalf("references(twice, includeDecl=false) = %+v, want exactly 2", refsNoDecl)
	}
	for _, loc := range refsNoDecl {
		if loc.URI != mainURI {
			t.Errorf("unexpected ref outside main.oak when includeDecl=false: %+v", loc)
		}
	}

	// 2. Local variable `x` inside `main` (declared line 8, used twice on line 9).
	xWithDecl := findRefs(8, strings.Index("  x := twice(10) + b.twice", "x"), true)
	if len(xWithDecl) != 3 {
		t.Fatalf("references(local x, includeDecl=true) = %+v, want 3", xWithDecl)
	}
	xNoDecl := findRefs(8, strings.Index("  x := twice(10) + b.twice", "x"), false)
	if len(xNoDecl) != 2 {
		t.Fatalf("references(local x, includeDecl=false) = %+v, want 2", xNoDecl)
	}
}

// TestVendorAndAmbiguousMatchVariantResolution verifies:
//   - cross-package go-to-definition resolves `vendor/` dependencies,
//   - hover & definition on match-pattern variants disambiguate identical variant
//     names across two sum types using the scrutinee's checked type.
func TestVendorAndAmbiguousMatchVariantResolution(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), strings.Join([]string{
		"module example.com/vendapp",
		"oak 0.1.0",
		"require example.com/vend 0.1.0",
		"",
	}, "\n"))
	writeFile(t, filepath.Join(root, "vendor", "example.com", "vend", "oak.mod"), "module example.com/vend\noak 0.1.0\n")
	writeFile(t, filepath.Join(root, "vendor", "example.com", "vend", "vend.oak"), "package vend\n\npub answer: (): i32 = 42\n")

	mainPath := filepath.Join(root, "main.oak")
	source := strings.Join([]string{
		"package main",
		"",
		`vend := import("example.com/vend")`,
		"",
		"Alpha: type = Tag: i32 | Empty",
		"Beta: type = Tag: Bool | None",
		"",
		"check_beta: (b: Beta): i32 = b ? .Tag(flag) => 1 | .None => 0",
		"",
		"main: (): i32 = check_beta(.Tag(true)) + vend.answer()",
		"",
	}, "\n")
	writeFile(t, mainPath, source)
	uri := fileURI(mainPath)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source}})
	if diags := c.awaitDiagnostics(uri); len(diags) != 0 {
		t.Fatalf("clean build failed: %v", diags)
	}

	// 1. Vendored package `vend.answer` jumps to vendor/example.com/vend/vend.oak line 2.
	loc, ok := defLocation(t, c, uri, 9, strings.Index("main: (): i32 = check_beta(.Tag(true)) + vend.answer()", "answer"))
	if !ok || !strings.HasSuffix(loc.URI, "vend.oak") || loc.Range.Start.Line != 2 {
		t.Fatalf("definition vend.answer = %+v (ok=%v), want vend.oak:2", loc, ok)
	}

	// 2. Match arm `.Tag(flag)` inside `check_beta` must resolve to Beta::Tag(Bool), NOT Alpha::Tag(i32).
	tagCol := strings.Index("check_beta: (b: Beta): i32 = b ? .Tag(flag) => 1 | .None => 0", "Tag")
	gotHover := hoverText(t, c, uri, 7, tagCol)
	if !strings.Contains(gotHover, "Beta::Tag(Bool)") {
		t.Fatalf("hover on match pattern .Tag = %q, want Beta::Tag(Bool)", gotHover)
	}
	loc, ok = defLocation(t, c, uri, 7, tagCol)
	if !ok || loc.URI != uri || loc.Range.Start.Line != 5 {
		t.Fatalf("definition on match pattern .Tag = %+v (ok=%v), want Beta on line 5 (not Alpha on line 4)", loc, ok)
	}
}

// TestExamplesModulesEndToEnd copies the repository's `examples/modules`
// project into a temp dir and exercises LE-10/LE-11/LE-14/LE-21 against it.
func TestExamplesModulesEndToEnd(t *testing.T) {
	srcRoot := filepath.Join("..", "..", "examples", "modules")
	dstRoot := t.TempDir()
	relFiles := []string{
		"oak.mod",
		"main.oak",
		filepath.Join("geometry", "point.oak"),
		filepath.Join("geometry", "shape.oak"),
		filepath.Join("counter", "counter.oak"),
	}
	for _, rel := range relFiles {
		text, ok := readRegularSourceFile(filepath.Join(srcRoot, rel))
		if !ok {
			t.Fatalf("failed to read %s", rel)
		}
		writeFile(t, filepath.Join(dstRoot, rel), text)
	}

	mainPath := filepath.Join(dstRoot, "main.oak")
	mainText, _ := readRegularSourceFile(mainPath)
	mainURI := fileURI(mainPath)
	pointPath := filepath.Join(dstRoot, "geometry", "point.oak")
	pointText, _ := readRegularSourceFile(pointPath)
	pointURI := fileURI(pointPath)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": mainURI, "languageId": "oak", "version": 1, "text": mainText}})
	if diags := c.awaitDiagnostics(mainURI); len(diags) != 0 {
		t.Fatalf("examples/modules/main.oak must compile cleanly: %v", diags)
	}

	// Hover on `p` in `p := geo.make(-20, 15)` (line 7, 0-based).
	if h := hoverText(t, c, mainURI, 7, 2); !strings.Contains(h, "p: example.com/hello/geometry.Point") || strings.Contains(h, ":=") {
		t.Fatalf("examples/modules hover p = %q", h)
	}
	// Hover on `make` in `geo.make(-20, 15)`.
	makeCol := strings.Index("  p := geo.make(-20, 15)", "make")
	if h := hoverText(t, c, mainURI, 7, makeCol); !strings.Contains(h, "make: fn(i32, i32) -> example.com/hello/geometry.Point") {
		t.Fatalf("examples/modules hover geo.make = %q", h)
	}
	// Hover on `geo`.
	if h := hoverText(t, c, mainURI, 7, strings.Index("  p := geo.make(-20, 15)", "geo")); !strings.Contains(h, `import geo = "example.com/hello/geometry"`) {
		t.Fatalf("examples/modules hover geo = %q", h)
	}
	// Definition on `geo.make` opens geometry/point.oak line 8 (1-based line 9).
	if loc, ok := defLocation(t, c, mainURI, 7, makeCol); !ok || !strings.HasSuffix(loc.URI, filepath.Join("geometry", "point.oak")) || loc.Range.Start.Line != 8 {
		t.Fatalf("examples/modules definition geo.make = %+v (ok=%v), want geometry/point.oak:8", loc, ok)
	}
	// Definition on `.Line` in `counter.scaled_length(.Line(3))` opens geometry/shape.oak line 3.
	lineCol := strings.Index("  b := counter.scaled_length(.Line(3))", "Line")
	if loc, ok := defLocation(t, c, mainURI, 9, lineCol); !ok || !strings.HasSuffix(loc.URI, filepath.Join("geometry", "shape.oak")) || loc.Range.Start.Line != 3 {
		t.Fatalf("examples/modules definition .Line = %+v (ok=%v), want geometry/shape.oak:3", loc, ok)
	}
	// Hover on `.Line`.
	if h := hoverText(t, c, mainURI, 9, lineCol); !strings.Contains(h, "Shape::Line(i32)") {
		t.Fatalf("examples/modules hover .Line = %q", h)
	}

	// Open geometry/point.oak and check field hover & definition on `p.x` (line 10, 0-based).
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": pointURI, "languageId": "oak", "version": 1, "text": pointText}})
	if diags := c.awaitDiagnostics(pointURI); len(diags) != 0 {
		t.Fatalf("geometry/point.oak diagnostics = %v", diags)
	}
	xCol := strings.Index("pub manhattan: (p: Point): i32 = abs(p.x) + abs(p.y)", "p.x") + 2
	if h := hoverText(t, c, pointURI, 10, xCol); !strings.Contains(h, "x: i32") {
		t.Fatalf("geometry/point.oak hover p.x = %q", h)
	}
	if loc, ok := defLocation(t, c, pointURI, 10, xCol); !ok || loc.URI != pointURI || loc.Range.Start.Line != 4 {
		t.Fatalf("geometry/point.oak definition p.x = %+v (ok=%v), want line 4", loc, ok)
	}
}
