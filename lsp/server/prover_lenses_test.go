package server

import (
	"bufio"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/prove"
)

// startServerWithHandle starts a Server over in-memory pipes and returns both
// the LSP client driver and the underlying *Server so tests can assert
// cache-hit counters cleanly without racing.
func startServerWithHandle(t *testing.T) (*client, *Server) {
	t.Helper()
	clientToServer, serverIn := io.Pipe()
	serverOut, serverToClient := io.Pipe()
	srv := newServer(clientToServer, serverToClient, io.Discard)
	c := &client{t: t, writer: serverIn, reader: bufio.NewReader(serverOut), done: make(chan error, 1)}
	go func() {
		for {
			body, err := srv.readFrame()
			if err != nil {
				if errors.Is(err, io.EOF) {
					c.done <- nil
					return
				}
				c.done <- err
				return
			}
			var message struct {
				ID     json.RawMessage `json:"id"`
				Method string          `json:"method"`
				Params json.RawMessage `json:"params"`
			}
			if err := json.Unmarshal(body, &message); err != nil {
				c.done <- err
				return
			}
			if message.Method == "exit" {
				c.done <- nil
				return
			}
			if srv.handle(message.ID, message.Method, message.Params) {
				c.done <- nil
				return
			}
		}
	}()
	t.Cleanup(func() {
		c.notify("exit", nil)
		select {
		case <-c.done:
		case <-time.After(5 * time.Second):
			t.Error("server did not exit")
		}
	})
	return c, srv
}

func TestProverCapabilitiesCodeLensDiagnosticsAndCommands(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/thm\n")
	mainPath := filepath.Join(root, "main.oak")
	source := strings.Join([]string{
		"package main", // line 0
		"",
		"loops_forever: (x: u32): u32 = x == u32(0) ? u32(0) | loops_forever(x - u32(1))", // line 2
		"",
		"add_commutes: theorem (x: u8, y: u8) { x + y == y + x }",   // line 4
		"never_zero: theorem (x: u8) { x + u8(1) != u8(0) }",        // line 5
		"open_rec: theorem (x: u32) { loops_forever(x) == u32(0) }", // line 6
		"",
		"main: (): i32 = 0",
		"",
	}, "\n")
	writeFile(t, mainPath, source)
	uri := fileURI(mainPath)

	c, srv := startServerWithHandle(t)
	initRaw := c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	var initResp struct {
		Capabilities struct {
			CodeLens *struct {
				ResolveProvider bool `json:"resolveProvider"`
			} `json:"codeLensProvider"`
			ExecuteCommand *struct {
				Commands []string `json:"commands"`
			} `json:"executeCommandProvider"`
		} `json:"capabilities"`
	}
	if err := json.Unmarshal(initRaw, &initResp); err != nil {
		t.Fatalf("unmarshal initialize: %v\n%s", err, initRaw)
	}
	if initResp.Capabilities.CodeLens == nil || initResp.Capabilities.CodeLens.ResolveProvider {
		t.Fatalf("unexpected codeLensProvider: %s", initRaw)
	}
	if initResp.Capabilities.ExecuteCommand == nil || len(initResp.Capabilities.ExecuteCommand.Commands) != 2 {
		t.Fatalf("unexpected executeCommandProvider: %s", initRaw)
	}
	c.notify("initialized", map[string]interface{}{})

	// Open the document: no proof diagnostics yet (proofs do not run on keystroke/open).
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source},
	})
	if diags := c.awaitDiagnostics(uri); len(diags) != 0 {
		t.Fatalf("didOpen must not publish proof diagnostics before save: %v", diags)
	}

	// CodeLens before proving: every theorem has "▶ Prove theorem" at its name token.
	getLenses := func() []wireCodeLens {
		raw := c.request("textDocument/codeLens", map[string]interface{}{
			"textDocument": map[string]string{"uri": uri},
		})
		var lenses []wireCodeLens
		if err := json.Unmarshal(raw, &lenses); err != nil {
			t.Fatalf("unmarshal codeLens: %v\n%s", err, raw)
		}
		return lenses
	}
	initialLenses := getLenses()
	if len(initialLenses) != 3 {
		t.Fatalf("initial codeLenses = %d, want 3: %+v", len(initialLenses), initialLenses)
	}
	wantLines := []int{4, 5, 6}
	wantNames := []string{"add_commutes", "never_zero", "open_rec"}
	for i, lens := range initialLenses {
		if lens.Range.Start.Line != wantLines[i] || lens.Range.Start.Character != 0 {
			t.Errorf("lens[%d] range = %+v, want line %d col 0", i, lens.Range, wantLines[i])
		}
		if lens.Command == nil || lens.Command.Title != "▶ Prove theorem" || lens.Command.Command != cmdProveTheorem {
			t.Errorf("lens[%d] command = %+v, want ▶ Prove theorem (%s)", i, lens.Command, cmdProveTheorem)
		}
		if len(lens.Command.Arguments) != 2 || lens.Command.Arguments[0] != uri || lens.Command.Arguments[1] != wantNames[i] {
			t.Errorf("lens[%d] args = %+v, want [%s, %s]", i, lens.Command.Arguments, uri, wantNames[i])
		}
	}

	// Save the document: prover runs in-process and publishes Error on never_zero
	// (OAK-V0101), Warning on open_rec (OAK-V0102), and NO diagnostic on add_commutes.
	c.notify("textDocument/didSave", map[string]interface{}{
		"textDocument": map[string]string{"uri": uri},
	})
	diags := c.awaitDiagnostics(uri)
	if len(diags) != 2 {
		t.Fatalf("didSave diagnostics = %d, want 2 (refuted + open): %+v", len(diags), diags)
	}
	byCode := map[string]map[string]interface{}{}
	for _, d := range diags {
		byCode[fmt.Sprint(d["code"])] = d
	}

	refutedDiag, ok := byCode[prove.CodeTheoremRefuted]
	if !ok {
		t.Fatalf("missing %s diagnostic in %+v", prove.CodeTheoremRefuted, diags)
	}
	if refutedDiag["severity"].(float64) != 1 {
		t.Fatalf("refuted severity = %v, want 1 (Error)", refutedDiag["severity"])
	}
	refStart := refutedDiag["range"].(map[string]interface{})["start"].(map[string]interface{})
	if refStart["line"].(float64) != 5 || refStart["character"].(float64) != 0 {
		t.Fatalf("refuted range start = %+v, want line 5 col 0", refStart)
	}
	if msg := fmt.Sprint(refutedDiag["message"]); !strings.Contains(msg, "never_zero") || !strings.Contains(msg, "255") {
		t.Fatalf("refuted message = %q, want never_zero + counterexample 255", msg)
	}

	openDiag, ok := byCode[prove.CodeTheoremOpen]
	if !ok {
		t.Fatalf("missing %s diagnostic in %+v", prove.CodeTheoremOpen, diags)
	}
	if openDiag["severity"].(float64) != 2 {
		t.Fatalf("open severity = %v, want 2 (Warning)", openDiag["severity"])
	}
	openStart := openDiag["range"].(map[string]interface{})["start"].(map[string]interface{})
	if openStart["line"].(float64) != 6 || openStart["character"].(float64) != 0 {
		t.Fatalf("open range start = %+v, want line 6 col 0", openStart)
	}
	if msg := fmt.Sprint(openDiag["message"]); !strings.Contains(msg, "open_rec") {
		t.Fatalf("open message = %q, want open_rec reason", msg)
	}

	// CodeLens after proving reflects cached verdicts.
	provedLenses := getLenses()
	if len(provedLenses) != 3 {
		t.Fatalf("proved codeLenses = %d, want 3", len(provedLenses))
	}
	if !strings.HasPrefix(provedLenses[0].Command.Title, "✓ decided (") {
		t.Errorf("add_commutes lens = %q, want ✓ decided (...)", provedLenses[0].Command.Title)
	}
	if !strings.HasPrefix(provedLenses[1].Command.Title, "✗ refuted: ") || !strings.Contains(provedLenses[1].Command.Title, "255") {
		t.Errorf("never_zero lens = %q, want ✗ refuted: ...255", provedLenses[1].Command.Title)
	}
	if !strings.HasPrefix(provedLenses[2].Command.Title, "○ open: ") {
		t.Errorf("open_rec lens = %q, want ○ open: ...", provedLenses[2].Command.Title)
	}

	// Repeated save of unchanged file hits the per-theorem proof cache.
	hitsBefore := srv.proofCacheHits.Load()
	c.notify("textDocument/didSave", map[string]interface{}{
		"textDocument": map[string]string{"uri": uri},
	})
	diags = c.awaitDiagnostics(uri)
	if len(diags) != 2 {
		t.Fatalf("repeated didSave diagnostics = %d, want 2", len(diags))
	}
	hitsAfter := srv.proofCacheHits.Load()
	if hitsAfter-hitsBefore < 3 {
		t.Fatalf("expected >= 3 proof cache hits on repeated save, got %d -> %d", hitsBefore, hitsAfter)
	}

	// Execute oak.proveFile command: returns structured verdict report + hits cache.
	rawCmd := c.request("workspace/executeCommand", map[string]interface{}{
		"command":   cmdProveFile,
		"arguments": []interface{}{uri},
	})
	var fileRes proveCommandResult
	if err := json.Unmarshal(rawCmd, &fileRes); err != nil {
		t.Fatalf("unmarshal oak.proveFile result: %v\n%s", err, rawCmd)
	}
	if fileRes.SchemaVersion != prove.JSONSchemaVersion || fileRes.Summary.Total != 3 || fileRes.Summary.Decided != 1 || fileRes.Summary.Refuted != 1 || fileRes.Summary.Open != 1 {
		t.Fatalf("oak.proveFile result = %+v", fileRes)
	}
	if fileRes.CacheHits != 3 {
		t.Fatalf("oak.proveFile cache_hits = %d, want 3", fileRes.CacheHits)
	}

	// Edit ONLY never_zero so it now holds: its lens reverts to unproved while
	// unchanged add_commutes and open_rec remain cached.
	fixed := strings.Replace(source, "x + u8(1) != u8(0)", "x <= u8(255)", 1)
	c.notify("textDocument/didChange", map[string]interface{}{
		"textDocument":   map[string]interface{}{"uri": uri, "version": 2},
		"contentChanges": []map[string]interface{}{{"text": fixed}},
	})
	c.awaitDiagnostics(uri)

	editedLenses := getLenses()
	if !strings.HasPrefix(editedLenses[0].Command.Title, "✓ decided (") {
		t.Errorf("unchanged add_commutes lens after editing sibling = %q, want cached ✓ decided", editedLenses[0].Command.Title)
	}
	if editedLenses[1].Command.Title != "▶ Prove theorem" {
		t.Errorf("edited never_zero lens = %q, want ▶ Prove theorem (cache invalidated)", editedLenses[1].Command.Title)
	}
	if !strings.HasPrefix(editedLenses[2].Command.Title, "○ open: ") {
		t.Errorf("unchanged open_rec lens after editing sibling = %q, want cached ○ open", editedLenses[2].Command.Title)
	}

	// Execute oak.proveTheorem on the fixed never_zero: returns Decided,
	// updates CodeLens, clears OAK-V0101 while keeping open_rec's OAK-V0102.
	rawThm := c.request("workspace/executeCommand", map[string]interface{}{
		"command":   cmdProveTheorem,
		"arguments": []interface{}{uri, "never_zero"},
	})
	var thmRes proveCommandResult
	if err := json.Unmarshal(rawThm, &thmRes); err != nil {
		t.Fatalf("unmarshal oak.proveTheorem result: %v\n%s", err, rawThm)
	}
	if len(thmRes.Verdicts) != 1 || thmRes.Verdicts[0].Name != "never_zero" || thmRes.Verdicts[0].Status != prove.Decided {
		t.Fatalf("oak.proveTheorem result = %+v, want never_zero decided", thmRes)
	}

	// Drain any diagnostic published by oak.proveTheorem, or verify via didSave
	// that OAK-V0101 is cleared and unchanged theorems hit cache.
	hitsBefore = srv.proofCacheHits.Load()
	c.notify("textDocument/didSave", map[string]interface{}{
		"textDocument": map[string]string{"uri": uri},
	})
	var finalDiags []map[string]interface{}
	// Collect diagnostics until we observe the post-fix state (only OAK-V0102).
	for attempt := 0; attempt < 3; attempt++ {
		finalDiags = c.awaitDiagnostics(uri)
		if len(finalDiags) == 1 && fmt.Sprint(finalDiags[0]["code"]) == prove.CodeTheoremOpen {
			break
		}
	}
	if len(finalDiags) != 1 || fmt.Sprint(finalDiags[0]["code"]) != prove.CodeTheoremOpen {
		t.Fatalf("after fixing never_zero, want only OAK-V0102 warning, got %+v", finalDiags)
	}
	if srv.proofCacheHits.Load() <= hitsBefore {
		t.Fatalf("expected cache hits on save after proving never_zero")
	}
	afterFixLenses := getLenses()
	if !strings.HasPrefix(afterFixLenses[1].Command.Title, "✓ decided (") {
		t.Fatalf("fixed never_zero lens = %q, want ✓ decided (...)", afterFixLenses[1].Command.Title)
	}

	// Editing a non-theorem helper invalidates every theorem's cache entry.
	helperEdited := strings.Replace(fixed, "main: (): i32 = 0", "main: (): i32 = 1", 1)
	c.notify("textDocument/didChange", map[string]interface{}{
		"textDocument":   map[string]interface{}{"uri": uri, "version": 3},
		"contentChanges": []map[string]interface{}{{"text": helperEdited}},
	})
	c.awaitDiagnostics(uri)
	for i, lens := range getLenses() {
		if lens.Command.Title != "▶ Prove theorem" {
			t.Errorf("lens[%d] after editing non-theorem code = %q, want ▶ Prove theorem", i, lens.Command.Title)
		}
	}
}

func TestProverProtocolCodeLensAndDiagnostics(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/proto\n")
	mainPath := filepath.Join(root, "main.oak")
	source := strings.Join([]string{
		"package main", // line 0
		"",
		"Door: protocol = {", // line 2
		"  initial Closed",
		"  data { count: u8 }",
		"  init { count: u8(0) }",
		"  open: Closed -> Open then { data.count = u8(1) }",
		"  close: Open -> Closed then { data.count = u8(0) }",
		"  fair open",
		"  eventually Open",
		"}",
		"",
		"door_ok: invariant (s: DoorState, d: DoorData) { d.count <= u8(1) }", // line 12
		"",
		"main: (): i32 = 0",
		"",
	}, "\n")
	writeFile(t, mainPath, source)
	uri := fileURI(mainPath)

	c, _ := startServerWithHandle(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source},
	})
	c.awaitDiagnostics(uri)

	rawBefore := c.request("textDocument/codeLens", map[string]interface{}{
		"textDocument": map[string]string{"uri": uri},
	})
	var lensesBefore []wireCodeLens
	if err := json.Unmarshal(rawBefore, &lensesBefore); err != nil {
		t.Fatalf("unmarshal lensesBefore: %v", err)
	}
	if len(lensesBefore) != 2 {
		t.Fatalf("expected 2 lenses (protocol + invariant theorem), got %+v", lensesBefore)
	}
	if lensesBefore[0].Range.Start.Line != 2 || lensesBefore[0].Command.Title != "▶ Prove protocol" {
		t.Fatalf("protocol lens before save = %+v", lensesBefore[0])
	}
	if lensesBefore[1].Range.Start.Line != 12 || lensesBefore[1].Command.Title != "▶ Prove theorem" {
		t.Fatalf("invariant lens before save = %+v", lensesBefore[1])
	}

	c.notify("textDocument/didSave", map[string]interface{}{
		"textDocument": map[string]string{"uri": uri},
	})
	if diags := c.awaitDiagnostics(uri); len(diags) != 0 {
		t.Fatalf("valid protocol + invariant must publish no diagnostics, got %+v", diags)
	}

	rawAfter := c.request("textDocument/codeLens", map[string]interface{}{
		"textDocument": map[string]string{"uri": uri},
	})
	var lensesAfter []wireCodeLens
	if err := json.Unmarshal(rawAfter, &lensesAfter); err != nil {
		t.Fatalf("unmarshal lensesAfter: %v", err)
	}
	if !strings.HasPrefix(lensesAfter[0].Command.Title, "✓ decided") {
		t.Fatalf("protocol lens after save = %q, want ✓ decided", lensesAfter[0].Command.Title)
	}
	if !strings.HasPrefix(lensesAfter[1].Command.Title, "✓ decided (") {
		t.Fatalf("invariant lens after save = %q, want ✓ decided (...)", lensesAfter[1].Command.Title)
	}
}

func TestProverLSPNeverInvokesExternalBinaries(t *testing.T) {
	shimDir := t.TempDir()
	logFile := filepath.Join(shimDir, "shim.log")
	for _, tool := range []string{"cc", "clang", "gcc", "ld", "lean", "cadical", "kissat", "z3", "tlc", "oak"} {
		script := "#!/bin/sh\necho " + tool + " >> " + logFile + "\nexit 99\n"
		if err := os.WriteFile(filepath.Join(shimDir, tool), []byte(script), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	t.Setenv("PATH", shimDir)
	t.Setenv("CC", filepath.Join(shimDir, "cc"))

	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/hermetic\n")
	mainPath := filepath.Join(root, "main.oak")
	source := strings.Join([]string{
		"package main",
		"",
		"add_commutes: theorem (x: u8, y: u8) { x + y == y + x }",
		"wide_xor: theorem (x: u32, y: u32) { (x ^ y) ^ y == x }",
		"never_zero: theorem (x: u8) { x + u8(1) != u8(0) }",
		"main: (): i32 = 0",
		"",
	}, "\n")
	writeFile(t, mainPath, source)
	uri := fileURI(mainPath)

	c, _ := startServerWithHandle(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source},
	})
	c.awaitDiagnostics(uri)

	// Trigger proving via both didSave and workspace/executeCommand.
	c.notify("textDocument/didSave", map[string]interface{}{
		"textDocument": map[string]string{"uri": uri},
	})
	diags := c.awaitDiagnostics(uri)
	if len(diags) != 1 || fmt.Sprint(diags[0]["code"]) != prove.CodeTheoremRefuted {
		t.Fatalf("expected 1 OAK-V0101 diagnostic under shim PATH, got %+v", diags)
	}

	c.request("workspace/executeCommand", map[string]interface{}{
		"command":   cmdProveFile,
		"arguments": []interface{}{uri},
	})
	c.request("workspace/executeCommand", map[string]interface{}{
		"command":   cmdProveTheorem,
		"arguments": []interface{}{uri, "wide_xor"},
	})

	if data, err := os.ReadFile(logFile); err == nil && len(data) > 0 {
		t.Fatalf("LSP prover invoked external binary under shim PATH:\n%s", data)
	}
}

func TestProverCacheBoundedAndFileGuards(t *testing.T) {
	ps := &proverState{cache: map[proofCacheKey]prove.Result{}}
	for i := 0; i < maxProofCacheEntries+100; i++ {
		key := proofCacheKey{digest: fmt.Sprintf("d%d", i), name: "thm"}
		ps.store(key, prove.Result{Name: "thm", Status: prove.Decided})
	}
	if len(ps.cache) > maxProofCacheEntries {
		t.Fatalf("prover cache grew past cap: got %d, max %d", len(ps.cache), maxProofCacheEntries)
	}
	if _, ok := ps.lookup(proofCacheKey{digest: "d0", name: "thm"}); ok {
		t.Fatal("oldest cache entry should have been evicted")
	}
	if _, ok := ps.lookup(proofCacheKey{digest: fmt.Sprintf("d%d", maxProofCacheEntries+99), name: "thm"}); !ok {
		t.Fatal("newest cache entry should remain cached")
	}

	// Oversized file must be rejected by codeLenses (safeReadSourceFile),
	// onDidSave, and runProveCommand (validatePackageDir).
	dir := t.TempDir()
	big := filepath.Join(dir, "big.oak")
	f, err := os.Create(big)
	if err != nil {
		t.Fatal(err)
	}
	if err := f.Truncate(MaxSourceBytes + 1); err != nil {
		f.Close()
		t.Fatal(err)
	}
	f.Close()

	s := newServer(strings.NewReader(""), io.Discard, io.Discard)
	if lenses := s.codeLenses(big); len(lenses) != 0 {
		t.Fatalf("codeLenses on oversized file returned %d lenses, want 0", len(lenses))
	}
	if _, rpcErr := s.runProveCommand(big, ""); rpcErr == nil {
		t.Fatal("runProveCommand must reject package containing oversized file")
	}
	s.onDidSave(big)
	s.mu.Lock()
	a := s.models[dir]
	s.mu.Unlock()
	if a == nil || a.err == nil {
		t.Fatalf("onDidSave must record validation error for oversized package, got %+v", a)
	}
}
