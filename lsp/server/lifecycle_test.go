package server

import (
	"bufio"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/lsp"
)

// startRawServer starts Serve without an automatic cleanup exit so lifecycle
// tests can assert exact exit errors and timing.
func startRawServer(t *testing.T) (*client, *io.PipeWriter) {
	t.Helper()
	clientToServer, serverIn := io.Pipe()
	serverOut, serverToClient := io.Pipe()
	c := &client{t: t, writer: serverIn, reader: bufio.NewReader(serverOut), done: make(chan error, 1)}
	stopped := make(chan struct{})
	go func() {
		c.done <- Serve(clientToServer, serverToClient, io.Discard)
		close(stopped)
	}()
	t.Cleanup(func() {
		_ = serverIn.Close()
		select {
		case <-stopped:
		case <-time.After(5 * time.Second):
			t.Error("server did not stop on pipe close")
		}
	})
	return c, serverIn
}

func decodeRPCError(t *testing.T, raw json.RawMessage) (int, string) {
	t.Helper()
	if raw == nil {
		t.Fatal("expected JSON-RPC error object, got nil")
	}
	var e struct {
		Code    int    `json:"code"`
		Message string `json:"message"`
	}
	if err := json.Unmarshal(raw, &e); err != nil {
		t.Fatalf("unmarshal rpc error %s: %v", raw, err)
	}
	return e.Code, e.Message
}

func TestLifecycleProtocolConformance(t *testing.T) {
	root := t.TempDir()
	mainPath := filepath.Join(root, "main.oak")
	source := "package main\n\nmain: (): i32 = 42\n"
	writeFile(t, mainPath, source)
	uri := fileURI(mainPath)

	c, _ := startRawServer(t)

	// 1. Before initialize: requests other than initialize must return -32002.
	for _, tc := range []struct {
		method string
		params interface{}
	}{
		{"textDocument/hover", map[string]interface{}{"textDocument": map[string]string{"uri": uri}, "position": lsp.Position{Line: 2, Character: 0}}},
		{"textDocument/formatting", map[string]interface{}{"textDocument": map[string]string{"uri": uri}}},
		{"shutdown", nil},
	} {
		result, failure := c.reply(tc.method, tc.params)
		if result != nil {
			t.Fatalf("%s before initialize returned result %s, want error -32002", tc.method, result)
		}
		if code, _ := decodeRPCError(t, failure); code != jsonRPCServerNotInitialized {
			t.Fatalf("%s before initialize error code = %d, want %d", tc.method, code, jsonRPCServerNotInitialized)
		}
	}

	// 2. Notifications other than exit before initialize must be dropped silently.
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source},
	})

	// 3. First initialize must succeed, advertise formatting + serverInfo.version,
	// and be the very next frame (proving the pre-init didOpen published nothing).
	c.next++
	initID := c.next
	c.send(map[string]interface{}{"id": initID, "method": "initialize", "params": map[string]interface{}{"capabilities": map[string]interface{}{}}})
	firstFrame := c.read()
	var initEnv struct {
		ID     *int `json:"id"`
		Result struct {
			Capabilities struct {
				Formatting bool `json:"documentFormattingProvider"`
			} `json:"capabilities"`
			ServerInfo struct {
				Name    string `json:"name"`
				Version string `json:"version"`
			} `json:"serverInfo"`
		} `json:"result"`
		Error json.RawMessage `json:"error"`
	}
	if err := json.Unmarshal(firstFrame, &initEnv); err != nil {
		t.Fatalf("unmarshal initialize response: %v (%s)", err, firstFrame)
	}
	if initEnv.ID == nil || *initEnv.ID != initID || initEnv.Error != nil {
		t.Fatalf("expected direct initialize response (no stray pre-init notifications), got %s", firstFrame)
	}
	if !initEnv.Result.Capabilities.Formatting {
		t.Fatalf("initialize must advertise documentFormattingProvider: %s", firstFrame)
	}
	if initEnv.Result.ServerInfo.Name != "oak" || initEnv.Result.ServerInfo.Version == "" {
		t.Fatalf("serverInfo = %+v, want name=oak and non-empty version", initEnv.Result.ServerInfo)
	}
	c.notify("initialized", map[string]interface{}{})

	// 4. Second initialize must be rejected with -32600.
	_, failure := c.reply("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	if code, _ := decodeRPCError(t, failure); code != jsonRPCInvalidRequest {
		t.Fatalf("second initialize error code = %d, want %d", code, jsonRPCInvalidRequest)
	}

	// 5. Client JSON-RPC responses (both result and error, empty method) must be
	// ignored silently — never answered with -32601.
	c.send(map[string]interface{}{"id": 900, "result": nil})
	c.send(map[string]interface{}{"id": 901, "error": map[string]interface{}{"code": -32601, "message": "client error"}})
	// A request with no method and no result/error returns -32600.
	c.send(map[string]interface{}{"id": 902})
	frame := c.read()
	var noMethodEnv struct {
		ID    *int            `json:"id"`
		Error json.RawMessage `json:"error"`
	}
	if err := json.Unmarshal(frame, &noMethodEnv); err != nil {
		t.Fatalf("unmarshal frame: %v (%s)", err, frame)
	}
	if noMethodEnv.ID == nil || *noMethodEnv.ID != 902 {
		t.Fatalf("client responses 900/901 must be ignored; expected reply for 902, got %s", frame)
	}
	if code, _ := decodeRPCError(t, noMethodEnv.Error); code != jsonRPCInvalidRequest {
		t.Fatalf("empty method request code = %d, want %d", code, jsonRPCInvalidRequest)
	}

	// 6. Shutdown succeeds with null.
	if res := c.request("shutdown", nil); string(res) != "null" {
		t.Fatalf("shutdown = %s, want null", res)
	}

	// 7. Notifications after shutdown are dropped silently.
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source},
	})

	// 8. Any request after shutdown must return -32600.
	for _, method := range []string{"textDocument/hover", "textDocument/formatting", "initialize", "shutdown"} {
		result, failure := c.reply(method, map[string]interface{}{"textDocument": map[string]string{"uri": uri}, "position": lsp.Position{}})
		if result != nil {
			t.Fatalf("%s after shutdown returned result %s, want error -32600", method, result)
		}
		if code, _ := decodeRPCError(t, failure); code != jsonRPCInvalidRequest {
			t.Fatalf("%s after shutdown code = %d, want %d", method, code, jsonRPCInvalidRequest)
		}
	}

	// 9. exit after shutdown ends cleanly with nil error (exit status 0).
	c.notify("exit", nil)
	select {
	case err := <-c.done:
		if err != nil {
			t.Fatalf("exit after shutdown returned error: %v", err)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("server did not exit after shutdown + exit")
	}
}

func TestExitWithoutShutdownReturnsError(t *testing.T) {
	t.Run("before_initialize", func(t *testing.T) {
		c, _ := startRawServer(t)
		c.notify("exit", nil)
		select {
		case err := <-c.done:
			if !errors.Is(err, ErrExitWithoutShutdown) {
				t.Fatalf("exit before initialize returned %v, want ErrExitWithoutShutdown", err)
			}
		case <-time.After(5 * time.Second):
			t.Fatal("server did not exit")
		}
	})

	t.Run("after_initialize", func(t *testing.T) {
		c, _ := startRawServer(t)
		c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
		c.notify("initialized", map[string]interface{}{})
		c.notify("exit", nil)
		select {
		case err := <-c.done:
			if !errors.Is(err, ErrExitWithoutShutdown) {
				t.Fatalf("exit without shutdown returned %v, want ErrExitWithoutShutdown", err)
			}
		case <-time.After(5 * time.Second):
			t.Fatal("server did not exit")
		}
	})
}

func TestReadFrameBoundsHeaders(t *testing.T) {
	t.Run("oversized_header_line", func(t *testing.T) {
		hugeHeader := "X-Hostile: " + strings.Repeat("A", MaxHeaderLineBytes+128) + "\r\n\r\n"
		err := Serve(strings.NewReader(hugeHeader), io.Discard, io.Discard)
		if err == nil || !strings.Contains(err.Error(), "header line exceeds") {
			t.Fatalf("oversized header line err = %v, want 'header line exceeds'", err)
		}
	})

	t.Run("too_many_headers", func(t *testing.T) {
		var b strings.Builder
		for i := 0; i < MaxHeaderCount+2; i++ {
			fmt.Fprintf(&b, "X-Header-%d: v\r\n", i)
		}
		b.WriteString("Content-Length: 2\r\n\r\n{}")
		err := Serve(strings.NewReader(b.String()), io.Discard, io.Discard)
		if err == nil || !strings.Contains(err.Error(), "header count exceeds") {
			t.Fatalf("too many headers err = %v, want 'header count exceeds'", err)
		}
	})

	t.Run("truncated_header_eof", func(t *testing.T) {
		err := Serve(strings.NewReader("Content-Length: 10\r\n"), io.Discard, io.Discard)
		if !errors.Is(err, io.ErrUnexpectedEOF) {
			t.Fatalf("truncated header err = %v, want io.ErrUnexpectedEOF", err)
		}
	})
}

func TestClientURISpellingAndVersionEchoed(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/uriecho\n")
	filePath := filepath.Join(root, "a+b.oak")
	cleanSrc := "package main\n\nhelper: (): i32 = 7\n\nmain: (): i32 = helper()\n"
	brokenSrc := "package main\n\nhelper: (): i32 = true\n\nmain: (): i32 = helper()\n"
	writeFile(t, filePath, cleanSrc)

	// Use a client URI spelling with host "localhost" and percent-encoded '+'.
	clientURI := "file://localhost" + filepath.ToSlash(root) + "/a%2Bb.oak"

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})

	awaitPublish := func() (uri string, version *int, diags []map[string]interface{}) {
		t.Helper()
		for {
			msg := c.read()
			var env struct {
				Method string `json:"method"`
				Params struct {
					URI         string                   `json:"uri"`
					Version     *int                     `json:"version"`
					Diagnostics []map[string]interface{} `json:"diagnostics"`
				} `json:"params"`
			}
			if err := json.Unmarshal(msg, &env); err != nil {
				t.Fatal(err)
			}
			if env.Method == "textDocument/publishDiagnostics" {
				return env.Params.URI, env.Params.Version, env.Params.Diagnostics
			}
		}
	}

	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": clientURI, "languageId": "oak", "version": 1, "text": cleanSrc},
	})
	gotURI, gotVer, gotDiags := awaitPublish()
	if gotURI != clientURI {
		t.Fatalf("didOpen published uri = %q, want exact client uri %q", gotURI, clientURI)
	}
	if gotVer == nil || *gotVer != 1 {
		t.Fatalf("didOpen published version = %v, want 1", gotVer)
	}
	if len(gotDiags) != 0 {
		t.Fatalf("clean doc diagnostics = %v, want empty", gotDiags)
	}

	// Definition echoes the exact client URI.
	defRaw := c.request("textDocument/definition", map[string]interface{}{
		"textDocument": map[string]string{"uri": clientURI},
		"position":     lsp.Position{Line: 4, Character: 18},
	})
	var loc wireLocation
	if err := json.Unmarshal(defRaw, &loc); err != nil || loc.URI != clientURI {
		t.Fatalf("definition = %s (%v), want uri %q", defRaw, err, clientURI)
	}

	// Edit with version 7 -> published diagnostics echo client URI and version 7.
	c.notify("textDocument/didChange", map[string]interface{}{
		"textDocument":   map[string]interface{}{"uri": clientURI, "version": 7},
		"contentChanges": []map[string]interface{}{{"text": brokenSrc}},
	})
	gotURI, gotVer, gotDiags = awaitPublish()
	if gotURI != clientURI {
		t.Fatalf("didChange published uri = %q, want %q", gotURI, clientURI)
	}
	if gotVer == nil || *gotVer != 7 {
		t.Fatalf("didChange published version = %v, want 7", gotVer)
	}
	if len(gotDiags) == 0 {
		t.Fatal("broken doc must publish diagnostics")
	}

	// Close echoes exact client URI and clears diagnostics.
	c.notify("textDocument/didClose", map[string]interface{}{
		"textDocument": map[string]string{"uri": clientURI},
	})
	gotURI, _, gotDiags = awaitPublish()
	if gotURI != clientURI || len(gotDiags) != 0 {
		t.Fatalf("didClose published uri=%q diags=%v, want uri=%q empty", gotURI, gotDiags, clientURI)
	}
}

func TestIncrementalRangeDidChange(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "oak.mod"), "module example.com/incr\n")
	mainPath := filepath.Join(root, "main.oak")
	// Include CRLF and an astral emoji (2 UTF-16 code units) on line 2.
	source := "package main\r\n\r\n// 😀 note\r\nmain: (): i32 = 1\r\n"
	writeFile(t, mainPath, source)
	uri := fileURI(mainPath)

	c := startServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source},
	})
	if diags := c.awaitDiagnostics(uri); len(diags) != 0 {
		t.Fatalf("initial clean file diagnostics = %v", diags)
	}

	// Replace "1" on line 3 [16..17) with "true" AND replace "note" after the
	// astral emoji on line 2 (UTF-16 offsets: "// " = 3, "😀" = 2, " " = 1 => col 6..10).
	c.notify("textDocument/didChange", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": uri, "version": 2},
		"contentChanges": []map[string]interface{}{
			{
				"range": map[string]interface{}{
					"start": map[string]int{"line": 2, "character": 6},
					"end":   map[string]int{"line": 2, "character": 10},
				},
				"text": "updated",
			},
			{
				"range": map[string]interface{}{
					"start": map[string]int{"line": 3, "character": 16},
					"end":   map[string]int{"line": 3, "character": 17},
				},
				"text": "true",
			},
		},
	})
	diags := c.awaitDiagnostics(uri)
	if len(diags) == 0 {
		t.Fatal("incremental ranged edit introducing type error must publish diagnostics")
	}

	// Apply an invalid reversed range: server must ignore it safely without crashing.
	c.notify("textDocument/didChange", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": uri, "version": 3},
		"contentChanges": []map[string]interface{}{
			{
				"range": map[string]interface{}{
					"start": map[string]int{"line": 3, "character": 10},
					"end":   map[string]int{"line": 3, "character": 2},
				},
				"text": "nope",
			},
		},
	})

	// Fix "true" -> "42" via incremental range edit -> diagnostics clear!
	c.notify("textDocument/didChange", map[string]interface{}{
		"textDocument": map[string]interface{}{"uri": uri, "version": 4},
		"contentChanges": []map[string]interface{}{
			{
				"range": map[string]interface{}{
					"start": map[string]int{"line": 3, "character": 16},
					"end":   map[string]int{"line": 3, "character": 20},
				},
				"text": "42",
			},
		},
	})
	if diags := c.awaitDiagnostics(uri); len(diags) != 0 {
		t.Fatalf("incremental fix must clear diagnostics, got %v", diags)
	}
	hover := c.request("textDocument/hover", map[string]interface{}{
		"textDocument": map[string]string{"uri": uri},
		"position":     lsp.Position{Line: 3, Character: 1},
	})
	if !strings.Contains(string(hover), "main") || !strings.Contains(string(hover), "i32") {
		t.Fatalf("hover after incremental edits = %s", hover)
	}
}
