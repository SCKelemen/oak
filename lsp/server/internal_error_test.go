package server

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"io"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/lsp"
)

// serverLog collects the server's log; the session writes it on its own
// goroutine.
type serverLog struct {
	mu   sync.Mutex
	text bytes.Buffer
}

func (l *serverLog) Write(p []byte) (int, error) {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.text.Write(p)
}

func (l *serverLog) String() string {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.text.String()
}

// startLoggedServer is startServer with the server's log kept.
func startLoggedServer(t *testing.T) (*client, *serverLog) {
	t.Helper()
	log := &serverLog{}
	clientToServer, serverIn := io.Pipe()
	serverOut, serverToClient := io.Pipe()
	c := &client{t: t, writer: serverIn, reader: bufio.NewReader(serverOut), done: make(chan error, 1)}
	go func() { c.done <- Serve(clientToServer, serverToClient, log) }()
	t.Cleanup(func() {
		c.notify("exit", nil)
		select {
		case err := <-c.done:
			if err != nil && !errors.Is(err, ErrExitWithoutShutdown) {
				t.Errorf("the session ended with %v", err)
			}
		case <-time.After(5 * time.Second):
			t.Error("server did not exit")
		}
	})
	return c, log
}

// reply sends a request and returns its result and its error, whichever
// the server answered with.
func (c *client) reply(method string, params interface{}) (result, failure json.RawMessage) {
	c.t.Helper()
	c.next++
	id := c.next
	c.send(map[string]interface{}{"id": id, "method": method, "params": params})
	for {
		var envelope struct {
			ID     *int            `json:"id"`
			Result json.RawMessage `json:"result"`
			Error  json.RawMessage `json:"error"`
		}
		if err := json.Unmarshal(c.read(), &envelope); err != nil {
			c.t.Fatal(err)
		}
		if envelope.ID != nil && *envelope.ID == id {
			return envelope.Result, envelope.Error
		}
	}
}

// A compiler panic while a package is analyzed is one OAK-I0001 diagnostic
// on the open document, the line a command would print goes to the log
// without a Go stack, and the server analyzes the next edit as if nothing
// had happened (docs/spec/15-diagnostics.md §13.1).
func TestCompilerPanicIsADiagnosticAndTheServerContinues(t *testing.T) {
	t.Setenv(ice.BacktraceEnv, "")
	root := t.TempDir()
	path := filepath.Join(root, "main.oak")
	source := "main: (): i32 = {\n  k: i32 = 40\n  k + 2\n}\n"
	writeFile(t, path, source)
	uri := fileURI(path)
	c, log := startLoggedServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source}})
	if diags := c.awaitDiagnostics(uri); len(diags) != 0 {
		t.Fatalf("a clean file must have no diagnostics: %v", diags)
	}

	change := func(version int, text string) []map[string]interface{} {
		c.notify("textDocument/didChange", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "version": version}, "contentChanges": []map[string]interface{}{{"text": text}}})
		return c.awaitDiagnostics(uri)
	}

	// The checker panics on the next analysis.
	remove := ice.OnEnter(func(p ice.Phase) {
		if p == ice.TypeCheck {
			panic("injected into the checker")
		}
	})
	defer remove()
	diags := change(2, source+"\n")
	remove()
	if len(diags) != 1 {
		t.Fatalf("a compiler panic must be exactly one diagnostic, got %v", diags)
	}
	message, _ := diags[0]["message"].(string)
	if diags[0]["code"] != "OAK-I0001" || diags[0]["severity"] != float64(1) {
		t.Errorf("diagnostic = %v, want an error with code OAK-I0001", diags[0])
	}
	for _, want := range []string{
		"internal compiler error in type checking: injected into the checker",
		"(oak " + ice.Version() + ", ",
		"please report it at " + ice.ReportURL,
	} {
		if !strings.Contains(message, want) {
			t.Errorf("the diagnostic's message lacks %q:\n%s", want, message)
		}
	}
	if strings.Contains(message, "goroutine") || strings.Contains(message, "\n") {
		t.Errorf("the message must be one line without a stack:\n%s", message)
	}
	logged := log.String()
	if strings.Count(logged, "error[OAK-I0001]: internal compiler error in type checking: injected into the checker") != 1 || strings.Count(logged, "\n") != 1 {
		t.Errorf("the log must hold the one line a command prints:\n%s", logged)
	}
	if strings.Contains(logged, "goroutine") {
		t.Errorf("the log shows a Go stack without %s:\n%s", ice.BacktraceEnv, logged)
	}

	// The next edit is analyzed: a type error is reported as itself, and
	// fixing it clears the diagnostics.
	diags = change(3, strings.Replace(source, "k: i32 = 40", "k: i32 = true", 1))
	if len(diags) == 0 {
		t.Fatal("the type error after the panic must be published")
	}
	for _, d := range diags {
		if d["code"] == "OAK-I0001" {
			t.Errorf("the internal error outlived the analysis that had it: %v", d)
		}
	}
	if diags := change(4, source); len(diags) != 0 {
		t.Fatalf("the fixed file must have no diagnostics: %v", diags)
	}
	if hover := c.request("textDocument/hover", map[string]interface{}{"textDocument": map[string]string{"uri": uri}, "position": lsp.Position{Line: 2, Character: 2}}); !strings.Contains(string(hover), "k: i32") {
		t.Errorf("hover after the panic = %s", hover)
	}
}

// A request whose handling panics is answered with a JSON-RPC internal
// error, a notification with nothing, and the session goes on. With
// OAK_BACKTRACE set the log also holds the Go stack.
func TestRequestPanicIsAnErrorReplyAndTheServerContinues(t *testing.T) {
	t.Setenv(ice.BacktraceEnv, "1")
	root := t.TempDir()
	path := filepath.Join(root, "main.oak")
	source := "main: (): i32 = {\n  k: i32 = 40\n  k + 2\n}\n"
	writeFile(t, path, source)
	uri := fileURI(path)
	c, log := startLoggedServer(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	c.notify("textDocument/didOpen", map[string]interface{}{"textDocument": map[string]interface{}{"uri": uri, "languageId": "oak", "version": 1, "text": source}})
	if diags := c.awaitDiagnostics(uri); len(diags) != 0 {
		t.Fatalf("a clean file must have no diagnostics: %v", diags)
	}

	// The next message the server handles panics, once.
	var armed atomic.Bool
	remove := ice.OnEnter(func(p ice.Phase) {
		if p == ice.Driver && armed.CompareAndSwap(true, false) {
			panic("injected into a request")
		}
	})
	defer remove()
	hover := map[string]interface{}{"textDocument": map[string]string{"uri": uri}, "position": lsp.Position{Line: 2, Character: 2}}

	armed.Store(true)
	result, failure := c.reply("textDocument/hover", hover)
	var rpcError struct {
		Code    int    `json:"code"`
		Message string `json:"message"`
	}
	if failure == nil || json.Unmarshal(failure, &rpcError) != nil {
		t.Fatalf("a request that panics must be answered with an error, got result %s error %s", result, failure)
	}
	if rpcError.Code != -32603 || !strings.Contains(rpcError.Message, "internal compiler error in the command driver: injected into a request") {
		t.Errorf("error = %d %q, want JSON-RPC internal error -32603 naming the panic", rpcError.Code, rpcError.Message)
	}
	if armed.Load() {
		t.Fatal("the hook did not fire")
	}

	// The same request is answered now, a notification that panics is
	// dropped without ending the session, and the request after it is
	// answered too.
	if answer := c.request("textDocument/hover", hover); !strings.Contains(string(answer), "k: i32") {
		t.Errorf("hover after the panic = %s", answer)
	}
	armed.Store(true)
	c.notify("textDocument/didSave", map[string]interface{}{"textDocument": map[string]string{"uri": uri}})
	if answer := c.request("textDocument/hover", hover); !strings.Contains(string(answer), "k: i32") {
		t.Errorf("hover after a notification that panicked = %s", answer)
	}
	if armed.Load() {
		t.Fatal("the notification did not reach the hook")
	}

	logged := log.String()
	if strings.Count(logged, "error[OAK-I0001]: internal compiler error in the command driver: injected into a request") != 2 {
		t.Errorf("the log must hold one line for each panic:\n%s", logged)
	}
	if !strings.Contains(logged, "goroutine ") || !strings.Contains(logged, "server.(*Server).handle") {
		t.Errorf("with %s=1 the log must hold the Go stack of the request:\n%s", ice.BacktraceEnv, logged)
	}
}
