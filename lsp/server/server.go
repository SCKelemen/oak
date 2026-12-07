package server

// The Oak language server (docs/spec/115-tooling.md section 4): `oak lsp`
// speaks the Language Server Protocol over stdio — JSON-RPC 2.0 messages in
// Content-Length frames — and answers from the same compiler pipeline every
// other tool uses. Open documents are compiled through an overlay
// (compiler.Compilation.WithOverlay), so the editor's unsaved text is what
// the checker sees and nothing is ever written to disk. Diagnostics are the
// semantic model's, hover is the checked type of the identifier under the
// cursor, definition finds the declaration in the same package, document
// symbols are the top-level declarations, and semantic tokens classify the
// scanner's tokens for highlighting. The server never opens a socket.

import (
	"bufio"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/url"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// LSP wire forms: the lsp package's Position/Range/Location carry no JSON
// tags (they are shared with the diagnostics' own serialization), so the
// server renders them with the protocol's lowercase keys.
type wirePosition struct {
	Line      int `json:"line"`
	Character int `json:"character"`
}

type wireRange struct {
	Start wirePosition `json:"start"`
	End   wirePosition `json:"end"`
}

type wireLocation struct {
	URI   string    `json:"uri"`
	Range wireRange `json:"range"`
}

func wirePos(p lsp.Position) wirePosition { return wirePosition{Line: p.Line, Character: p.Character} }

func wireRng(r lsp.Range) wireRange { return wireRange{Start: wirePos(r.Start), End: wirePos(r.End)} }

// MaxMessageBytes bounds one JSON-RPC message body.
const MaxMessageBytes = 16 << 20

// MaxHeaderLineBytes bounds a single LSP header line so a hostile stream
// cannot exhaust memory before a newline arrives.
const MaxHeaderLineBytes = 64 << 10

// MaxHeaderCount bounds the number of headers in a single LSP frame.
const MaxHeaderCount = 64

// MaxSourceBytes bounds the size of any on-disk source or manifest file the
// server will inspect or read while analyzing a package directory.
const MaxSourceBytes = 16 << 20

// ErrExitWithoutShutdown is returned by Serve when an `exit` notification
// arrives without a preceding `shutdown` request (LSP 3.17).
var ErrExitWithoutShutdown = errors.New("exit received without prior shutdown")

// JSON-RPC 2.0 and LSP error codes (jsonRPCInternalError lives in
// internal_error.go).
const (
	jsonRPCInvalidRequest       = -32600
	jsonRPCMethodNotFound       = -32601
	jsonRPCInvalidParams        = -32602
	jsonRPCServerNotInitialized = -32002
)

// Server is one language server session over a reader/writer pair.
type Server struct {
	in  *bufio.Reader
	out io.Writer
	log io.Writer

	initialized  bool
	shuttingDown bool

	mu     sync.Mutex
	docs   map[string]string // absolute path -> text
	models map[string]*analysis
	// checked is each package directory's last model that compiled:
	// completion reads it while the document is mid-edit and does not.
	checked map[string]*compiler.SemanticModel

	// Per-document metadata, single-file fallback caches (for flat
	// directories of unrelated .oak files), and unopened-file tracking.
	docVersions    map[string]int
	docURIs        map[string]string
	fileModels     map[string]*analysis
	fileChecked    map[string]*compiler.SemanticModel
	publishedFiles map[string]map[string]bool

	prover         *proverState
	proofCacheHits atomic.Int64
}

// analysis is the last compilation of a package directory or single file.
type analysis struct {
	model *compiler.SemanticModel
	err   error
}

func newServer(in io.Reader, out, log io.Writer) *Server {
	if log == nil {
		log = io.Discard
	}
	return &Server{
		in:             bufio.NewReaderSize(in, 1<<16),
		out:            out,
		log:            log,
		docs:           map[string]string{},
		models:         map[string]*analysis{},
		checked:        map[string]*compiler.SemanticModel{},
		docVersions:    map[string]int{},
		docURIs:        map[string]string{},
		fileModels:     map[string]*analysis{},
		fileChecked:    map[string]*compiler.SemanticModel{},
		publishedFiles: map[string]map[string]bool{},
	}
}

func serverVersion() string {
	if v := ice.Version(); v != "" && v != "dev" {
		return v
	}
	return "0.1.0"
}

// Serve runs a session until `exit`, the input closes, or a malformed frame
// arrives (which ends the session with an error rather than being partially
// processed).
func Serve(in io.Reader, out, log io.Writer) error {
	s := newServer(in, out, log)
	return s.serve()
}

func (s *Server) serve() error {
	for {
		body, err := s.readFrame()
		if err != nil {
			if errors.Is(err, io.EOF) {
				return nil
			}
			return err
		}
		var message struct {
			ID     json.RawMessage `json:"id"`
			Method string          `json:"method"`
			Params json.RawMessage `json:"params"`
			Result json.RawMessage `json:"result"`
			Error  json.RawMessage `json:"error"`
		}
		if err := json.Unmarshal(body, &message); err != nil {
			return fmt.Errorf("malformed JSON-RPC message: %w", err)
		}
		// Ignore JSON-RPC responses sent by the client (id with result/error
		// and no method) instead of treating them as unknown requests.
		if message.Method == "" && message.ID != nil && (message.Result != nil || message.Error != nil) {
			continue
		}
		if message.Method == "exit" {
			if s.shuttingDown {
				return nil
			}
			return ErrExitWithoutShutdown
		}
		if exit := s.handle(message.ID, message.Method, message.Params); exit {
			return nil
		}
	}
}

// readFrame reads one Content-Length framed message with bounded header line
// lengths and header counts.
func (s *Server) readFrame() ([]byte, error) {
	length := -1
	headers := 0
	for {
		line, err := readHeaderLine(s.in)
		if err != nil {
			if errors.Is(err, io.EOF) && headers > 0 {
				return nil, io.ErrUnexpectedEOF
			}
			return nil, err
		}
		line = strings.TrimRight(line, "\r\n")
		if line == "" {
			break
		}
		headers++
		if headers > MaxHeaderCount {
			return nil, fmt.Errorf("header count exceeds %d", MaxHeaderCount)
		}
		name, value, ok := strings.Cut(line, ":")
		if !ok {
			return nil, fmt.Errorf("malformed header %q", line)
		}
		if strings.EqualFold(strings.TrimSpace(name), "Content-Length") {
			n, err := strconv.Atoi(strings.TrimSpace(value))
			if err != nil || n < 0 {
				return nil, fmt.Errorf("malformed Content-Length %q", value)
			}
			if n > MaxMessageBytes {
				return nil, fmt.Errorf("message of %d bytes exceeds %d", n, MaxMessageBytes)
			}
			length = n
		}
	}
	if length < 0 {
		return nil, errors.New("frame without Content-Length")
	}
	body := make([]byte, length)
	if _, err := io.ReadFull(s.in, body); err != nil {
		return nil, err
	}
	return body, nil
}

// readHeaderLine reads a single '\n'-terminated header line capped at
// MaxHeaderLineBytes without unbounded buffering.
func readHeaderLine(r *bufio.Reader) (string, error) {
	var buf []byte
	for {
		frag, err := r.ReadSlice('\n')
		if len(buf)+len(frag) > MaxHeaderLineBytes {
			return "", fmt.Errorf("header line exceeds %d bytes", MaxHeaderLineBytes)
		}
		if err == nil {
			if len(buf) == 0 {
				return string(frag), nil
			}
			buf = append(buf, frag...)
			return string(buf), nil
		}
		if errors.Is(err, bufio.ErrBufferFull) {
			buf = append(buf, frag...)
			continue
		}
		if errors.Is(err, io.EOF) && (len(buf) > 0 || len(frag) > 0) {
			return "", io.ErrUnexpectedEOF
		}
		return "", err
	}
}

func (s *Server) send(payload interface{}) {
	body, err := json.Marshal(payload)
	if err != nil {
		fmt.Fprintf(s.log, "oak lsp: encode: %v\n", err)
		return
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	fmt.Fprintf(s.out, "Content-Length: %d\r\n\r\n", len(body))
	s.out.Write(body)
}

func (s *Server) reply(id json.RawMessage, result interface{}) {
	if id == nil {
		return
	}
	s.send(map[string]interface{}{"jsonrpc": "2.0", "id": id, "result": result})
}

func (s *Server) replyError(id json.RawMessage, code int, message string) {
	if id == nil {
		return
	}
	s.send(map[string]interface{}{"jsonrpc": "2.0", "id": id, "error": map[string]interface{}{"code": code, "message": message}})
}

func (s *Server) notify(method string, params interface{}) {
	s.send(map[string]interface{}{"jsonrpc": "2.0", "method": method, "params": params})
}

// semanticTokenTypes is the legend, in index order.
var semanticTokenTypes = []string{"keyword", "function", "variable", "type", "string", "number", "comment", "operator", "namespace", "property", "enumMember"}

const (
	tokKeyword = iota
	tokFunction
	tokVariable
	tokType
	tokString
	tokNumber
	tokComment
	tokOperator
	tokNamespace
	tokProperty
	tokEnumMember
)

// contentChange is one element of textDocument/didChange's contentChanges.
type contentChange struct {
	Range *wireRange `json:"range"`
	Text  string     `json:"text"`
}

// dispatch handles one message; it reports whether the session should end.
func (s *Server) dispatch(id json.RawMessage, method string, params json.RawMessage) bool {
	if s.shuttingDown {
		if id != nil {
			s.replyError(id, jsonRPCInvalidRequest, "invalid request: server is shutting down")
		}
		return false
	}
	if !s.initialized && method != "initialize" {
		if id != nil {
			s.replyError(id, jsonRPCServerNotInitialized, "server not initialized")
		}
		return false
	}
	if method == "" {
		if id != nil {
			s.replyError(id, jsonRPCInvalidRequest, "invalid request: missing method")
		}
		return false
	}
	switch method {
	case "initialize":
		if s.initialized {
			s.replyError(id, jsonRPCInvalidRequest, "invalid request: server already initialized")
			return false
		}
		s.initialized = true
		s.reply(id, map[string]interface{}{
			"capabilities": map[string]interface{}{
				"textDocumentSync":           1,
				"hoverProvider":              true,
				"definitionProvider":         true,
				"referencesProvider":         true,
				"documentSymbolProvider":     true,
				"documentFormattingProvider": true,
				"completionProvider":         map[string]interface{}{"triggerCharacters": []string{"."}},
				"signatureHelpProvider":      map[string]interface{}{"triggerCharacters": []string{"(", ","}},
				"codeLensProvider":           map[string]interface{}{"resolveProvider": false},
				"executeCommandProvider":     map[string]interface{}{"commands": []string{cmdProveFile, cmdProveTheorem}},
				"semanticTokensProvider": map[string]interface{}{
					"legend": map[string]interface{}{"tokenTypes": semanticTokenTypes, "tokenModifiers": []string{}},
					"full":   true,
				},
			},
			"serverInfo": map[string]string{"name": "oak", "version": serverVersion()},
		})
	case "initialized", "$/cancelRequest", "textDocument/willSave", "workspace/didChangeConfiguration":
	case "shutdown":
		s.shuttingDown = true
		s.reply(id, nil)
	case "textDocument/didOpen":
		var p struct {
			TextDocument struct {
				URI     string `json:"uri"`
				Version *int   `json:"version"`
				Text    string `json:"text"`
			} `json:"textDocument"`
		}
		if path, ok := s.decode(id, params, &p, p.TextDocument.URI); ok {
			s.didOpen(path, p.TextDocument.URI, p.TextDocument.Version, p.TextDocument.Text)
		}
	case "textDocument/didChange":
		var p struct {
			TextDocument struct {
				URI     string `json:"uri"`
				Version *int   `json:"version"`
			} `json:"textDocument"`
			ContentChanges []contentChange `json:"contentChanges"`
		}
		if path, ok := s.decode(id, params, &p, p.TextDocument.URI); ok && len(p.ContentChanges) != 0 {
			s.didChange(path, p.TextDocument.URI, p.TextDocument.Version, p.ContentChanges)
		}
	case "textDocument/didSave":
		var p struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
			Text *string `json:"text"`
		}
		if path, ok := s.decode(id, params, &p, p.TextDocument.URI); ok {
			if p.Text != nil {
				s.mu.Lock()
				s.docs[path] = *p.Text
				s.mu.Unlock()
			}
			dir := filepath.Dir(path)
			s.onDidSave(path)
			s.reanalyzeOtherDirs(dir)
		}
	case "textDocument/didClose":
		var p struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
		}
		if path, ok := s.decode(id, params, &p, p.TextDocument.URI); ok {
			s.didClose(path, p.TextDocument.URI)
		}
	case "workspace/didChangeWatchedFiles":
		var p struct {
			Changes []struct {
				URI  string `json:"uri"`
				Type int    `json:"type"`
			} `json:"changes"`
		}
		_ = json.Unmarshal(params, &p)
		s.reanalyzeOpenDirs()
	case "textDocument/hover":
		var p positionParams
		if path, ok := s.decode(id, params, &p, p.TextDocument.URI); ok {
			s.reply(id, s.richHover(path, p.Position))
		}
	case "textDocument/definition":
		var p positionParams
		if path, ok := s.decode(id, params, &p, p.TextDocument.URI); ok {
			s.reply(id, s.richDefinition(path, p.Position))
		}
	case "textDocument/references":
		var p referencesParams
		if path, ok := s.decode(id, params, &p, p.TextDocument.URI); ok {
			s.reply(id, s.references(path, p.Position, p.Context.IncludeDeclaration))
		}
	case "textDocument/completion":
		var p positionParams
		if path, ok := s.decode(id, params, &p, p.TextDocument.URI); ok {
			s.reply(id, s.completion(path, p.Position))
		}
	case "textDocument/signatureHelp":
		var p positionParams
		if path, ok := s.decode(id, params, &p, p.TextDocument.URI); ok {
			s.reply(id, s.signatureHelp(path, p.Position))
		}
	case "textDocument/documentSymbol":
		var p struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
		}
		if path, ok := s.decode(id, params, &p, p.TextDocument.URI); ok {
			s.reply(id, s.richDocumentSymbols(path))
		}
	case "textDocument/formatting":
		var p struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
		}
		if path, ok := s.decode(id, params, &p, p.TextDocument.URI); ok {
			s.reply(id, s.formatDocument(path))
		}
	case "textDocument/semanticTokens/full":
		var p struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
		}
		if path, ok := s.decode(id, params, &p, p.TextDocument.URI); ok {
			s.reply(id, map[string]interface{}{"data": s.richSemanticTokens(path)})
		}
	case "textDocument/codeLens":
		var p struct {
			TextDocument struct {
				URI string `json:"uri"`
			} `json:"textDocument"`
		}
		if path, ok := s.decode(id, params, &p, p.TextDocument.URI); ok {
			s.reply(id, s.codeLenses(path))
		}
	case "workspace/executeCommand":
		var p struct {
			Command   string            `json:"command"`
			Arguments []json.RawMessage `json:"arguments"`
		}
		if err := json.Unmarshal(params, &p); err != nil {
			s.replyError(id, -32602, "invalid params: "+err.Error())
		} else if result, rpcErr := s.executeCommand(p.Command, p.Arguments); rpcErr != nil {
			s.replyError(id, rpcErr.code, rpcErr.message)
		} else {
			s.reply(id, result)
		}
	default:
		if id != nil {
			s.replyError(id, jsonRPCMethodNotFound, "method not found: "+method)
		}
	}
	return false
}

type positionParams struct {
	TextDocument struct {
		URI string `json:"uri"`
	} `json:"textDocument"`
	Position lsp.Position `json:"position"`
}

// decode unmarshals params and resolves the document URI. The uri argument
// is read after unmarshaling through the pointer, so callers pass the field
// of the struct they decode into.
func (s *Server) decode(id json.RawMessage, params json.RawMessage, into interface{}, _ string) (string, bool) {
	if err := json.Unmarshal(params, into); err != nil {
		s.replyError(id, -32602, "invalid params: "+err.Error())
		return "", false
	}
	uri := uriOf(into)
	path, err := uriPath(uri)
	if err != nil {
		s.replyError(id, -32602, err.Error())
		return "", false
	}
	return path, true
}

// uriOf digs the textDocument.uri out of decoded params via JSON.
func uriOf(params interface{}) string {
	data, _ := json.Marshal(params)
	var shape struct {
		TextDocument struct {
			URI string `json:"uri"`
		} `json:"textDocument"`
	}
	_ = json.Unmarshal(data, &shape)
	return shape.TextDocument.URI
}

// uriPath converts a file: URI to an absolute path; any other scheme is
// rejected.
func uriPath(uri string) (string, error) {
	u, err := url.Parse(uri)
	if err != nil {
		return "", fmt.Errorf("invalid document uri %q", uri)
	}
	if u.Scheme != "file" {
		return "", fmt.Errorf("unsupported document uri scheme %q (only file:)", u.Scheme)
	}
	path := u.Path
	if path == "" {
		return "", fmt.Errorf("document uri %q has no path", uri)
	}
	return filepath.Abs(filepath.FromSlash(path))
}

func fileURI(path string) string {
	return (&url.URL{Scheme: "file", Path: filepath.ToSlash(path)}).String()
}

// open records a document and re-analyzes its package.
func (s *Server) open(path, text string) {
	s.didOpen(path, "", nil, text)
}

func (s *Server) didOpen(path, rawURI string, version *int, text string) {
	s.mu.Lock()
	s.docs[path] = text
	if rawURI != "" {
		s.docURIs[path] = rawURI
	}
	if version != nil {
		s.docVersions[path] = *version
	} else {
		delete(s.docVersions, path)
	}
	s.mu.Unlock()
	s.analyze(filepath.Dir(path))
}

func (s *Server) didChange(path, rawURI string, version *int, changes []contentChange) {
	s.mu.Lock()
	current, wasOpen := s.docs[path]
	if !wasOpen && changes[0].Range != nil {
		s.mu.Unlock()
		return
	}
	updated, ok := applyContentChanges(current, changes)
	if !ok {
		s.mu.Unlock()
		fmt.Fprintf(s.log, "oak lsp: ignoring invalid incremental range edit for %s\n", path)
		return
	}
	if len(updated) > MaxSourceBytes {
		s.mu.Unlock()
		fmt.Fprintf(s.log, "oak lsp: ignoring document change for %s: size %d bytes exceeds %d-byte limit\n", path, len(updated), MaxSourceBytes)
		return
	}
	s.docs[path] = updated
	if rawURI != "" {
		s.docURIs[path] = rawURI
	}
	if version != nil {
		s.docVersions[path] = *version
	}
	s.mu.Unlock()
	dir := filepath.Dir(path)
	s.analyze(dir)
	s.reanalyzeDependents(dir)
}

func (s *Server) didClose(path, rawURI string) {
	dir := filepath.Dir(path)
	s.mu.Lock()
	uri := s.docURIs[path]
	if uri == "" {
		if rawURI != "" {
			uri = rawURI
		} else {
			uri = fileURI(path)
		}
	}
	delete(s.docs, path)
	delete(s.docVersions, path)
	delete(s.docURIs, path)
	delete(s.fileModels, path)
	delete(s.fileChecked, path)

	dirHasOpen := false
	allOpen := make([]string, 0, len(s.docs))
	for openPath := range s.docs {
		allOpen = append(allOpen, openPath)
		if filepath.Dir(openPath) == dir {
			dirHasOpen = true
		}
	}

	var toClear []string
	if !dirHasOpen {
		// Evict all cached models for dir when its last open document closes
		// so resident memory does not grow unboundedly across directories.
		delete(s.models, dir)
		delete(s.checked, dir)
		for p := range s.fileModels {
			if filepath.Dir(p) == dir {
				delete(s.fileModels, p)
			}
		}
		for p := range s.fileChecked {
			if filepath.Dir(p) == dir {
				delete(s.fileChecked, p)
			}
		}
		prev := s.publishedFiles[dir]
		delete(s.publishedFiles, dir)
		for p := range prev {
			if !isAnyOpen(p, allOpen) && !s.trackedInOtherDirLocked(p, dir) {
				toClear = append(toClear, p)
			}
		}
		sort.Strings(toClear)
	}
	s.mu.Unlock()

	for _, p := range toClear {
		s.publishDiagnostics(fileURI(p), nil, []map[string]interface{}{})
	}
	s.publishDiagnostics(uri, nil, []map[string]interface{}{})
	s.reanalyzeOpenDirs()
}

// applyContentChanges applies full or UTF-16 ranged LSP edits sequentially.
func applyContentChanges(text string, changes []contentChange) (string, bool) {
	for _, ch := range changes {
		if ch.Range == nil {
			if len(ch.Text) > MaxSourceBytes {
				return "", false
			}
			text = ch.Text
			continue
		}
		var ok bool
		text, ok = applyRangeEdit(text, *ch.Range, ch.Text)
		if !ok {
			return "", false
		}
	}
	return text, true
}

// applyRangeEdit replaces the UTF-16 range [rng.Start, rng.End) in text.
func applyRangeEdit(text string, rng wireRange, replacement string) (string, bool) {
	if rng.Start.Line < 0 || rng.Start.Character < 0 || rng.End.Line < 0 || rng.End.Character < 0 {
		return "", false
	}
	if rng.End.Line < rng.Start.Line || (rng.End.Line == rng.Start.Line && rng.End.Character < rng.Start.Character) {
		return "", false
	}
	start := utf16PosToByteOffset(text, rng.Start)
	end := utf16PosToByteOffset(text, rng.End)
	if start > end || start < 0 || end > len(text) {
		return "", false
	}
	if len(text)-(end-start)+len(replacement) > MaxSourceBytes {
		return "", false
	}
	return text[:start] + replacement + text[end:], true
}

// utf16PosToByteOffset converts a 0-based (line, UTF-16 character) LSP
// position to a UTF-8 byte offset in text.
func utf16PosToByteOffset(text string, pos wirePosition) int {
	if pos.Line <= 0 && pos.Character <= 0 {
		return 0
	}
	line := 0
	lineStart := 0
	for i := 0; i < len(text); i++ {
		if text[i] == '\r' || text[i] == '\n' {
			if line == pos.Line {
				return lineStart + clampUTF16Offset(text[lineStart:i], pos.Character)
			}
			if text[i] == '\r' && i+1 < len(text) && text[i+1] == '\n' {
				i++
			}
			line++
			lineStart = i + 1
		}
	}
	if line == pos.Line {
		return lineStart + clampUTF16Offset(text[lineStart:], pos.Character)
	}
	return len(text)
}

func clampUTF16Offset(line string, utf16Offset int) int {
	if utf16Offset <= 0 {
		return 0
	}
	off := lsp.UTF16ToUTF8Offset(line, utf16Offset)
	if off < 0 {
		return 0
	}
	if off > len(line) {
		return len(line)
	}
	return off
}

func (s *Server) uriFor(path string) string {
	s.mu.Lock()
	defer s.mu.Unlock()
	if uri, ok := s.docURIs[path]; ok && uri != "" {
		return uri
	}
	return fileURI(path)
}

func (s *Server) publishDiagnostics(uri string, version *int, diags []map[string]interface{}) {
	if diags == nil {
		diags = []map[string]interface{}{}
	}
	params := map[string]interface{}{
		"uri":         uri,
		"diagnostics": diags,
	}
	if version != nil {
		params["version"] = *version
	}
	s.notify("textDocument/publishDiagnostics", params)
}

func (s *Server) reanalyzeOpenDirs() {
	s.mu.Lock()
	seen := map[string]bool{}
	var dirs []string
	for path := range s.docs {
		dir := filepath.Dir(path)
		if !seen[dir] {
			seen[dir] = true
			dirs = append(dirs, dir)
		}
	}
	s.mu.Unlock()
	sort.Strings(dirs)
	for _, dir := range dirs {
		s.analyze(dir)
	}
}

func (s *Server) reanalyzeOtherDirs(skipDir string) {
	s.mu.Lock()
	seen := map[string]bool{skipDir: true}
	var dirs []string
	for path := range s.docs {
		dir := filepath.Dir(path)
		if !seen[dir] {
			seen[dir] = true
			dirs = append(dirs, dir)
		}
	}
	s.mu.Unlock()
	sort.Strings(dirs)
	for _, dir := range dirs {
		s.analyze(dir)
	}
}

func (s *Server) reanalyzeDependents(changedDir string) {
	s.mu.Lock()
	changedPkg := packagePathOf(s.models[changedDir], s.checked[changedDir])
	seen := map[string]bool{changedDir: true}
	var dirs []string
	for path := range s.docs {
		otherDir := filepath.Dir(path)
		if seen[otherDir] {
			continue
		}
		seen[otherDir] = true
		a := s.models[otherDir]
		if a == nil || a.model == nil || changedPkg == "" || packageDependsOn(a.model, s.checked[otherDir], changedPkg) {
			dirs = append(dirs, otherDir)
		}
	}
	s.mu.Unlock()
	sort.Strings(dirs)
	for _, dir := range dirs {
		s.analyze(dir)
	}
}

func packagePathOf(a *analysis, checked *compiler.SemanticModel) string {
	for _, m := range []*compiler.SemanticModel{analysisModel(a), checked} {
		if m != nil && m.Tree != nil && m.Tree.Modules != nil && m.Tree.Modules.RootPackage != "" {
			return m.Tree.Modules.RootPackage
		}
	}
	return ""
}

func analysisModel(a *analysis) *compiler.SemanticModel {
	if a == nil {
		return nil
	}
	return a.model
}

func packageDependsOn(current, checked *compiler.SemanticModel, targetPkg string) bool {
	for _, m := range []*compiler.SemanticModel{current, checked} {
		if m == nil || m.Tree == nil || m.Tree.Modules == nil {
			continue
		}
		for _, pkg := range m.Tree.Modules.Packages {
			if pkg == targetPkg {
				return true
			}
		}
	}
	return false
}

// validatePackageDir inspects on-disk `.oak`, `.oakasm`, and manifest files
// in dir (and any enclosing oak.mod) before handing dir to the compiler.
// Refusing FIFOs, devices, sockets, symlink loops, and oversized files keeps
// the server from blocking indefinitely or exhausting memory.
func validatePackageDir(dir string, overlay map[string]string) error {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil
	}
	hasLocalManifest := false
	for _, entry := range entries {
		name := entry.Name()
		if strings.HasPrefix(name, ".") {
			continue
		}
		isOak := strings.HasSuffix(name, ".oak")
		isAsm := strings.HasSuffix(name, ".oakasm")
		isManifest := name == modules.ManifestFile
		if !isOak && !isAsm && !isManifest {
			continue
		}
		if isManifest {
			hasLocalManifest = true
		}
		fullPath := filepath.Join(dir, name)
		if isOak {
			if abs, err := filepath.Abs(fullPath); err == nil {
				if _, overlaid := overlay[abs]; overlaid {
					continue
				}
			}
		}
		if err := validateSourcePath(fullPath, name); err != nil {
			return err
		}
	}
	if hasLocalManifest {
		return nil
	}
	// Also guard enclosing oak.mod manifests walked by the module loader.
	cur := filepath.Dir(dir)
	for cur != "" && cur != dir {
		candidate := filepath.Join(cur, modules.ManifestFile)
		if _, err := os.Lstat(candidate); err == nil {
			if err := validateSourcePath(candidate, candidate); err != nil {
				return err
			}
			break
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			break
		}
		cur = parent
	}
	return nil
}

func validateSourcePath(fullPath, label string) error {
	linfo, err := os.Lstat(fullPath)
	if err != nil {
		return fmt.Errorf("cannot inspect %s: %w", label, err)
	}
	if linfo.IsDir() {
		return nil
	}
	info := linfo
	if linfo.Mode()&os.ModeSymlink != 0 {
		sinfo, err := os.Stat(fullPath)
		if err != nil {
			return fmt.Errorf("unreadable symlink %s: %w", label, err)
		}
		if sinfo.IsDir() {
			return nil
		}
		info = sinfo
	}
	mode := info.Mode()
	if !mode.IsRegular() {
		return fmt.Errorf("refusing to read non-regular file %s (%s)", label, fileModeKind(mode))
	}
	if info.Size() > MaxSourceBytes {
		return fmt.Errorf("refusing to read %s: size %d bytes exceeds %d-byte limit", label, info.Size(), MaxSourceBytes)
	}
	return nil
}

func safeReadSourceFile(path string) ([]byte, error) {
	if err := validateSourcePath(path, filepath.Base(path)); err != nil {
		return nil, err
	}
	return os.ReadFile(path)
}

func fileModeKind(mode os.FileMode) string {
	switch {
	case mode&os.ModeNamedPipe != 0:
		return "named pipe"
	case mode&os.ModeDevice != 0:
		return "device"
	case mode&os.ModeSocket != 0:
		return "socket"
	default:
		return mode.Type().String()
	}
}

// isPackageClauseDisagreement reports whether err failed package loading due
// to sibling files declaring disagreeing package clauses (OAK-M0103), as in
// flat directories of standalone programs like `stdlib/` and `examples/`.
func isPackageClauseDisagreement(err error) bool {
	var diagErr *compiler.DiagnosticError
	if !errors.As(err, &diagErr) || diagErr == nil {
		return false
	}
	for _, d := range diagErr.Diagnostics {
		if d == nil || d.Code != compiler.CodePackageClause {
			continue
		}
		msg := d.Title
		if msg == "" {
			msg = d.Message
		}
		if strings.Contains(msg, "disagrees with") || strings.Contains(msg, "a sibling declares") {
			return true
		}
	}
	return false
}

// dirHasDisagreeingPackages reports whether dir contains `.oak` files with at
// least two different leading package clauses (with a missing clause counting
// as "main", matching the module loader). Detecting this upfront handles flat
// directories like `stdlib/` and `examples/` even when an unrelated sibling
// file fails to parse before package-clause checking runs.
func dirHasDisagreeingPackages(dir string, overlay map[string]string) bool {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return false
	}
	firstPkg := ""
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || strings.HasPrefix(name, ".") || !strings.HasSuffix(name, ".oak") {
			continue
		}
		fullPath := filepath.Join(dir, name)
		var text string
		if abs, err := filepath.Abs(fullPath); err == nil {
			if overlaid, ok := overlay[abs]; ok {
				text = overlaid
			}
		}
		if text == "" {
			data, err := readSourcePrefix(fullPath, 64<<10)
			if err != nil {
				continue
			}
			text = string(data)
		}
		pkg := filePackageName(text)
		if firstPkg == "" {
			firstPkg = pkg
		} else if pkg != firstPkg {
			return true
		}
	}
	return false
}

func readSourcePrefix(path string, maxBytes int64) ([]byte, error) {
	if err := validateSourcePath(path, filepath.Base(path)); err != nil {
		return nil, err
	}
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	return io.ReadAll(io.LimitReader(f, maxBytes))
}

// filePackageName scans only the leading non-comment tokens of text to read
// its package clause, returning "main" when omitted (matching the loader).
func filePackageName(text string) string {
	sc := scanner.New(text)
	for {
		tok := sc.NextToken()
		if tok.TokenKind == token.TRIVIA || tok.TokenKind == token.COMMENT {
			continue
		}
		if tok.TokenKind != token.PACKAGE {
			return "main"
		}
		for {
			next := sc.NextToken()
			if next.TokenKind == token.TRIVIA || next.TokenKind == token.COMMENT {
				continue
			}
			if next.TokenKind == token.IDENT && next.Literal != "" {
				return next.Literal
			}
			return "main"
		}
	}
}

// analyze compiles the package at dir with the open documents overlaid and
// publishes diagnostics for every open document of that package and any
// unopened workspace .oak files that carry errors.
func (s *Server) analyze(dir string) {
	s.mu.Lock()
	overlay := map[string]string{}
	var open []string
	var allOpen []string
	versions := map[string]*int{}
	uris := map[string]string{}
	for path, text := range s.docs {
		overlay[path] = text
		allOpen = append(allOpen, path)
		if uri, ok := s.docURIs[path]; ok && uri != "" {
			uris[path] = uri
		} else {
			uris[path] = fileURI(path)
		}
		if filepath.Dir(path) == dir {
			open = append(open, path)
			if v, ok := s.docVersions[path]; ok {
				ver := v
				versions[path] = &ver
			}
		}
	}
	s.mu.Unlock()
	if len(open) == 0 {
		return
	}
	sort.Strings(open)

	uriLookup := func(p string) string {
		if u, ok := uris[p]; ok {
			return u
		}
		return fileURI(p)
	}

	if guardErr := validatePackageDir(dir, overlay); guardErr != nil {
		toClear := s.updatePublishedUnopened(dir, nil, allOpen)
		s.mu.Lock()
		s.models[dir] = &analysis{err: guardErr}
		for _, p := range open {
			delete(s.fileModels, p)
		}
		s.mu.Unlock()
		for _, p := range toClear {
			s.publishDiagnostics(fileURI(p), nil, []map[string]interface{}{})
		}
		all := []*diagnostic.Diagnostic{failureDiagnostic(open[0], guardErr)}
		for i, path := range open {
			s.publishDiagnostics(uriLookup(path), versions[path], lspDiagnosticsForDoc(all, path, dir, overlay[path], i == 0, uriLookup))
		}
		return
	}

	if dirHasDisagreeingPackages(dir, overlay) {
		s.analyzeFlatDir(dir, open, allOpen, overlay, versions, uriLookup, nil)
		return
	}

	model, err := s.checkPackage(dir, overlay)
	if isPackageClauseDisagreement(err) {
		s.analyzeFlatDir(dir, open, allOpen, overlay, versions, uriLookup, err)
		return
	}

	s.mu.Lock()
	s.models[dir] = &analysis{model: model, err: err}
	if model != nil {
		s.checked[dir] = model
	}
	for _, p := range open {
		delete(s.fileModels, p)
		delete(s.fileChecked, p)
	}
	s.mu.Unlock()

	var all []*diagnostic.Diagnostic
	if model != nil {
		all = append(all, model.Diagnostics...)
	}
	var diagErr *compiler.DiagnosticError
	if errors.As(err, &diagErr) {
		all = append(all, diagErr.Diagnostics...)
	} else if err != nil && len(open) != 0 {
		// A failure without diagnostics (a manifest problem, an unreadable
		// dependency): attach it to the first open document (open is sorted).
		all = append(all, failureDiagnostic(open[0], err))
	}
	// A defect of a manifest that is not open has no document of its own.
	all = manifestDiagnostics(all, dir, func(file string) bool { _, isOpen := overlay[file]; return isOpen })

	// Collect unopened workspace .oak files that carry error diagnostics.
	unopenedPaths := collectUnopenedErrorFiles(all, dir, allOpen)
	newPublished := map[string]bool{}
	type pendingPublish struct {
		uri   string
		diags []map[string]interface{}
	}
	var unopenedPublishes []pendingPublish
	for _, p := range unopenedPaths {
		diags := lspDiagnosticsForDoc(all, p, dir, "", false, uriLookup)
		if hasErrorDiagnostic(diags) {
			newPublished[p] = true
			unopenedPublishes = append(unopenedPublishes, pendingPublish{uri: fileURI(p), diags: diags})
		}
	}
	toClear := s.updatePublishedUnopened(dir, newPublished, allOpen)

	// Publish cleared and errored unopened files BEFORE open documents so that
	// clients/tests awaiting the open document observe the full pass cleanly.
	for _, p := range toClear {
		s.publishDiagnostics(fileURI(p), nil, []map[string]interface{}{})
	}
	for _, pub := range unopenedPublishes {
		s.publishDiagnostics(pub.uri, nil, pub.diags)
	}
	for i, path := range open {
		s.publishDiagnostics(uriLookup(path), versions[path], lspDiagnosticsForDoc(all, path, dir, overlay[path], i == 0, uriLookup))
	}
}

// analyzeFlatDir handles directories whose `.oak` files declare disagreeing
// package clauses (e.g. `stdlib/`, `examples/`, or scratch folders) by
// checking each open file individually, matching `oak vet <file>`.
func (s *Server) analyzeFlatDir(dir string, open, allOpen []string, overlay map[string]string, versions map[string]*int, uriLookup func(string) string, pkgErr error) {
	toClear := s.updatePublishedUnopened(dir, nil, allOpen)
	s.mu.Lock()
	s.models[dir] = &analysis{err: pkgErr}
	s.mu.Unlock()
	for _, p := range toClear {
		s.publishDiagnostics(fileURI(p), nil, []map[string]interface{}{})
	}
	for _, path := range open {
		text := overlay[path]
		fmodel, ferr := s.checkSingleFile(path, text, overlay)
		s.mu.Lock()
		s.fileModels[path] = &analysis{model: fmodel, err: ferr}
		if fmodel != nil {
			s.fileChecked[path] = fmodel
			if len(open) == 1 {
				s.checked[dir] = fmodel
			}
		}
		s.mu.Unlock()

		var fileAll []*diagnostic.Diagnostic
		if fmodel != nil {
			fileAll = append(fileAll, fmodel.Diagnostics...)
		}
		var diagErr *compiler.DiagnosticError
		if errors.As(ferr, &diagErr) {
			fileAll = append(fileAll, diagErr.Diagnostics...)
		} else if ferr != nil {
			fileAll = append(fileAll, failureDiagnostic(path, ferr))
		}
		s.publishDiagnostics(uriLookup(path), versions[path], lspDiagnosticsForDoc(fileAll, path, dir, text, true, uriLookup))
	}
}

func (s *Server) updatePublishedUnopened(dir string, newPublished map[string]bool, allOpen []string) []string {
	s.mu.Lock()
	defer s.mu.Unlock()
	prev := s.publishedFiles[dir]
	if len(newPublished) == 0 {
		delete(s.publishedFiles, dir)
	} else {
		s.publishedFiles[dir] = newPublished
	}
	var toClear []string
	for p := range prev {
		if containsSameFile(newPublished, p) || isAnyOpen(p, allOpen) || s.trackedInOtherDirLocked(p, dir) {
			continue
		}
		toClear = append(toClear, p)
	}
	sort.Strings(toClear)
	return toClear
}

func (s *Server) trackedInOtherDirLocked(path, skipDir string) bool {
	for d, files := range s.publishedFiles {
		if d == skipDir {
			continue
		}
		if containsSameFile(files, path) {
			return true
		}
	}
	return false
}

func collectUnopenedErrorFiles(all []*diagnostic.Diagnostic, dir string, allOpen []string) []string {
	var out []string
	seen := map[string]bool{}
	for _, d := range all {
		if d == nil {
			continue
		}
		file := resolveDiagnosticFile(d.File, dir)
		if file == "" {
			rawTitle := d.Title
			if rawTitle == "" {
				rawTitle = d.Message
			}
			if embedded, _, hasFile := extractTitleFile(rawTitle); hasFile {
				file = resolveDiagnosticFile(embedded, dir)
			}
		}
		if file == "" || strings.HasPrefix(file, "<") || !strings.HasSuffix(file, ".oak") {
			continue
		}
		if isAnyOpen(file, allOpen) || containsSameFile(seen, file) {
			continue
		}
		seen[file] = true
		out = append(out, file)
	}
	sort.Strings(out)
	return out
}

func hasErrorDiagnostic(diags []map[string]interface{}) bool {
	for _, d := range diags {
		if sev, ok := d["severity"].(int); ok && sev == 1 {
			return true
		}
	}
	return false
}

func isAnyOpen(path string, openPaths []string) bool {
	for _, op := range openPaths {
		if sameFilePath(path, op) {
			return true
		}
	}
	return false
}

func containsSameFile(set map[string]bool, path string) bool {
	if set[path] {
		return true
	}
	for existing := range set {
		if sameFilePath(existing, path) {
			return true
		}
	}
	return false
}

func docLineCount(text string) int {
	if text == "" {
		return 0
	}
	lines := strings.Count(text, "\n")
	if !strings.HasSuffix(text, "\n") {
		lines++
	}
	return lines
}

// manifestDiagnostics rewrites the diagnostics of a manifest that is not
// open. A defect of oak.mod is at a line of oak.mod (compiler/modules.go,
// reportDirective) and fails the build of every package of its module: with
// only source files open there is no document that is its file, and the
// editor would show a package that does not build as clean. Such a
// diagnostic becomes one about the package as a whole, which lspDiagnostics
// publishes in the first open document, with its place in the manifest at
// the head of its message. An open manifest keeps it at its line.
func manifestDiagnostics(all []*diagnostic.Diagnostic, dir string, isOpen func(string) bool) []*diagnostic.Diagnostic {
	out := make([]*diagnostic.Diagnostic, 0, len(all))
	for _, d := range all {
		if d == nil || filepath.Base(d.File) != modules.ManifestFile || isOpen(resolveDiagnosticFile(d.File, dir)) {
			out = append(out, d)
			continue
		}
		whole := *d
		place := modules.ManifestFile
		if d.HasPosition() {
			place = fmt.Sprintf("%s:%d:%d", place, d.Range.Start.Line+1, d.Range.Start.Character+1)
		}
		title := d.Title
		if title == "" {
			title = d.Message
		}
		whole.Title, whole.Message = place+": "+title, ""
		whole.File, whole.Package, whole.Range, whole.Labels = "", "", lsp.Range{}, nil
		out = append(out, &whole)
	}
	return out
}

// sameFilePath reports whether a and b refer to the same file on disk,
// tolerating clean-path and symlink differences (such as /var vs /private/var
// on macOS).
func sameFilePath(a, b string) bool {
	if a == "" || b == "" {
		return false
	}
	ca, cb := filepath.Clean(a), filepath.Clean(b)
	if ca == cb {
		return true
	}
	ra, errA := filepath.EvalSymlinks(ca)
	rb, errB := filepath.EvalSymlinks(cb)
	return errA == nil && errB == nil && ra == rb
}

// resolveDiagnosticFile resolves a non-virtual diagnostic file path against dir.
func resolveDiagnosticFile(file, dir string) string {
	if file == "" || strings.HasPrefix(file, "<") {
		return file
	}
	if !filepath.IsAbs(file) && dir != "" {
		file = filepath.Join(dir, file)
	}
	if abs, err := filepath.Abs(file); err == nil {
		return abs
	}
	return filepath.Clean(file)
}

// extractTitleFile detects a legacy `<file>: <message>` prefix naming an Oak
// source file (or virtual `<stdlib>/...` file) on a diagnostic that carries no
// File field, returning the file path and the prefix to strip. Non-source paths
// such as `oak.mod` are left unextracted so manifest diagnostics still surface
// on the package's first open document.
func extractTitleFile(text string) (file, prefix string, ok bool) {
	head, _, hasColon := strings.Cut(text, ": ")
	if !hasColon || head == "" {
		return "", "", false
	}
	if strings.HasSuffix(head, ".oak") || strings.HasPrefix(head, "<") {
		return head, head + ": ", true
	}
	return "", "", false
}

// lspDiagnostics renders the diagnostics that belong to path.
func lspDiagnostics(all []*diagnostic.Diagnostic, path, dir string, isFirstOpen bool) []map[string]interface{} {
	return lspDiagnosticsForDoc(all, path, dir, "", isFirstOpen, fileURI)
}

func lspDiagnosticsForDoc(all []*diagnostic.Diagnostic, path, dir, text string, isFirstOpen bool, uriFor func(string) string) []map[string]interface{} {
	if uriFor == nil {
		uriFor = fileURI
	}
	maxLines := docLineCount(text)
	out := []map[string]interface{}{}
	seen := map[string]bool{}
	for _, d := range all {
		if d == nil {
			continue
		}
		file := resolveDiagnosticFile(d.File, dir)
		stripPrefix := ""
		if file != "" {
			if strings.HasPrefix(file, "<") || !sameFilePath(file, path) {
				continue
			}
		} else {
			rawTitle := d.Title
			if rawTitle == "" {
				rawTitle = d.Message
			}
			if embedded, prefix, hasFile := extractTitleFile(rawTitle); hasFile {
				resolved := resolveDiagnosticFile(embedded, dir)
				if strings.HasPrefix(resolved, "<") || !sameFilePath(resolved, path) {
					continue
				}
				stripPrefix = prefix
			} else {
				// Never publish spliced-prelude or out-of-range file-less
				// diagnostics onto a user document.
				if d.Package != "" {
					continue
				}
				if maxLines > 0 && d.Range.Start.Line >= maxLines {
					continue
				}
				if !(sameFilePath(filepath.Dir(path), dir) && (isOnlyDocument(path, dir) || isFirstOpen)) {
					continue
				}
			}
		}
		message := d.Title
		if message == "" {
			message = d.Message
		}
		if stripPrefix != "" && strings.HasPrefix(message, stripPrefix) {
			message = strings.TrimPrefix(message, stripPrefix)
		}
		message = d.Spelled(message, modules.DemangleText)
		var related []map[string]interface{}
		for _, label := range d.Labels {
			if label.Message == "" {
				continue
			}
			labelText := d.Spelled(label.Message, modules.DemangleText)
			if label.Style == diagnostic.LabelPrimary {
				if labelText != message {
					message += "\n" + labelText
				}
				continue
			}
			related = append(related, map[string]interface{}{
				"location": wireLocation{URI: uriFor(path), Range: wireRng(label.Range)},
				"message":  labelText,
			})
		}
		for _, advice := range d.Advice {
			if advice.Message == "" {
				continue
			}
			kind := "note"
			if advice.Kind == diagnostic.AdviceHelp {
				kind = "help"
			}
			message += "\n" + kind + ": " + d.Spelled(advice.Message, modules.DemangleText)
		}
		for _, rel := range d.RelatedInformation {
			if rel.Message == "" {
				continue
			}
			relURI := rel.Location.URI
			if relURI == "" {
				relURI = uriFor(path)
			} else if !strings.Contains(relURI, "://") {
				relURI = uriFor(resolveDiagnosticFile(relURI, dir))
			}
			related = append(related, map[string]interface{}{
				"location": wireLocation{URI: relURI, Range: wireRng(rel.Location.Range)},
				"message":  d.Spelled(rel.Message, modules.DemangleText),
			})
		}
		severity := 1
		switch d.Severity {
		case diagnostic.SeverityWarning:
			severity = 2
		case diagnostic.SeverityInformation:
			severity = 3
		case diagnostic.SeverityHint:
			severity = 4
		}
		entry := map[string]interface{}{
			"range":    wireRng(d.Range),
			"severity": severity,
			"code":     d.Code,
			"source":   "oak",
			"message":  message,
		}
		if d.CodeDescription != nil && d.CodeDescription.Href != "" {
			entry["codeDescription"] = map[string]string{"href": d.CodeDescription.Href}
		}
		if len(d.Tags) > 0 {
			tags := make([]int, len(d.Tags))
			for i, tag := range d.Tags {
				tags[i] = int(tag)
			}
			entry["tags"] = tags
		}
		if len(related) > 0 {
			entry["relatedInformation"] = related
		}
		key := fmt.Sprintf("%d:%d:%s:%s", d.Range.Start.Line, d.Range.Start.Character, d.Code, message)
		if !seen[key] {
			seen[key] = true
			out = append(out, entry)
		}
	}
	return out
}

// isOnlyDocument reports whether path is the only source file of its
// directory, in which case file-less diagnostics belong to it.
func isOnlyDocument(path, dir string) bool {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return true
	}
	count := 0
	for _, entry := range entries {
		if !entry.IsDir() && strings.HasSuffix(entry.Name(), ".oak") {
			count++
		}
	}
	return count <= 1
}

// tokensOf scans a document.
func tokensOf(text string) []token.Token {
	sc := scanner.New(text)
	var tokens []token.Token
	for {
		tok := sc.NextToken()
		if tok.TokenKind == token.EOF {
			break
		}
		if tok.TokenKind == token.TRIVIA {
			continue
		}
		tokens = append(tokens, tok)
	}
	return tokens
}

// identifierAt finds the identifier token covering an LSP position, and the
// index of that token.
func identifierAt(tokens []token.Token, position lsp.Position) (token.Token, int, bool) {
	for i, tok := range tokens {
		if tok.TokenKind != token.IDENT || tok.Line-1 != position.Line {
			continue
		}
		if tok.Column-1 <= position.Character && position.Character < tok.EndColumn-1 {
			return tok, i, true
		}
	}
	return token.Token{}, -1, false
}

func (s *Server) document(path string) (string, bool) {
	s.mu.Lock()
	defer s.mu.Unlock()
	text, ok := s.docs[path]
	return text, ok
}

// checkedModel is the package's last model that compiled, if any.
func (s *Server) checkedModel(dir string) *compiler.SemanticModel {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.checked[dir]
}

func (s *Server) modelFor(dir string) *compiler.SemanticModel {
	s.mu.Lock()
	defer s.mu.Unlock()
	if a := s.models[dir]; a != nil {
		return a.model
	}
	return nil
}

// modelForFile returns the current semantic model for path, checking a
// per-file fallback analysis (flat directories) before the directory model.
func (s *Server) modelForFile(path string) *compiler.SemanticModel {
	s.mu.Lock()
	defer s.mu.Unlock()
	if a := s.fileModels[path]; a != nil {
		return a.model
	}
	if a := s.models[filepath.Dir(path)]; a != nil {
		return a.model
	}
	return nil
}

// parseProgram parses text through the layout normalizer so indentation-style
// Oak bodies receive the same AST structure as explicitly braced bodies.
func parseProgram(text string) *ast.Program {
	return parser.New(layout.New(scanner.New(text))).ParseProgram()
}

type sliceTokenSource struct {
	tokens []token.Token
	index  int
}

func (s *sliceTokenSource) NextToken() token.Token {
	for s.index < len(s.tokens) {
		tok := s.tokens[s.index]
		s.index++
		if tok.TokenKind == token.COMMENT || tok.TokenKind == token.TRIVIA {
			continue
		}
		return tok
	}
	return token.Token{TokenKind: token.EOF}
}

func parseProgramFromTokens(tokens []token.Token) *ast.Program {
	return parser.New(layout.New(&sliceTokenSource{tokens: tokens})).ParseProgram()
}

// hover reports the type of the identifier under the cursor.
func (s *Server) hover(path string, position lsp.Position) interface{} {
	text, ok := s.document(path)
	if !ok {
		return nil
	}
	tokens := tokensOf(text)
	tok, index, found := identifierAt(tokens, position)
	if !found {
		return nil
	}
	name := tok.Literal
	rendered := ""
	if index > 0 && tokens[index-1].TokenKind == token.DOT {
		rendered = fmt.Sprintf("%s: member", name)
	} else if model := s.modelForFile(path); model != nil && model.TypeChecker != nil {
		if scheme, ok := model.TypeChecker.Env().Get(name); ok && scheme != nil && scheme.Type != nil {
			rendered = fmt.Sprintf("%s: %s", name, modules.DemangleText(scheme.Type.String()))
		}
	}
	if rendered == "" {
		if decl := localDeclaration(text, name, position); decl != "" {
			rendered = decl
		}
	}
	if rendered == "" {
		// Without a checked model (the package does not type check yet), the
		// document's own declaration still says what the name is.
		rendered = declaredSignature(text, name)
	}
	if rendered == "" {
		return nil
	}
	return map[string]interface{}{
		"contents": map[string]string{"kind": "markdown", "value": "```oak\n" + rendered + "\n```"},
		"range":    wireRng(tokenRange(tok)),
	}
}

func tokenRange(tok token.Token) lsp.Range {
	return lsp.Range{Start: lsp.Position{Line: tok.Line - 1, Character: tok.Column - 1}, End: lsp.Position{Line: tok.EndLine - 1, Character: tok.EndColumn - 1}}
}

// localDeclaration renders a parameter or local declaration of name in the
// function enclosing position, from the document's own syntax.
func localDeclaration(text, name string, position lsp.Position) string {
	program := parseProgram(text)
	if program == nil {
		return ""
	}
	for _, stmt := range program.Statements {
		fn, ok := stmt.(*ast.FunctionStatement)
		if !ok || fn == nil || !enclosesLine(fn, position.Line+1) {
			continue
		}
		for _, parameter := range fn.Parameters {
			if parameter != nil && parameter.Name != nil && parameter.Name.Value == name && parameter.Type != nil {
				return fmt.Sprintf("%s: %s (parameter)", name, parameter.Type.String())
			}
		}
		rendered := ""
		walkDeclarations(fn.Body, func(decl *ast.VariableDeclaration) {
			if decl == nil || decl.Name == nil || decl.Name.Value != name || rendered != "" {
				return
			}
			if decl.Type != nil {
				rendered = fmt.Sprintf("%s: %s", name, decl.Type.String())
			} else if decl.Value != nil {
				rendered = fmt.Sprintf("%s := %s", name, truncate(decl.Value.String(), 60))
			} else {
				rendered = name
			}
		})
		if rendered != "" {
			return rendered
		}
	}
	return ""
}

// declaredSignature renders a top-level declaration of name from the
// document's syntax alone.
func declaredSignature(text, name string) string {
	program := parseProgram(text)
	if program == nil {
		return ""
	}
	for _, stmt := range program.Statements {
		switch d := stmt.(type) {
		case *ast.FunctionStatement:
			if d == nil || d.Name == nil || d.Name.Value != name {
				continue
			}
			params := make([]string, 0, len(d.Parameters))
			for _, parameter := range d.Parameters {
				if parameter == nil || parameter.Name == nil {
					continue
				}
				if parameter.Type != nil {
					params = append(params, parameter.Name.Value+": "+parameter.Type.String())
				} else {
					params = append(params, parameter.Name.Value)
				}
			}
			result := ""
			if d.ReturnType != nil {
				result = ": " + d.ReturnType.String()
			}
			return fmt.Sprintf("%s: (%s)%s", name, strings.Join(params, ", "), result)
		case *ast.VariableDeclaration:
			if d != nil && d.Name != nil && d.Name.Value == name {
				if d.Type != nil {
					return fmt.Sprintf("%s: %s", name, d.Type.String())
				}
				if d.Value == nil {
					// A declaration the parser kept without its value
					// (`a := (x: u8)` while being typed).
					return name
				}
				return fmt.Sprintf("%s := %s", name, truncate(d.Value.String(), 60))
			}
		case *ast.ADTType:
			if d != nil && d.Name != nil && d.Name.Value == name {
				return name + ": type"
			}
		case *ast.InterfaceType:
			if d != nil && d.Name != nil && d.Name.Value == name {
				return name + ": interface"
			}
		}
	}
	return ""
}

// truncate shortens text to at most limit runes without splitting a UTF-8
// code point.
func truncate(text string, limit int) string {
	if limit <= 0 {
		if text == "" {
			return ""
		}
		return "…"
	}
	count := 0
	for i := range text {
		if count == limit {
			return text[:i] + "…"
		}
		count++
	}
	return text
}

// enclosesLine reports whether a function's source span covers the 1-based
// line.
func enclosesLine(fn *ast.FunctionStatement, line int) bool {
	if fn == nil {
		return false
	}
	start := fn.Token.Line
	end := fn.EndToken.Line
	if end == 0 {
		end = start
	}
	// Layout normalization stamps a synthetic closing '}' at column 1 of the
	// next top-level declaration or EOF line; exclude that boundary line so it
	// does not overlap the following declaration.
	if fn.EndToken.Synthetic && fn.EndToken.Column <= 1 && end > start {
		end--
	}
	return start <= line && line <= end
}

// walkDeclarations visits variable declarations under an expression.
func walkDeclarations(expr ast.Expression, visit func(*ast.VariableDeclaration)) {
	var walkStmt func(ast.Statement)
	var walkExpr func(ast.Expression)
	walkStmt = func(stmt ast.Statement) {
		switch s := stmt.(type) {
		case *ast.VariableDeclaration:
			if s == nil {
				return
			}
			visit(s)
			walkExpr(s.Value)
		case *ast.WhileStatement:
			if s != nil && s.Body != nil {
				for _, inner := range s.Body.Statements {
					walkStmt(inner)
				}
			}
		case *ast.BlockStatement:
			if s != nil {
				for _, inner := range s.Statements {
					walkStmt(inner)
				}
			}
		case *ast.UnsafeBlock:
			if s != nil && s.Body != nil {
				for _, inner := range s.Body.Statements {
					walkStmt(inner)
				}
			}
		case *ast.ExpressionStatement:
			if s != nil {
				walkExpr(s.Expression)
			}
		}
	}
	walkExpr = func(expr ast.Expression) {
		switch e := expr.(type) {
		case *ast.BlockExpression:
			if e != nil && e.Block != nil {
				for _, inner := range e.Block.Statements {
					walkStmt(inner)
				}
			}
		case *ast.MatchExpression:
			if e != nil {
				for _, arm := range e.Arms {
					walkExpr(arm.Body)
				}
			}
		}
	}
	walkExpr(expr)
}

// declarationSite is a top-level declaration's name token.
type declarationSite struct {
	name string
	kind int // LSP SymbolKind
	tok  token.Token
	end  token.Token
}

// declarations lists a program's top-level declarations.
func declarations(program *ast.Program) []declarationSite {
	var out []declarationSite
	if program == nil {
		return nil
	}
	for _, stmt := range program.Statements {
		switch d := stmt.(type) {
		case *ast.FunctionStatement:
			if d != nil && d.Name != nil {
				kind := 12
				if d.Receiver != nil {
					kind = 6
				}
				out = append(out, declarationSite{d.Name.Value, kind, d.Name.Token, d.EndToken})
			}
		case *ast.VariableDeclaration:
			if d != nil && d.Name != nil {
				out = append(out, declarationSite{d.Name.Value, 13, d.Name.Token, d.Name.Token})
			}
		case *ast.ADTType:
			if d != nil && d.Name != nil {
				kind := 10
				if len(d.Variants) == 1 && d.Variants[0] != nil && d.Variants[0].Literal != nil {
					kind = 23
				}
				out = append(out, declarationSite{d.Name.Value, kind, d.Name.Token, d.Name.Token})
			}
		case *ast.InterfaceType:
			if d != nil && d.Name != nil {
				out = append(out, declarationSite{d.Name.Value, 11, d.Name.Token, d.Name.Token})
			}
		case *ast.ModuleDeclaration:
			if d != nil && d.Name != nil {
				out = append(out, declarationSite{d.Name.Value, 2, d.Name.Token, d.Name.Token})
			}
		case *ast.TagDeclaration:
			if d != nil && d.Name != nil {
				out = append(out, declarationSite{d.Name.Value, 7, d.Name.Token, d.Name.Token})
			}
		}
	}
	return out
}

// definition locates the declaration of the identifier under the cursor: a
// local of the enclosing function, a top-level declaration of the document,
// or a top-level declaration of another file of the same package.
func (s *Server) definition(path string, position lsp.Position) interface{} {
	text, ok := s.document(path)
	if !ok {
		return nil
	}
	tokens := tokensOf(text)
	tok, index, found := identifierAt(tokens, position)
	if !found || (index > 0 && tokens[index-1].TokenKind == token.DOT) {
		return nil
	}
	name := tok.Literal
	program := parseProgram(text)
	// Locals first.
	if program != nil {
		for _, stmt := range program.Statements {
			fn, ok := stmt.(*ast.FunctionStatement)
			if !ok || fn == nil || !enclosesLine(fn, position.Line+1) {
				continue
			}
			for _, parameter := range fn.Parameters {
				if parameter != nil && parameter.Name != nil && parameter.Name.Value == name {
					return wireLocation{URI: s.uriFor(path), Range: wireRng(tokenRange(parameter.Name.Token))}
				}
			}
			var site *token.Token
			walkDeclarations(fn.Body, func(decl *ast.VariableDeclaration) {
				if decl != nil && decl.Name != nil && decl.Name.Value == name && site == nil && decl.Name.Token.Line <= position.Line+1 {
					t := decl.Name.Token
					site = &t
				}
			})
			if site != nil {
				return wireLocation{URI: s.uriFor(path), Range: wireRng(tokenRange(*site))}
			}
		}
	}
	for _, decl := range declarations(program) {
		if decl.name == name {
			return wireLocation{URI: s.uriFor(path), Range: wireRng(tokenRange(decl.tok))}
		}
	}
	// Other files of the package.
	dir := filepath.Dir(path)
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil
	}
	for _, entry := range entries {
		if entry.IsDir() || !strings.HasSuffix(entry.Name(), ".oak") {
			continue
		}
		other := filepath.Join(dir, entry.Name())
		if other == path {
			continue
		}
		otherText, ok := s.document(other)
		if !ok {
			data, err := safeReadSourceFile(other)
			if err != nil {
				continue
			}
			otherText = string(data)
		}
		for _, decl := range declarations(parseProgram(otherText)) {
			if decl.name == name {
				return wireLocation{URI: s.uriFor(other), Range: wireRng(tokenRange(decl.tok))}
			}
		}
	}
	return nil
}

// documentSymbols lists the document's top-level declarations.
func (s *Server) documentSymbols(path string) interface{} {
	text, ok := s.document(path)
	if !ok {
		return []interface{}{}
	}
	out := []map[string]interface{}{}
	for _, decl := range declarations(parseProgram(text)) {
		selection := tokenRange(decl.tok)
		full := selection
		if decl.end.Line != 0 && (decl.end.Line > decl.tok.Line || (decl.end.Line == decl.tok.Line && decl.end.EndColumn > decl.tok.EndColumn)) {
			endLine := decl.end.EndLine
			endCol := decl.end.EndColumn
			if endLine == 0 {
				endLine = decl.end.Line
				endCol = decl.end.Column + 1
			}
			if decl.end.Synthetic && decl.end.Column <= 1 && endLine > decl.tok.Line {
				endLine--
				endCol = 1
			}
			full.End = lsp.Position{Line: endLine - 1, Character: endCol - 1}
		}
		out = append(out, map[string]interface{}{
			"name":           decl.name,
			"kind":           decl.kind,
			"range":          wireRng(full),
			"selectionRange": wireRng(selection),
		})
	}
	return out
}

// builtinTypes are the type names highlighted as types.
var builtinTypes = map[string]bool{
	"u8": true, "u16": true, "u32": true, "u64": true, "u128": true, "i8": true, "i16": true, "i32": true, "i64": true,
	"int": true, "uint": true, "uptr": true, "byte": true, "rune": true, "f32": true, "f64": true, "f16": true, "bf16": true,
	"Bool": true, "String": true, "string": true, "type": true,
}

// semanticTokens classifies the document's tokens, encoded as LSP relative
// deltas. Tokens spanning lines are emitted for their first line only.
func (s *Server) semanticTokens(path string) []uint32 {
	text, ok := s.document(path)
	if !ok {
		return []uint32{}
	}
	tokens := tokensOf(text)
	program := parseProgramFromTokens(tokens)
	functions, types, namespaces := map[string]bool{}, map[string]bool{}, map[string]bool{}
	for _, decl := range declarations(program) {
		switch decl.kind {
		case 12, 6:
			functions[decl.name] = true
		case 10, 23, 11:
			types[decl.name] = true
		case 2:
			namespaces[decl.name] = true
		}
	}
	if program != nil {
		for _, stmt := range program.Statements {
			if imp, ok := stmt.(*ast.ImportStatement); ok {
				if imp.Alias != nil {
					namespaces[imp.Alias.Value] = true
				} else if imp.Path != nil && len(imp.Names) == 0 && !imp.Open {
					namespaces[modules.LastSegment(imp.Path.Value)] = true
				}
			}
		}
	}
	var lengths []int
	data := []uint32{}
	prevLine, prevStart := 0, 0
	for i, tok := range tokens {
		kind := -1
		switch {
		case tok.TokenKind.IsKeyword():
			kind = tokKeyword
		case tok.TokenKind == token.COMMENT:
			kind = tokComment
		case tok.TokenKind == token.STRING:
			kind = tokString
		case tok.TokenKind == token.INT || tok.TokenKind == token.FLOAT:
			kind = tokNumber
		case tok.TokenKind == token.IDENT:
			name := tok.Literal
			previousDot := i > 0 && tokens[i-1].TokenKind == token.DOT
			nextParen := i+1 < len(tokens) && tokens[i+1].TokenKind == token.LPAREN
			switch {
			case name == "open" || name == "module" || name == "derive":
				kind = tokKeyword
			case (name == "effects" || name == "forbids" || name == "laws") && i+1 < len(tokens) && tokens[i+1].TokenKind == token.LBRACE,
				name == "operator" && nextParen:
				// Contextual clause keywords (docs/spec/60-effects-allocation.md
				// section 2, 10-syntax.md section 14): keywords only in front of
				// their brace or parenthesis, identifiers elsewhere.
				kind = tokKeyword
			case previousDot:
				kind = tokProperty
				if nextParen {
					kind = tokFunction
				}
			case namespaces[name]:
				kind = tokNamespace
			case functions[name] || nextParen && !builtinTypes[name]:
				kind = tokFunction
			case types[name] || builtinTypes[name] || (name != "" && name[0] >= 'A' && name[0] <= 'Z'):
				kind = tokType
			default:
				kind = tokVariable
			}
		case tok.TokenKind >= token.LCHEV && tok.TokenKind <= token.LOR && tok.TokenKind != token.COMMA && tok.TokenKind != token.DOT && tok.TokenKind != token.COLON && tok.TokenKind != token.SEMI:
			kind = tokOperator
		}
		if kind < 0 {
			continue
		}
		line, start := tok.Line-1, tok.Column-1
		length := tok.EndColumn - tok.Column
		if tok.EndLine != tok.Line {
			// First line only: to the end of the line the token starts on.
			if lengths == nil {
				lengths = lineLengths(text)
			}
			lineLen := 0
			if line >= 0 && line < len(lengths) {
				lineLen = lengths[line]
			}
			length = lineLen - start
		}
		if length <= 0 || line < prevLine || (line == prevLine && start < prevStart) {
			continue
		}
		deltaLine := line - prevLine
		deltaStart := start
		if deltaLine == 0 {
			deltaStart = start - prevStart
		}
		data = append(data, uint32(deltaLine), uint32(deltaStart), uint32(length), uint32(kind), 0)
		prevLine, prevStart = line, start
	}
	return data
}

// lineLengths computes the UTF-16 length of every 0-based line in text in a
// single O(N) pass, excluding trailing CR/LF terminators.
func lineLengths(text string) []int {
	lengths := make([]int, 0, strings.Count(text, "\n")+1)
	start := 0
	for i := 0; i < len(text); i++ {
		if text[i] == '\n' {
			end := i
			if end > start && text[end-1] == '\r' {
				end--
			}
			lengths = append(lengths, utf16LineLength(text[start:end]))
			start = i + 1
		}
	}
	end := len(text)
	if end > start && text[end-1] == '\r' {
		end--
	}
	lengths = append(lengths, utf16LineLength(text[start:end]))
	return lengths
}

func utf16LineLength(line string) int {
	for i := 0; i < len(line); i++ {
		if line[i] >= 0x80 {
			return lsp.UTF8ToUTF16Offset(line, len(line))
		}
	}
	return len(line)
}

// ServeStdio runs the server on the process's standard streams.
func ServeStdio() error {
	return Serve(os.Stdin, os.Stdout, os.Stderr)
}
