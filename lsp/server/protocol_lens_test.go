package server

import (
	"encoding/json"
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/internal/invariantplaces"
	"github.com/SCKelemen/oak/prove"
)

// lensSession is a server with the documents of one program open.
type lensSession struct {
	t    *testing.T
	c    *client
	root string
}

// openDocuments writes a program under a fresh directory, starts a server
// and opens the named documents, waiting for the analysis of each.
func openDocuments(t *testing.T, files map[string]string, documents ...string) *lensSession {
	t.Helper()
	root := t.TempDir()
	for name, text := range files {
		writeFile(t, filepath.Join(root, filepath.FromSlash(name)), text)
	}
	c, _ := startServerWithHandle(t)
	c.request("initialize", map[string]interface{}{"capabilities": map[string]interface{}{}})
	c.notify("initialized", map[string]interface{}{})
	session := &lensSession{t: t, c: c, root: root}
	for _, document := range documents {
		c.notify("textDocument/didOpen", map[string]interface{}{
			"textDocument": map[string]interface{}{"uri": session.uri(document), "languageId": "oak", "version": 1, "text": files[document]},
		})
		c.awaitDiagnostics(session.uri(document))
	}
	return session
}

func (s *lensSession) uri(document string) string {
	return fileURI(filepath.Join(s.root, filepath.FromSlash(document)))
}

// lenses are the titles of a document's lenses by their line (from 1).
func (s *lensSession) lenses(document string) map[int]string {
	s.t.Helper()
	raw := s.c.request("textDocument/codeLens", map[string]interface{}{"textDocument": map[string]string{"uri": s.uri(document)}})
	var lenses []wireCodeLens
	if err := json.Unmarshal(raw, &lenses); err != nil {
		s.t.Fatalf("codeLens: %v\n%s", err, raw)
	}
	titles := map[int]string{}
	for _, lens := range lenses {
		if lens.Command != nil {
			titles[lens.Range.Start.Line+1] = lens.Command.Title
		}
	}
	return titles
}

// prove runs a prove command of the server and returns its rows, or the
// words of its failure, with the diagnostics the server published for
// each document while the command ran, by the document's URI.
func (s *lensSession) prove(command string, arguments ...interface{}) (rows []prove.JSONVerdict, failure string, published map[string][]string) {
	s.t.Helper()
	s.c.next++
	id := s.c.next
	s.c.send(map[string]interface{}{"id": id, "method": "workspace/executeCommand", "params": map[string]interface{}{"command": command, "arguments": arguments}})
	published = map[string][]string{}
	for {
		var envelope struct {
			ID     *int            `json:"id"`
			Method string          `json:"method"`
			Result json.RawMessage `json:"result"`
			Error  *struct {
				Message string `json:"message"`
			} `json:"error"`
			Params struct {
				URI         string `json:"uri"`
				Diagnostics []struct {
					Message string `json:"message"`
				} `json:"diagnostics"`
			} `json:"params"`
		}
		if err := json.Unmarshal(s.c.read(), &envelope); err != nil {
			s.t.Fatal(err)
		}
		if envelope.Method == "textDocument/publishDiagnostics" {
			published[envelope.Params.URI] = nil
			for _, diagnostic := range envelope.Params.Diagnostics {
				published[envelope.Params.URI] = append(published[envelope.Params.URI], diagnostic.Message)
			}
			continue
		}
		if envelope.ID == nil || *envelope.ID != id {
			continue
		}
		if envelope.Error != nil {
			return nil, envelope.Error.Message, published
		}
		var report proveCommandResult
		if err := json.Unmarshal(envelope.Result, &report); err != nil {
			s.t.Fatalf("%s: %v\n%s", command, err, envelope.Result)
		}
		return report.Verdicts, "", published
	}
}

// The lens of a protocol says what the rows of the same call say of
// every invariant of the protocol (library request D105).
//
// The server proves the package of a document, and the lens over a
// protocol counts the verdicts of the protocol's properties. It paired a
// theorem with a protocol by a loop of its own over the open document's
// top-level declarations: an invariant stated in another file of the
// package was not counted, so the lens said `✓ decided (1 properties)`
// over a protocol whose other invariant the same call had refuted; a
// protocol of a module nested in the document had no lens; and a theorem
// that a test file declares had no row, since the model the server
// proves a package with a protocol on was loaded without the test files.
// The lens asks the function that says which theorems are a protocol's,
// of the package's program (compiler.InvariantTheorems).
//
// The rows place the theorem in every place a program can state it
// (internal/invariantplaces). The document is the file that declares the
// protocol, and the measure is the row of the theorem in the call's own
// answer: where the package's program holds the invariant, the lens over
// the protocol says refuted in the half whose program breaks it and
// decided in the half that keeps it. Where it does not, the importer of a
// package in a directory states it, there is no row and no lens: the
// lens's reach is the document's own package, as `oak prove` of that
// package (docs/spec/112-protocols.md section 4).
func TestTheLensOfAProtocolSaysWhatTheCallsRowsSay(t *testing.T) {
	for _, half := range []struct {
		name   string
		broken bool
	}{{"broken", true}, {"kept", false}} {
		for _, row := range invariantplaces.Rows(half.broken) {
			t.Run(row.Name+"/"+half.name, func(t *testing.T) {
				session := openDocuments(t, row.Files, row.Document)
				if before, shown := session.lenses(row.Document)[row.Line]; shown != row.InPackage || shown && before != "▶ Prove protocol" {
					t.Errorf("before the call: the lens of the protocol is %q (shown: %v), and the package's program holds its invariant: %v", before, shown, row.InPackage)
				}
				rows, failure, _ := session.prove(cmdProveFile, session.uri(row.Document))
				var theorem *prove.JSONVerdict
				for i, verdict := range rows {
					if verdict.Name == invariantplaces.Theorem || strings.HasSuffix(verdict.Name, "__"+invariantplaces.Theorem) {
						theorem = &rows[i]
					}
				}
				after, shown := session.lenses(row.Document)[row.Line]
				if !row.InPackage {
					// No invariant of the protocol in the document's
					// package: no row of one, and no lens.
					if theorem != nil && theorem.Invariant || shown {
						t.Errorf("the call's row is %+v and the lens %q (shown: %v); want neither: the package's program holds no invariant of the protocol (%s)", theorem, after, shown, failure)
					}
					return
				}
				if failure != "" || theorem == nil || !theorem.Invariant {
					t.Fatalf("the call's row of %s is %+v (%s); want the protocol's invariant", invariantplaces.Theorem, theorem, failure)
				}
				want := "✓ decided (1 properties)"
				if half.broken {
					want = "✗ refuted (1 refuted, 0 decided, 0 open)"
				}
				if (theorem.Status == prove.Refuted) != half.broken || !shown || after != want {
					t.Errorf("the call says %s of the invariant, and the lens of the protocol %q (shown: %v); want %q", theorem.Status, after, shown, want)
				}
			})
		}
	}
}

// An invariant stated in another file of the package is counted by the
// lens of its protocol (library request D105): the program that was
// reported. One invariant stands beside the protocol and holds; another
// stands in a second file and is broken. The call refutes the second, and
// the lens over the protocol said `✓ decided (1 properties)`. It counts
// the protocol's properties with the verdicts it has: where one has none
// yet, it says how many of them are decided, and not that the protocol
// is.
func TestTheLensCountsAnInvariantOfAnotherFile(t *testing.T) {
	files := map[string]string{
		"oak.mod": "module example.com/held\noak 0.1.0\n",
		"main.oak": strings.Join([]string{
			"package main",
			"",
			"Gate: protocol = {",
			"  data { n: u8 }",
			"  init { n: u8(0) }",
			"  initial Run",
			"  up: Run -> Run when data.n < u8(5) then { data.n = data.n + u8(1) }",
			"}",
			"kept: invariant (s: GateState, d: GateData) { d.n <= u8(5) }",
			"main: (): i32 = 42",
			"",
		}, "\n"),
		"laws.oak": "package main\n\nbroken: invariant (s: GateState, d: GateData) { d.n <= u8(3) }\n",
	}
	session := openDocuments(t, files, "main.oak")
	// One theorem proved alone: the protocol's other invariant has no
	// verdict yet, and the lens does not say the protocol decided.
	if rows, failure, _ := session.prove(cmdProveTheorem, session.uri("main.oak"), "kept"); failure != "" || len(rows) != 1 || rows[0].Status != prove.Decided {
		t.Fatalf("the call for the theorem beside the protocol: %+v (%s); want it decided", rows, failure)
	}
	if want, got := "▶ Prove protocol (1 of 2 properties decided)", session.lenses("main.oak")[3]; got != want {
		t.Errorf("after one theorem is proved alone, the lens of the protocol is %q, want %q", got, want)
	}
	rows, failure, published := session.prove(cmdProveFile, session.uri("main.oak"))
	said := map[string]prove.Status{}
	for _, row := range rows {
		said[row.Name] = row.Status
	}
	if failure != "" || said["kept"] != prove.Decided || said["broken"] != prove.Refuted {
		t.Fatalf("the call: %v (%s); want kept decided and broken refuted", said, failure)
	}
	lenses := session.lenses("main.oak")
	if want := "✗ refuted (1 refuted, 1 decided, 0 open)"; lenses[3] != want {
		t.Errorf("the lens of the protocol is %q, want %q: the call refuted an invariant of it", lenses[3], want)
	}
	if !strings.HasPrefix(lenses[9], "✓ decided (") {
		t.Errorf("the lens of the theorem beside the protocol is %q, want it decided", lenses[9])
	}
	// The refuted theorem's own diagnostic belongs to its file, which is
	// not open: the open document has none, and the lens is what says it.
	if messages := published[session.uri("main.oak")]; len(messages) != 0 {
		t.Errorf("diagnostics of main.oak: %q", messages)
	}
}

// A theorem of a package that is not the root is no obligation of an
// invariant for the end of its name (library request D105).
//
// The prover generates two obligations for an invariant, named after it
// with the ends `__base` and `__step`, and the server leaves them out of
// what it keeps and lists, since the invariant's own row says them. It
// read the end of a row's name for that. A theorem `step` of a module has
// the internal name `<path>__step`: its verdict was never kept, so that
// when another theorem was proved alone and the server published the
// verdicts it had, the refuted theorem's diagnostic was withdrawn. The
// server asks the declaration's origin, which the generator alone sets.
func TestATheoremNamedStepIsKeptLikeAnyOther(t *testing.T) {
	files := map[string]string{
		"oak.mod": "module example.com/held\noak 0.1.0\n",
		"main.oak": strings.Join([]string{
			"package main",
			"",
			"module m {",
			"  step: theorem (x: u8) { x < u8(200) }",
			"  base: theorem (x: u8) { x == x }",
			"  pub run: (): i32 = 42",
			"}",
			"plain: theorem (x: u8) { x < u8(200) }",
			"main: (): i32 = m.run()",
			"",
		}, "\n"),
	}
	session := openDocuments(t, files, "main.oak")
	uri := session.uri("main.oak")
	refuted := func(messages []string) string {
		var names []string
		for _, message := range messages {
			name, _, _ := strings.Cut(strings.TrimPrefix(message, "theorem "), " ")
			names = append(names, name)
		}
		return strings.Join(names, " ")
	}
	const both = "example_dcom_sheld_sm__step plain"
	rows, failure, published := session.prove(cmdProveFile, uri)
	if failure != "" || len(rows) != 3 || refuted(published[uri]) != both {
		t.Fatalf("the call for the file: %d rows (%s), diagnostics of %q; want three rows and the two refuted theorems, %q", len(rows), failure, refuted(published[uri]), both)
	}
	// One theorem proved alone: the server publishes every verdict it has.
	rows, failure, published = session.prove(cmdProveTheorem, uri, "plain")
	if failure != "" || len(rows) != 1 || refuted(published[uri]) != both {
		t.Errorf("the call for one theorem: %d rows (%s), diagnostics of %q; want the one row, and both refuted theorems still said: %q", len(rows), failure, refuted(published[uri]), both)
	}
}

// The root of a package in a directory states an invariant over the
// package's protocol: the call for the root says it at the theorem, and
// the lens in the package's own file says what the call for the package
// says, which holds no such theorem (docs/spec/112-protocols.md section
// 4: the lens's reach is the document's own package).
func TestTheLensOfAPackageBehindARootReadsItsOwnPackage(t *testing.T) {
	var row invariantplaces.Row
	for _, candidate := range invariantplaces.Rows(true) {
		if candidate.Name == "D-root-q" {
			row = candidate
		}
	}
	session := openDocuments(t, row.Files, "main.oak", row.Document)
	rows, failure, published := session.prove(cmdProveFile, session.uri("main.oak"))
	if failure != "" || len(rows) != 1 || rows[0].Name != invariantplaces.Theorem || rows[0].Status != prove.Refuted || !rows[0].Invariant {
		t.Fatalf("the call for the root: %+v (%s); want the invariant refuted", rows, failure)
	}
	line := 0
	for number, text := range strings.Split(row.Files["main.oak"], "\n") {
		if strings.HasPrefix(text, invariantplaces.Theorem+": invariant") {
			line = number + 1
		}
	}
	if title := session.lenses("main.oak")[line]; !strings.HasPrefix(title, "✗ refuted: ") {
		t.Errorf("the lens of the theorem in the root is %q, want it refuted", title)
	}
	if messages := published[session.uri("main.oak")]; len(messages) != 1 || !strings.Contains(messages[0], fmt.Sprintf("theorem %s refuted", invariantplaces.Theorem)) {
		t.Errorf("diagnostics of the root's file: %q; want the refuted theorem", messages)
	}
	if title, shown := session.lenses(row.Document)[row.Line]; shown {
		t.Errorf("the lens of the protocol in the package's file is %q; the package's own program holds no invariant of it", title)
	}
}
