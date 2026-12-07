package server

// In-editor theorem verdicts, CodeLens, and proof commands (LE-13).
//
// Proving inside the language server runs exclusively through the in-process
// Go ladder (prove.TheoremsWithContext) under a bounded context timeout: it
// never invokes cc, lean, or any external binary. Verdicts are cached per
// (sourceDigest, theoremName) so repeated saves of unchanged theorems are
// instant cache hits, while editing a theorem or any non-theorem declaration
// invalidates affected entries.

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"time"
	"unicode/utf8"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/prove"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

const (
	cmdProveFile    = "oak.proveFile"
	cmdProveTheorem = "oak.proveTheorem"

	// defaultProofBudget bounds in-process proving triggered from the editor.
	defaultProofBudget = 2 * time.Second

	// maxProofCacheEntries bounds resident memory held by the in-process proof cache.
	maxProofCacheEntries = 512
)

type proofCacheKey struct {
	digest string
	name   string
}

type proverState struct {
	mu     sync.Mutex
	cache  map[proofCacheKey]prove.Result
	order  []proofCacheKey
	budget time.Duration
}

type wireCodeLens struct {
	Range   wireRange    `json:"range"`
	Command *wireCommand `json:"command,omitempty"`
}

type wireCommand struct {
	Title     string        `json:"title"`
	Command   string        `json:"command"`
	Arguments []interface{} `json:"arguments,omitempty"`
}

type rpcError struct {
	code    int
	message string
}

type proveCommandResult struct {
	prove.JSONReport
	CacheHits int `json:"cache_hits,omitempty"`
}

func (s *Server) proverState() *proverState {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.prover == nil {
		s.prover = &proverState{
			cache:  map[proofCacheKey]prove.Result{},
			budget: defaultProofBudget,
		}
	}
	return s.prover
}

func (s *Server) proofBudget() time.Duration {
	ps := s.proverState()
	ps.mu.Lock()
	defer ps.mu.Unlock()
	if ps.budget <= 0 {
		return defaultProofBudget
	}
	return ps.budget
}

func (ps *proverState) lookup(key proofCacheKey) (prove.Result, bool) {
	ps.mu.Lock()
	defer ps.mu.Unlock()
	r, ok := ps.cache[key]
	return r, ok
}

func (ps *proverState) store(key proofCacheKey, r prove.Result) {
	if prove.IsCancelledResult(r) {
		return
	}
	ps.mu.Lock()
	defer ps.mu.Unlock()
	if _, exists := ps.cache[key]; !exists {
		for len(ps.cache) >= maxProofCacheEntries && len(ps.order) > 0 {
			oldest := ps.order[0]
			ps.order[0] = proofCacheKey{}
			ps.order = ps.order[1:]
			delete(ps.cache, oldest)
		}
		if len(ps.cache) >= maxProofCacheEntries {
			clear(ps.cache)
			ps.order = nil
		}
		if len(ps.order) > 0 && cap(ps.order) > 2*maxProofCacheEntries {
			compacted := make([]proofCacheKey, len(ps.order), maxProofCacheEntries)
			copy(compacted, ps.order)
			ps.order = compacted
		}
		ps.order = append(ps.order, key)
	}
	ps.cache[key] = r
}

// snapshotPackage captures the open overlay and all open file paths inside dir.
func (s *Server) snapshotPackage(dir string) (overlay map[string]string, open []string) {
	s.mu.Lock()
	defer s.mu.Unlock()
	overlay = make(map[string]string, len(s.docs))
	for p, text := range s.docs {
		overlay[p] = text
		if sameFilePath(filepath.Dir(p), dir) {
			open = append(open, p)
		}
	}
	sort.Strings(open)
	return overlay, open
}

// checkPackageForProof compiles the package with prove.Obligations enabled
// inside the same panic-recovery boundary as checkPackage. It is the
// package checkPackage reads, with its test files where it has some: a
// theorem a test file declares is the package's, which `oak prove <dir>`
// decides (docs/spec/125-verification.md section 4.2), and a package that
// declares a protocol or a law, which is proved on this model, had no row
// for one.
func (s *Server) checkPackageForProof(dir string, overlay map[string]string) (model *compiler.SemanticModel, err error) {
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			model, err = nil, s.recovered(value, outer)
		}
	}()
	comp := compiler.New().WithPackageDir(dir).WithOverlay(overlay)
	if dirHasTestFiles(dir, overlay) {
		comp = comp.WithTestFiles(true)
	}
	return comp.WithSyntaxRewrite(prove.Obligations).SemanticModel().Get()
}

// generatedObligations names the theorems the prover generated for the
// invariants of a model's protocols (prove.ProtocolObligations), each with
// its invariant. The declaration's origin says so, which the generator
// alone sets (ast.ProtocolProofOrigin). A row is not taken for one by the
// end of its name: a theorem `step` of a package that is not the root has
// that end too (`<path>__step`), and it is a theorem of the program like
// any other.
func generatedObligations(model *compiler.SemanticModel) map[string]string {
	generated := map[string]string{}
	if model == nil || model.Tree == nil || model.Tree.Root == nil {
		return generated
	}
	for _, stmt := range model.Tree.Root.Statements {
		if fn, isFn := stmt.(*ast.FunctionStatement); isFn && fn.Theorem && fn.Name != nil && fn.ProtocolProof != nil && fn.ProtocolProof.Invariant != "" {
			generated[fn.Name.Value] = fn.ProtocolProof.Invariant
		}
	}
	return generated
}

// proveInProcess runs the in-process Go prover inside the panic boundary so an
// unexpected prover panic never kills the LSP session.
func (s *Server) proveInProcess(ctx context.Context, model *compiler.SemanticModel, names []string) (results []prove.Result, err error) {
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			results, err = nil, s.recovered(value, outer)
		}
	}()
	if len(names) == 0 {
		return prove.TheoremsWithContext(ctx, model, prove.DefaultCases)
	}
	return prove.TheoremsForNamesWithContext(ctx, model, names, prove.DefaultCases)
}

// onDidSave re-analyzes the package and, when it compiles cleanly and contains
// theorems or protocol properties, runs the in-process budgeted prover and
// publishes combined compiler + proof diagnostics in one notification per file.
func (s *Server) onDidSave(path string) {
	dir := filepath.Dir(path)
	overlay, open := s.snapshotPackage(dir)
	if guardErr := validatePackageDir(dir, overlay); guardErr != nil {
		s.mu.Lock()
		s.models[dir] = &analysis{err: guardErr}
		s.mu.Unlock()
		compilerDiags := collectCompilerDiagnostics(nil, guardErr, open)
		s.publishPackageDiagnostics(dir, compilerDiags, open, nil)
		return
	}
	model, err := s.checkPackage(dir, overlay)
	s.mu.Lock()
	s.models[dir] = &analysis{model: model, err: err}
	if model != nil {
		s.checked[dir] = model
	}
	s.mu.Unlock()

	compilerDiags := collectCompilerDiagnostics(model, err, open)
	var proofResults []prove.Result
	if err == nil && model != nil && hasProvableItems(model) {
		if results, _, perr := s.provePackage(dir, overlay, model, nil, false); perr == nil {
			proofResults = results
		}
	}
	s.publishPackageDiagnostics(dir, compilerDiags, open, proofResults)
}

func collectCompilerDiagnostics(model *compiler.SemanticModel, err error, open []string) []*diagnostic.Diagnostic {
	var all []*diagnostic.Diagnostic
	if model != nil {
		all = append(all, model.Diagnostics...)
	}
	var diagErr *compiler.DiagnosticError
	if errors.As(err, &diagErr) {
		all = append(all, diagErr.Diagnostics...)
	} else if err != nil && len(open) != 0 {
		all = append(all, failureDiagnostic(open[0], err))
	}
	return all
}

func (s *Server) publishPackageDiagnostics(dir string, compilerDiags []*diagnostic.Diagnostic, open []string, proofResults []prove.Result) {
	sortedOpen := append([]string(nil), open...)
	sort.Strings(sortedOpen)
	for i, path := range sortedOpen {
		diags := lspDiagnostics(compilerDiags, path, dir, i == 0)
		diags = append(diags, proofDiagnostics(proofResults, path, dir, i == 0)...)
		s.notify("textDocument/publishDiagnostics", map[string]interface{}{
			"uri":         fileURI(path),
			"diagnostics": diags,
		})
	}
}

func hasProvableItems(model *compiler.SemanticModel) bool {
	if model == nil || model.Tree == nil || model.Tree.Root == nil {
		return false
	}
	if len(typechecker.Theorems(model.Tree.Root)) > 0 {
		return true
	}
	for _, decl := range compiler.Protocols(model.Tree) {
		if decl != nil && len(decl.Liveness) > 0 {
			return true
		}
	}
	return hasDeclaredLaws(model.Tree.Root)
}

func needsObligationRewrite(model *compiler.SemanticModel) bool {
	if model == nil || model.Tree == nil || model.Tree.Root == nil {
		return false
	}
	return len(compiler.Protocols(model.Tree)) > 0 || hasDeclaredLaws(model.Tree.Root)
}

func hasDeclaredLaws(root *ast.Program) bool {
	if root == nil {
		return false
	}
	for _, stmt := range root.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && len(fn.Laws) > 0 {
			return true
		}
	}
	return false
}

// targetPropertyNames returns the user-facing proof property names of model in
// source order (theorems, operator laws, and protocol liveness entries,
// excluding synthetic invariant __base/__step obligations and guard-exclusivity
// helper pairs which fold into summary rows).
func targetPropertyNames(model *compiler.SemanticModel) []string {
	if model == nil || model.Tree == nil || model.Tree.Root == nil {
		return nil
	}
	var names []string
	seen := map[string]bool{}
	for _, thm := range typechecker.Theorems(model.Tree.Root) {
		if thm == nil || thm.Name == nil {
			continue
		}
		if thm.ProtocolProof != nil {
			continue
		}
		if !seen[thm.Name.Value] {
			seen[thm.Name.Value] = true
			names = append(names, thm.Name.Value)
		}
	}
	for _, decl := range compiler.Protocols(model.Tree) {
		if decl == nil || decl.Name == nil {
			continue
		}
		prefix := compiler.ProtocolPrefix(decl.Name.Value)
		for k := range decl.Liveness {
			rowName := fmt.Sprintf("%s_live%d", prefix, k+1)
			if !seen[rowName] {
				seen[rowName] = true
				names = append(names, rowName)
			}
		}
	}
	return names
}

// provePackage discharges all (or onlyNames) theorems of the package at dir,
// consulting the per-theorem proof cache unless force is true.
func (s *Server) provePackage(dir string, overlay map[string]string, model *compiler.SemanticModel, onlyNames []string, force bool) ([]prove.Result, int, error) {
	proofModel := model
	if needsObligationRewrite(model) {
		pm, err := s.checkPackageForProof(dir, overlay)
		if err != nil {
			return nil, 0, err
		}
		if pm != nil {
			proofModel = pm
		}
	}

	digests := computePackageDigest(dir, overlay)
	ps := s.proverState()

	targets := onlyNames
	if len(targets) == 0 {
		targets = targetPropertyNames(proofModel)
	}
	if len(targets) == 0 {
		return nil, 0, nil
	}

	cachedByName := make(map[string]prove.Result, len(targets))
	var missing []string
	cacheHits := 0
	if !force {
		for _, name := range targets {
			if r, ok := ps.lookup(digests.keyFor(name)); ok {
				// Recompute current source location in case lines shifted above.
				r.File, r.Line, r.Column, r.EndLine, r.EndColumn = "", 0, 0, 0, 0
				cachedByName[name] = r
				cacheHits++
				s.proofCacheHits.Add(1)
			} else {
				missing = append(missing, name)
			}
		}
	} else {
		missing = append(missing, targets...)
	}

	// An invariant's two obligations are reported through the invariant's
	// own row: they are neither kept as verdicts nor listed.
	generated := generatedObligations(proofModel)
	var fresh []prove.Result
	if len(missing) > 0 {
		ctx, cancel := context.WithTimeout(context.Background(), s.proofBudget())
		defer cancel()
		var runNames []string
		// When proving the whole package with all theorems uncached, pass nil
		// so advisory guard-exclusivity rows are included too.
		if len(onlyNames) > 0 || len(missing) < len(targets) {
			runNames = missing
		}
		var err error
		fresh, err = s.proveInProcess(ctx, proofModel, runNames)
		if err != nil {
			return nil, cacheHits, err
		}
		for _, r := range fresh {
			if r.Advisory {
				continue
			}
			if _, isObl := generated[r.Name]; isObl {
				continue
			}
			ps.store(digests.keyFor(r.Name), r)
		}
	}

	// Merge cached hits and fresh results in deterministic source order.
	freshByName := make(map[string]prove.Result, len(fresh))
	var extras []prove.Result
	targetSet := make(map[string]bool, len(targets))
	for _, name := range targets {
		targetSet[name] = true
	}
	for _, r := range fresh {
		if targetSet[r.Name] {
			freshByName[r.Name] = r
		} else if !r.Advisory {
			if _, isObl := generated[r.Name]; !isObl {
				extras = append(extras, r)
			}
		} else {
			extras = append(extras, r)
		}
	}

	merged := make([]prove.Result, 0, len(targets)+len(extras))
	for _, name := range targets {
		if r, ok := freshByName[name]; ok {
			merged = append(merged, r)
		} else if r, ok := cachedByName[name]; ok {
			merged = append(merged, r)
		}
	}
	merged = append(merged, extras...)
	prove.AttachLocations(merged, proofModel)
	return merged, cacheHits, nil
}

// cachedPackageResults collects every currently-cached verdict for the
// package's properties so publishing diagnostics after proving one theorem
// preserves valid diagnostics for sibling theorems in the same file.
func (s *Server) cachedPackageResults(dir string, overlay map[string]string, model *compiler.SemanticModel) []prove.Result {
	proofModel := model
	if needsObligationRewrite(model) {
		if pm, err := s.checkPackageForProof(dir, overlay); err == nil && pm != nil {
			proofModel = pm
		}
	}
	digests := computePackageDigest(dir, overlay)
	ps := s.proverState()
	targets := targetPropertyNames(proofModel)
	var out []prove.Result
	for _, name := range targets {
		if r, ok := ps.lookup(digests.keyFor(name)); ok {
			r.File, r.Line, r.Column, r.EndLine, r.EndColumn = "", 0, 0, 0, 0
			out = append(out, r)
		}
	}
	prove.AttachLocations(out, proofModel)
	return out
}

// protocolProperties are the rows of a protocol the document declares: its
// invariants and one for each `eventually` entry, named as the prover
// names them.
//
// The invariants are the theorems the program of the document's package
// states over the protocol's state and data, wherever they stand: beside
// the protocol, in another file or a test file of the package, in a
// module nested in it, in a package it imports. They are found in one
// place, the elaborated program, by the function that says which theorems
// are a protocol's (compiler.InvariantTheorems; docs/spec/112-protocols.md
// section 4, library request D105). The lens paired them by a loop of its
// own over the open document's top-level declarations: an invariant
// stated in another file was not counted, and the lens said `decided`
// over a protocol whose invariant the same call had refuted.
//
// qualified is the protocol's name from the root: `Name`, and `m.Name` in
// the module `m` nested in the document. Where the package has no model,
// one that does not check, there is no program and no row: the theorems
// that stand beside the declaration are named, by the same function.
func protocolProperties(model *compiler.SemanticModel, decl *ast.ProtocolDeclaration, beside []ast.Statement, qualified string) []string {
	var rows []string
	name := decl.Name.Value
	built := (*ast.ProtocolDeclaration)(nil)
	if model != nil && model.Tree != nil {
		built = compiler.ProtocolNamed(model.Tree, qualified)
	}
	if built != nil {
		// The rows of a package's protocol are named by the package's
		// names, as the prover names them (compiler.ProtocolPrefix).
		name = built.Name.Value
		for _, theorem := range compiler.InvariantTheorems(model.Tree.Root, built) {
			rows = append(rows, theorem.Name.Value)
		}
	} else {
		for _, theorem := range compiler.InvariantTheorems(&ast.Program{Statements: beside}, decl) {
			rows = append(rows, theorem.Name.Value)
		}
	}
	prefix := compiler.ProtocolPrefix(name)
	for k := range decl.Liveness {
		rows = append(rows, fmt.Sprintf("%s_live%d", prefix, k+1))
	}
	return rows
}

// codeLenses returns CodeLens entries above every top-level theorem and every
// protocol declaring invariants or liveness properties in path: a protocol
// the document declares at its top, and one of a module nested in it,
// whose invariants are rows of the same call.
func (s *Server) codeLenses(path string) []wireCodeLens {
	text, ok := s.document(path)
	if !ok {
		data, err := safeReadSourceFile(path)
		if err != nil {
			return []wireCodeLens{}
		}
		text = string(data)
	}
	dir := filepath.Dir(path)
	overlay, _ := s.snapshotPackage(dir)
	overlay[path] = text
	digests := computePackageDigest(dir, overlay)

	program := parser.New(layout.New(scanner.New(text))).ParseProgram()
	if program == nil {
		return []wireCodeLens{}
	}

	model := s.modelForFile(path)
	ps := s.proverState()
	uri := fileURI(path)
	lenses := []wireCodeLens{}

	var declarations func(statements []ast.Statement, modules []string)
	declarations = func(statements []ast.Statement, modules []string) {
		for _, stmt := range statements {
			switch decl := stmt.(type) {
			case *ast.FunctionStatement:
				if len(modules) != 0 || !decl.Theorem || decl.Name == nil || decl.Name.Token.Line <= 0 {
					continue
				}
				name := decl.Name.Value
				title := "▶ Prove theorem"
				if verdict, cached := ps.lookup(digests.keyFor(name)); cached {
					title = formatTheoremLensTitle(verdict)
				}
				lenses = append(lenses, wireCodeLens{
					Range: wireRng(tokenRange(decl.Name.Token)),
					Command: &wireCommand{
						Title:     title,
						Command:   cmdProveTheorem,
						Arguments: []interface{}{uri, name},
					},
				})
			case *ast.ProtocolDeclaration:
				if decl.Name == nil || decl.Name.Token.Line <= 0 {
					continue
				}
				props := protocolProperties(model, decl, statements, strings.Join(append(modules[:len(modules):len(modules)], decl.Name.Value), "."))
				if len(props) == 0 {
					continue
				}
				title := formatProtocolLensTitle(ps, digests, props)
				lenses = append(lenses, wireCodeLens{
					Range: wireRng(tokenRange(decl.Name.Token)),
					Command: &wireCommand{
						Title:     title,
						Command:   cmdProveFile,
						Arguments: []interface{}{uri},
					},
				})
			case *ast.ModuleDeclaration:
				if decl.Name != nil && decl.Body != nil {
					declarations(decl.Body.Statements, append(modules[:len(modules):len(modules)], decl.Name.Value))
				}
			}
		}
	}
	declarations(program.Statements, nil)
	return lenses
}

func formatTheoremLensTitle(v prove.Result) string {
	switch v.Status {
	case prove.Decided, prove.Proved:
		detail := shortProofDetail(v.Detail)
		if detail == "" {
			detail = "proved"
		}
		return fmt.Sprintf("✓ %s (%s)", v.Status, detail)
	case prove.Refuted:
		detail := shortProofDetail(v.Detail)
		if detail == "" {
			return "✗ refuted"
		}
		return "✗ refuted: " + detail
	case prove.Open:
		detail := shortProofDetail(v.Detail)
		if detail == "" {
			return "○ open"
		}
		return "○ open: " + detail
	default:
		return "▶ Prove theorem"
	}
}

func formatProtocolLensTitle(ps *proverState, digests packageDigestInfo, props []string) string {
	decided, refuted, open, cached := 0, 0, 0, 0
	for _, name := range props {
		v, ok := ps.lookup(digests.keyFor(name))
		if !ok {
			continue
		}
		cached++
		switch v.Status {
		case prove.Decided, prove.Proved:
			decided++
		case prove.Refuted:
			refuted++
		case prove.Open:
			open++
		}
	}
	if cached == 0 {
		return "▶ Prove protocol"
	}
	if refuted > 0 {
		return fmt.Sprintf("✗ refuted (%d refuted, %d decided, %d open)", refuted, decided, open)
	}
	if open > 0 {
		return fmt.Sprintf("○ open (%d open, %d decided)", open, decided)
	}
	// A property that has no verdict yet, one of another file after a
	// call that proved one theorem alone, is not said decided with the
	// rest.
	if cached < len(props) {
		return fmt.Sprintf("▶ Prove protocol (%d of %d properties decided)", decided, len(props))
	}
	return fmt.Sprintf("✓ decided (%d properties)", decided)
}

func shortProofDetail(detail string) string {
	detail = strings.TrimSpace(detail)
	if detail == "" {
		return ""
	}
	const maxRunes = 100
	if utf8.RuneCountInString(detail) <= maxRunes {
		return detail
	}
	runes := []rune(detail)
	return string(runes[:maxRunes-1]) + "…"
}

// executeCommand handles workspace/executeCommand for oak.proveFile and
// oak.proveTheorem.
func (s *Server) executeCommand(cmd string, args []json.RawMessage) (interface{}, *rpcError) {
	switch cmd {
	case cmdProveFile:
		if len(args) < 1 {
			return nil, &rpcError{code: -32602, message: cmdProveFile + " requires [uri]"}
		}
		uri, err := decodeURIArg(args[0])
		if err != nil {
			return nil, &rpcError{code: -32602, message: err.Error()}
		}
		path, err := uriPath(uri)
		if err != nil {
			return nil, &rpcError{code: -32602, message: err.Error()}
		}
		return s.runProveCommand(path, "")
	case cmdProveTheorem:
		if len(args) < 2 {
			return nil, &rpcError{code: -32602, message: cmdProveTheorem + " requires [uri, theoremName]"}
		}
		uri, err := decodeURIArg(args[0])
		if err != nil {
			return nil, &rpcError{code: -32602, message: err.Error()}
		}
		var theoremName string
		if err := json.Unmarshal(args[1], &theoremName); err != nil || strings.TrimSpace(theoremName) == "" {
			return nil, &rpcError{code: -32602, message: cmdProveTheorem + " requires a non-empty theorem name"}
		}
		path, err := uriPath(uri)
		if err != nil {
			return nil, &rpcError{code: -32602, message: err.Error()}
		}
		return s.runProveCommand(path, theoremName)
	default:
		return nil, &rpcError{code: -32602, message: "unknown command: " + cmd}
	}
}

func decodeURIArg(raw json.RawMessage) (string, error) {
	var uri string
	if err := json.Unmarshal(raw, &uri); err == nil && uri != "" {
		return uri, nil
	}
	var obj struct {
		URI string `json:"uri"`
	}
	if err := json.Unmarshal(raw, &obj); err == nil && obj.URI != "" {
		return obj.URI, nil
	}
	return "", errors.New("expected document URI argument")
}

func (s *Server) runProveCommand(path, theoremName string) (interface{}, *rpcError) {
	dir := filepath.Dir(path)
	overlay, open := s.snapshotPackage(dir)
	if !containsPath(open, path) {
		open = append(open, path)
	}
	if guardErr := validatePackageDir(dir, overlay); guardErr != nil {
		s.mu.Lock()
		s.models[dir] = &analysis{err: guardErr}
		s.mu.Unlock()
		compilerDiags := collectCompilerDiagnostics(nil, guardErr, open)
		s.publishPackageDiagnostics(dir, compilerDiags, open, nil)
		return nil, &rpcError{code: -32000, message: fmt.Sprintf("package validation failed: %v", guardErr)}
	}
	model, err := s.checkPackage(dir, overlay)
	s.mu.Lock()
	s.models[dir] = &analysis{model: model, err: err}
	if model != nil {
		s.checked[dir] = model
	}
	s.mu.Unlock()

	compilerDiags := collectCompilerDiagnostics(model, err, open)
	if err != nil || model == nil {
		s.publishPackageDiagnostics(dir, compilerDiags, open, nil)
		msg := "package does not compile"
		if err != nil {
			msg = fmt.Sprintf("package does not compile: %v", err)
		}
		return nil, &rpcError{code: -32000, message: msg}
	}

	var onlyNames []string
	force := false
	if theoremName != "" {
		onlyNames = []string{theoremName}
		force = true
	}
	results, cacheHits, perr := s.provePackage(dir, overlay, model, onlyNames, force)
	if perr != nil {
		s.publishPackageDiagnostics(dir, compilerDiags, open, nil)
		return nil, &rpcError{code: jsonRPCInternalError, message: perr.Error()}
	}
	if theoremName != "" && len(results) == 0 {
		return nil, &rpcError{code: -32602, message: "unknown theorem: " + theoremName}
	}

	// When proving a single theorem, publish diagnostics for all currently
	// cached verdicts in the package so sibling diagnostics stay intact.
	publishResults := results
	if theoremName != "" {
		publishResults = s.cachedPackageResults(dir, overlay, model)
	}
	s.publishPackageDiagnostics(dir, compilerDiags, open, publishResults)

	return proveCommandResult{
		JSONReport: prove.BuildJSONReport(results),
		CacheHits:  cacheHits,
	}, nil
}

func containsPath(paths []string, target string) bool {
	for _, p := range paths {
		if sameFilePath(p, target) {
			return true
		}
	}
	return false
}

// proofDiagnostics converts refuted and open proof results belonging to path
// into LSP Diagnostic entries. Decided and proved theorems emit no diagnostic.
// The results are those provePackage and cachedPackageResults give: the
// rows of the package's properties, with no obligation the prover
// generated for an invariant among them (generatedObligations), so that
// an invariant is said once, at its theorem.
func proofDiagnostics(results []prove.Result, path, dir string, isFirstOpen bool) []map[string]interface{} {
	if len(results) == 0 {
		return nil
	}
	var out []map[string]interface{}
	seen := map[string]bool{}
	for _, r := range results {
		if r.Advisory {
			continue
		}
		if r.Status != prove.Refuted && r.Status != prove.Open {
			continue
		}
		file := resolveDiagnosticFile(r.File, dir)
		if file != "" {
			if strings.HasPrefix(file, "<") || !sameFilePath(file, path) {
				continue
			}
		} else if !(sameFilePath(filepath.Dir(path), dir) && (isOnlyDocument(path, dir) || isFirstOpen)) {
			continue
		}

		rng := resultRange(r)
		severity := 1
		code := prove.CodeTheoremRefuted
		message := fmt.Sprintf("theorem %s refuted", r.Name)
		if r.Detail != "" {
			message = fmt.Sprintf("theorem %s refuted: %s", r.Name, r.Detail)
		}
		if r.Status == prove.Open {
			severity = 2
			code = prove.CodeTheoremOpen
			message = fmt.Sprintf("theorem %s open", r.Name)
			if r.Detail != "" {
				message = fmt.Sprintf("theorem %s open: %s", r.Name, r.Detail)
			}
		}
		key := fmt.Sprintf("%d:%d:%s:%s", rng.Start.Line, rng.Start.Character, code, message)
		if seen[key] {
			continue
		}
		seen[key] = true
		out = append(out, map[string]interface{}{
			"range":    wireRng(rng),
			"severity": severity,
			"code":     code,
			"source":   "oak",
			"message":  message,
			"data":     prove.VerdictJSON(r),
		})
	}
	return out
}

func resultRange(r prove.Result) lsp.Range {
	if r.Line <= 0 {
		return lsp.Range{}
	}
	startLine := r.Line - 1
	startChar := r.Column - 1
	if startChar < 0 {
		startChar = 0
	}
	endLine := r.EndLine - 1
	if endLine < startLine {
		endLine = startLine
	}
	endChar := r.EndColumn - 1
	if endLine == startLine && endChar <= startChar {
		endChar = startChar + len(r.Name)
	}
	return lsp.Range{
		Start: lsp.Position{Line: startLine, Character: startChar},
		End:   lsp.Position{Line: endLine, Character: endChar},
	}
}

type packageDigestInfo struct {
	packageHash string
	theoremKeys map[string]proofCacheKey
}

func (d packageDigestInfo) keyFor(name string) proofCacheKey {
	if key, ok := d.theoremKeys[name]; ok {
		return key
	}
	return proofCacheKey{digest: d.packageHash, name: name}
}

type theoremSpan struct {
	name  string
	start int
	end   int
	text  string
}

// computePackageDigest hashes the package's source (from overlay for open
// documents and disk for non-open .oak files + oak.mod) into a whole-package
// digest and per-theorem digests so editing one standalone theorem does not
// invalidate unrelated theorems in the same package.
func computePackageDigest(dir string, overlay map[string]string) packageDigestInfo {
	fileSet := map[string]string{}
	if entries, err := os.ReadDir(dir); err == nil {
		for _, entry := range entries {
			name := entry.Name()
			if entry.IsDir() || strings.HasPrefix(name, ".") || !strings.HasSuffix(name, ".oak") {
				continue
			}
			full := filepath.Join(dir, name)
			if _, inOverlay := overlay[full]; inOverlay {
				continue
			}
			if data, ok := readRegularFile(full); ok {
				fileSet[filepath.Clean(full)] = string(data)
			}
		}
	}
	for p, text := range overlay {
		if sameFilePath(filepath.Dir(p), dir) && strings.HasSuffix(p, ".oak") {
			fileSet[filepath.Clean(p)] = text
		}
	}
	paths := make([]string, 0, len(fileSet))
	for p := range fileSet {
		paths = append(paths, p)
	}
	sort.Strings(paths)

	pkgHasher := sha256.New()
	nonThmHasher := sha256.New()

	modPath := filepath.Clean(filepath.Join(dir, "oak.mod"))
	if modText, ok := overlay[modPath]; ok {
		_, _ = pkgHasher.Write([]byte("oak.mod\x00"))
		_, _ = pkgHasher.Write([]byte(modText))
		_, _ = nonThmHasher.Write([]byte("oak.mod\x00"))
		_, _ = nonThmHasher.Write([]byte(modText))
	} else if data, ok := readRegularFile(modPath); ok {
		_, _ = pkgHasher.Write([]byte("oak.mod\x00"))
		_, _ = pkgHasher.Write(data)
		_, _ = nonThmHasher.Write([]byte("oak.mod\x00"))
		_, _ = nonThmHasher.Write(data)
	}

	type parsedFile struct {
		path  string
		text  string
		spans []theoremSpan
	}
	parsed := make([]parsedFile, 0, len(paths))
	allTheoremNames := map[string]bool{}
	for _, p := range paths {
		text := fileSet[p]
		_, _ = pkgHasher.Write([]byte(filepath.Base(p) + "\x00"))
		_, _ = pkgHasher.Write([]byte(text))
		_, _ = pkgHasher.Write([]byte{0})

		program := parser.New(layout.New(scanner.New(text))).ParseProgram()
		var spans []theoremSpan
		if program != nil {
			for _, stmt := range program.Statements {
				fn, ok := stmt.(*ast.FunctionStatement)
				if !ok || !fn.Theorem || fn.Name == nil {
					continue
				}
				allTheoremNames[fn.Name.Value] = true
				start := fn.Name.Token.ByteStart
				end := fn.EndToken.ByteEnd
				if start >= 0 && end > start && end <= len(text) {
					spans = append(spans, theoremSpan{
						name:  fn.Name.Value,
						start: start,
						end:   end,
						text:  text[start:end],
					})
				}
			}
		}
		sort.Slice(spans, func(i, j int) bool { return spans[i].start < spans[j].start })
		parsed = append(parsed, parsedFile{path: p, text: text, spans: spans})
	}

	nonThmCallsTheorem := false
	thmBodies := map[string]string{}
	thmCallsOtherTheorem := map[string]bool{}
	thmCount := map[string]int{}

	for _, pf := range parsed {
		var outside strings.Builder
		cursor := 0
		for _, sp := range pf.spans {
			if sp.start < cursor {
				// Overlapping spans: fall back conservatively.
				nonThmCallsTheorem = true
				continue
			}
			chunk := pf.text[cursor:sp.start]
			if !nonThmCallsTheorem && textMentionsAnyOther(chunk, "", allTheoremNames) {
				nonThmCallsTheorem = true
			}
			outside.WriteString(chunk)
			outside.WriteString("\x00theorem:")
			outside.WriteString(sp.name)
			outside.WriteByte(0)
			cursor = sp.end

			thmCount[sp.name]++
			thmBodies[sp.name] = sp.text
			if textMentionsAnyOther(sp.text, sp.name, allTheoremNames) {
				thmCallsOtherTheorem[sp.name] = true
			}
		}
		tail := pf.text[cursor:]
		if !nonThmCallsTheorem && textMentionsAnyOther(tail, "", allTheoremNames) {
			nonThmCallsTheorem = true
		}
		outside.WriteString(tail)
		_, _ = nonThmHasher.Write([]byte(filepath.Base(pf.path) + "\x00"))
		_, _ = nonThmHasher.Write([]byte(outside.String()))
		_, _ = nonThmHasher.Write([]byte{0})
	}

	pkgHash := hex.EncodeToString(pkgHasher.Sum(nil))
	nonThmHash := hex.EncodeToString(nonThmHasher.Sum(nil))

	theoremKeys := make(map[string]proofCacheKey, len(allTheoremNames))
	for name := range allTheoremNames {
		body, hasBody := thmBodies[name]
		if nonThmCallsTheorem || thmCallsOtherTheorem[name] || !hasBody || thmCount[name] != 1 {
			theoremKeys[name] = proofCacheKey{digest: pkgHash, name: name}
			continue
		}
		h := sha256.Sum256([]byte(nonThmHash + "\x00" + name + "\x00" + body))
		theoremKeys[name] = proofCacheKey{digest: hex.EncodeToString(h[:]), name: name}
	}
	return packageDigestInfo{
		packageHash: pkgHash,
		theoremKeys: theoremKeys,
	}
}

func textMentionsAnyOther(text, self string, names map[string]bool) bool {
	if len(names) == 0 {
		return false
	}
	for _, tok := range tokensOf(text) {
		if tok.TokenKind == token.IDENT && tok.Literal != self && names[tok.Literal] {
			return true
		}
	}
	return false
}

func readRegularFile(path string) ([]byte, bool) {
	data, err := safeReadSourceFile(path)
	if err != nil {
		return nil, false
	}
	return data, true
}
