package server

// The language server's internal-error boundary
// (docs/spec/15-diagnostics.md §13.1). A compiler panic ends neither the
// session nor the diagnostics of the package it happened in: the analysis
// of a package reports it as an OAK-I0001 diagnostic, a request is answered
// with a JSON-RPC internal error, and the next message is served.

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/ice"
)

// jsonRPCInternalError is the JSON-RPC 2.0 error code "Internal error"
// (https://www.jsonrpc.org/specification#error_object).
const jsonRPCInternalError = -32603

// internalError is a compiler panic the server recovered, as the error of
// the analysis or the request it ended.
type internalError struct {
	report *ice.Report
}

func (e *internalError) Error() string { return e.report.Summary(ice.Version()) }

// diagnostic is the error as the OAK-I0001 diagnostic a command would
// print, placed in file.
func (e *internalError) diagnostic(file string) *diagnostic.Diagnostic {
	d := diagnostic.NewInternal(diagnostic.CodeInternalPanic, e.Error())
	d.File = file
	return d
}

// recovered turns the value a deferred function has just recovered into
// the server's error, back in the phase the boundary started in, and
// writes the line a command would print (and the Go stack, when
// OAK_BACKTRACE asks for it) to the log.
func (s *Server) recovered(value any, outer ice.Phase) *internalError {
	failure := &internalError{ice.Recovered(value)}
	ice.Resume(outer)
	fmt.Fprintln(s.log, failure.diagnostic("").PlainText())
	failure.report.WriteBacktrace(s.log)
	return failure
}

// handle is dispatch behind the boundary. A message whose handling panics
// does not end the session: a request is answered with an internal error,
// a notification with nothing.
func (s *Server) handle(id json.RawMessage, method string, params json.RawMessage) (exit bool) {
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			s.replyError(id, jsonRPCInternalError, s.recovered(value, outer).Error())
			exit = false
		}
	}()
	ice.Enter(ice.Driver)
	exit = s.dispatch(id, method, params)
	ice.Resume(outer)
	return exit
}

// checkPackage compiles the package at dir with the open documents
// overlaid. A panic in the compiler is the error of the analysis, so the
// package's documents still get diagnostics: the internal error itself.
// When dir holds any `*_test.oak` file (on disk or in the overlay), test
// files are included so test code gets diagnostics, hover, and completion.
func (s *Server) checkPackage(dir string, overlay map[string]string) (model *compiler.SemanticModel, err error) {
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
	return comp.SemanticModel().Get()
}

// checkSingleFile compiles one source file on its own, matching `oak vet <file>`
// (internal/pkgargs.Compilation), behind the same panic-recovery boundary as
// checkPackage. It is used as a fallback when a flat directory holds unrelated
// `.oak` files with disagreeing package clauses (such as `stdlib/` or `examples/`).
func (s *Server) checkSingleFile(path, text string, overlay map[string]string) (model *compiler.SemanticModel, err error) {
	outer := ice.Current()
	defer func() {
		if value := recover(); value != nil {
			model, err = nil, s.recovered(value, outer)
		}
	}()
	single := compiler.New().WithSource(path, text)
	if singleFileImportsPackages(single) {
		return compiler.New().WithSessionSources(filepath.Dir(path), map[string]string{
			path: text,
		}).WithOverlay(overlay).SemanticModel().Get()
	}
	return single.SemanticModel().Get()
}

// singleFileImportsPackages reports whether a single-file compilation imports
// anything beyond the bootstrap modules (std, testing). Mirrors
// internal/pkgargs.importsPackages so the server and CLI agree on single files.
func singleFileImportsPackages(single compiler.Compilation) bool {
	tree, err := single.Parse().Get()
	if err != nil || tree == nil || tree.Root == nil {
		return false
	}
	for _, stmt := range tree.Root.Statements {
		imp, ok := stmt.(*ast.ImportStatement)
		if !ok {
			continue
		}
		if imp.Alias != nil || imp.Path == nil || (imp.Path.Value != "std" && imp.Path.Value != "testing") {
			return true
		}
	}
	return false
}

// dirHasTestFiles reports whether dir contains any `*_test.oak` file on disk
// or in the open-document overlay.
func dirHasTestFiles(dir string, overlay map[string]string) bool {
	for path := range overlay {
		if sameFilePath(filepath.Dir(path), dir) && strings.HasSuffix(filepath.Base(path), "_test.oak") {
			return true
		}
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		return false
	}
	for _, entry := range entries {
		name := entry.Name()
		if !entry.IsDir() && !strings.HasPrefix(name, ".") && strings.HasSuffix(name, "_test.oak") {
			return true
		}
	}
	return false
}

// failureDiagnostic is the diagnostic of an analysis that failed without
// diagnostics of its own, placed in an open document: an internal error as
// OAK-I0001, anything else (a manifest problem, an unreadable dependency)
// under the fallback of the compiler family: the failure is one of the
// build as a whole, and it has no code of its own. It was sent as
// `OAK-LSP`, which is not a code (docs/spec/15-diagnostics.md section 2.1).
func failureDiagnostic(file string, err error) *diagnostic.Diagnostic {
	var crashed *internalError
	if errors.As(err, &crashed) {
		return crashed.diagnostic(file)
	}
	return &diagnostic.Diagnostic{File: file, Severity: diagnostic.SeverityError, Code: string(diagnostic.CodeCompilerGeneric), Message: err.Error()}
}
