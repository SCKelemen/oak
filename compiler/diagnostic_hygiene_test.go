package compiler

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A property every error has, whatever it reports, checked over the
// diagnostic corpus (testdata/diagnostics): it names a place in the source
// (docs/spec/15-diagnostics.md section 10).

// corpusRejections compiles every case of the diagnostic corpus, as
// TestDiagnosticCorpus does, and returns the diagnostics each was rejected
// with, by file name.
func corpusRejections(t *testing.T) map[string][]*diagnostic.Diagnostic {
	t.Helper()
	root := filepath.Join("testdata", "diagnostics")
	entries, err := os.ReadDir(root)
	if err != nil {
		t.Fatal(err)
	}
	rejections := map[string][]*diagnostic.Diagnostic{}
	for _, entry := range entries {
		name := entry.Name()
		match := diagnosticCorpusName.FindStringSubmatch(name)
		if entry.IsDir() || match == nil {
			continue
		}
		source, err := os.ReadFile(filepath.Join(root, name))
		if err != nil {
			t.Fatal(err)
		}
		comp := New().WithSource(filepath.ToSlash(filepath.Join("testdata", "diagnostics", name)), string(source)).WithPackageName("diagnostic")
		if match[diagnosticCorpusName.SubexpIndex("strict")] != "" {
			comp = comp.WithProfile("strict")
		}
		_, err = comp.EmitC().Get()
		var rejected *DiagnosticError
		if !errors.As(err, &rejected) {
			// TestDiagnosticCorpus reports a case that is not rejected
			// with diagnostics.
			continue
		}
		rejections[name] = rejected.Diagnostics
	}
	if len(rejections) == 0 {
		t.Fatal("no case of the diagnostic corpus was rejected with diagnostics")
	}
	return rejections
}

// positionlessErrors are the errors that name no line and column, each with
// the reason. Every other error is about something the source says, and
// says where.
var positionlessErrors = map[string]string{
	CodeEntryPointMissing: "the root package declares no main: there is no declaration to point at, and the diagnostic names the file",
}

// TestDiagnosticCorpusErrorsNameAPlace fails on an error without a
// position. The re-run of the review found two: OAK-E0105 for a field
// assignment, whose statement the position projection had no case for, and
// any error at the first token of a file, because line 1, column 1 was
// read as "no position".
func TestDiagnosticCorpusErrorsNameAPlace(t *testing.T) {
	for code, reason := range positionlessErrors {
		if reason == "" {
			t.Errorf("%s is listed as an error without a position, with no reason", code)
		}
	}
	checked := 0
	for name, diagnostics := range corpusRejections(t) {
		for _, d := range diagnostics {
			if d == nil || d.Severity != diagnostic.SeverityError {
				continue
			}
			checked++
			if !d.HasPosition() {
				if positionlessErrors[d.Code] == "" {
					t.Errorf("%s: %s names no place in the source: %s", name, d.Code, d.PlainText())
				}
				continue
			}
			line, column := d.Range.Start.Line+1, d.Range.Start.Character+1
			if line < 1 || column < 1 {
				t.Errorf("%s: %s is at line %d, column %d, which no source has: %s", name, d.Code, line, column, d.PlainText())
			}
			// The position is printed: at line 1, column 1 it was not.
			if at := fmt.Sprintf("]: %d:%d: ", line, column); d.File == "" && !strings.Contains(d.PlainText(), at) {
				t.Errorf("%s: %s is at %d:%d and is printed without it: %s", name, d.Code, line, column, d.PlainText())
			}
		}
	}
	if checked == 0 {
		t.Fatal("the diagnostic corpus produced no error")
	}
}
