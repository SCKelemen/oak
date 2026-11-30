package server

import (
	"errors"
	"regexp"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// An analysis that fails without a diagnostic of its own (a dependency the
// server cannot load) is published under a code of the registry: the
// fallback of the compiler family (docs/spec/15-diagnostics.md section
// 2.1). It was sent as `OAK-LSP`, which is not a code, so nothing that
// reads a code as a family letter and four digits could place it.
func TestFailureWithoutDiagnosticsCarriesACode(t *testing.T) {
	d := failureDiagnostic("main.oak", errors.New("the dependency cannot be read"))
	if !regexp.MustCompile(`^OAK-[A-Z][0-9]{4}$`).MatchString(d.Code) {
		t.Errorf("%q is not a code", d.Code)
	}
	if d.Code != string(diagnostic.CodeCompilerGeneric) || d.Severity != diagnostic.SeverityError || d.File != "main.oak" || d.Message != "the dependency cannot be read" {
		t.Errorf("want the error %s in main.oak with the failure as its message, got %s %s in %q: %q", diagnostic.CodeCompilerGeneric, d.Severity, d.Code, d.File, d.Message)
	}
}
