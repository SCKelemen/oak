package typechecker

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
)

// An analysis that gave up on coverage must not let a match through when
// pattern checking found nothing to explain it (review: adt-patterns-records
// F3). The checker reports the disagreement as its internal-error fallback.
func TestUnreliableMatchAnalysisFailsClosed(t *testing.T) {
	tc := setupTypeChecker("")
	tc.failClosedUnreliableMatch(MatchAnalysis{}, 0)

	got := tc.Diagnostics()
	if len(got) != 1 {
		t.Fatalf("got %d diagnostics, want the one internal error: %v", len(got), tc.Errors())
	}
	if d := got[0]; d.Code != string(diagnostic.CodeInternalGeneric) || d.Severity != diagnostic.SeverityError {
		t.Fatalf("diagnostic = %s[%s], want an error %s", d.Severity, d.Code, diagnostic.CodeInternalGeneric)
	}
}

// The error pattern checking already reported explains the unreliable
// analysis and stays the only diagnostic.
func TestUnreliableMatchAnalysisKeepsPatternDiagnostics(t *testing.T) {
	tc := setupTypeChecker("")
	reported := len(tc.Diagnostics())
	tc.addError(&ast.MatchExpression{}, "pattern is invalid")

	tc.failClosedUnreliableMatch(MatchAnalysis{}, reported)

	if got := tc.Diagnostics(); len(got) != 1 || got[0].Code != string(diagnostic.CodeTypeGeneric) {
		t.Fatalf("diagnostics = %v, want only the pattern error", tc.Errors())
	}
}

func TestReliableMatchAnalysisAddsNoDiagnostic(t *testing.T) {
	tc := setupTypeChecker("")
	tc.failClosedUnreliableMatch(MatchAnalysis{Reliable: true}, 0)
	if got := tc.Diagnostics(); len(got) != 0 {
		t.Fatalf("diagnostics = %v, want none", tc.Errors())
	}
}
