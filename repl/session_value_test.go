package repl

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

// The binding a session wraps an expression in is the compilation's
// (compiler.WithSessionValue), under a spelling no input can hold. The
// text of the wrapper spells a name, `oak_repl_value`, and a session that
// had declared that name itself could evaluate nothing afterwards: every
// expression was refused for a second declaration the session never
// wrote, "variable oak_repl_value already declared" (library request
// D83).
func TestASessionMayDeclareTheNameOfTheWrappersText(t *testing.T) {
	session := NewSession(t.TempDir())
	printed(t, session, sessionValueText+": u32 = 5", "other: u32 = 2")
	for _, tc := range []struct{ expression, want string }{
		{sessionValueText + " + 1", "6"},
		{"other + " + sessionValueText, "7"},
		{"other", "2"},
		{sessionValueText, "5"},
	} {
		if got := printed(t, session, tc.expression); got != tc.want {
			t.Errorf("%s prints %s, want %s", tc.expression, got, tc.want)
		}
	}
	typ, err := session.TypeOf(sessionValueText)
	if err != nil || typ == nil || typ.String() != "u32" {
		t.Errorf("the type of %s is %v (%v), want u32", sessionValueText, typ, err)
	}
	// The session's own source never holds the wrapper, and what the
	// compilation declares for it is no name of the text.
	if strings.Contains(session.Source(), ":=") {
		t.Errorf("the session's source holds a wrapper:\n%s", session.Source())
	}
	if name := compiler.SessionValueName(); name == sessionValueText || name[0] < '0' || name[0] > '9' {
		t.Errorf("the compilation declares the session's value as %q, a name an input can spell", name)
	}
}

// A session without that declaration evaluates as it did, and a name the
// session never declared is still unknown to it: the wrapper's text is no
// declaration a later input can read.
func TestTheWrappersNameIsNoDeclarationOfTheSession(t *testing.T) {
	session := NewSession(t.TempDir())
	if got := printed(t, session, "40 + 2"); got != "42" {
		t.Errorf("40 + 2 prints %s, want 42", got)
	}
	for _, name := range []string{sessionValueText, compiler.SessionValueName()} {
		if _, err := session.Submit(name); err == nil {
			t.Errorf("%s evaluates in a session that never declared it", name)
		}
	}
}
