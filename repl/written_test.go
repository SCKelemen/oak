package repl

import (
	"strings"
	"testing"
)

// A session prints the type of a binding and of an expression. A type the
// session declares under a name the language means stands in the checked
// program under an internal spelling (ast.GivenUpName), and the session
// printed that spelling, `: 0own_len`, where it printed `: len`
// (writtenName).
func TestASessionNamesATypeAsTheProgramWroteIt(t *testing.T) {
	session := NewSession(t.TempDir())
	printed(t, session, "len: type = struct { v: u32 }", "u8: type = u16 where value < 300")
	for _, tc := range []struct{ line, typ string }{
		{"p := len { v: 41 }", "len"},
		{"p.v + 1", "u32"},
		{"x := u8(257)", "u8"},
	} {
		outcome, err := session.Submit(tc.line)
		if err != nil {
			t.Fatalf("%s: %v", tc.line, err)
		}
		if outcome.Type == nil {
			t.Fatalf("%s has no type", tc.line)
		}
		if raw := outcome.Type.String(); tc.typ != "u32" && !strings.Contains(raw, "0own_") {
			t.Errorf("%s: the checker's own spelling %q holds no internal spelling: the row shows nothing", tc.line, raw)
		}
		if got := writtenName(outcome.Type.String()); got != tc.typ {
			t.Errorf("%s: the session prints the type %q, want %q", tc.line, got, tc.typ)
		}
	}
}
