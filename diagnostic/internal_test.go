package diagnostic

import "testing"

// An internal error is a well-formed diagnostic of the internal category
// without a position, and renders as one line
// (docs/spec/15-diagnostics.md §13.1).
func TestNewInternal(t *testing.T) {
	d := NewInternal(CodeInternalPanic, "internal compiler error in parsing: index out of range")
	if err := d.Validate(); err != nil {
		t.Fatal(err)
	}
	if d.Category != CategoryInternal || d.Severity != SeverityError || d.Code != "OAK-I0001" || d.File != "" {
		t.Errorf("diagnostic = %+v", d)
	}
	if got, want := d.PlainText(), "error[OAK-I0001]: internal compiler error in parsing: index out of range"; got != want {
		t.Errorf("PlainText() = %q, want %q", got, want)
	}
}
