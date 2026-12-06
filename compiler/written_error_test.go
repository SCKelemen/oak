package compiler

import (
	"errors"
	"fmt"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
)

// TestAStagesPlainErrorIsSaidAsTheProgramWroteIt holds the boundary of a
// stage (Stage.Get, Stage.Err): a plain error names a declaration the
// compiler holds under a spelling of its own as the program wrote it; a
// text that only looks like such a name is said as it is; the error is
// the one the stage failed with to errors.Is and errors.As; and a
// DiagnosticError passes untouched.
func TestAStagesPlainErrorIsSaidAsTheProgramWroteIt(t *testing.T) {
	same := ""
	for _, row := range []struct{ text, want string }{
		// The spelling a type or a value of the root takes for a name the
		// language means.
		{"codec: 0own_len is not a closed record", "codec: len is not a closed record"},
		{"wasm: run: expression type 0own_u8 is outside the scalar OptIR subset", "wasm: run: expression type u8 is outside the scalar OptIR subset"},
		{"wasm: global 0own_i16 needs load-time initialization (OAK-T0501)", "wasm: global i16 needs load-time initialization (OAK-T0501)"},
		{"derive.equal: 0own_u8[u16] is not a declared record or ADT", "derive.equal: u8[u16] is not a declared record or ADT"},
		// A function under a builtin's name, an instance of a generic
		// function, a generic function declared in a body.
		{"wasm: 0fn_len requires concrete, non-extern, non-dispatched functions", "wasm: len requires concrete, non-extern, non-dispatched functions"},
		{`wasm: unknown function export "0fn_assert"`, `wasm: unknown function export "assert"`},
		{"wasm: 0spec_same_u32: return type string is outside the scalar OptIR subset", "wasm: same_u32: return type string is outside the scalar OptIR subset"},
		{"wasm: 0in3_pick requires concrete, non-extern, non-dispatched functions", "wasm: pick requires concrete, non-extern, non-dispatched functions"},
		// What only looks like one: a path, a file's name, a string of the
		// program, a word that holds the letters inside it, and the
		// spelling before a name the language does not mean.
		{"open /tmp/0own_len/main.oak: no such file or directory", same},
		{"0own_len/main.oak:3:1: unexpected token", same},
		{"read 0fn_notes.oak: permission denied", same},
		{`C:\\work\\0own_u8\\main.oak: not found`, same},
		{`wasm: global held is placed in section ".0fn_data"; the profile has no linker sections`, same},
		{`the literal "say 0own_u8 twice" is too long`, same},
		{"x0own_u8 and a_0fn_len are names of the program", same},
		{"0own_mine is no name the language means", same},
	} {
		want := row.want
		if want == same {
			want = row.text
		}
		failed := errors.New(row.text)
		_, got := Failure[int](failed).Get()
		if got == nil || got.Error() != want {
			t.Errorf("Get says %q of %q, want %q", got, row.text, want)
		}
		if got := Failure[int](failed).Err(); got == nil || got.Error() != want {
			t.Errorf("Err says %q of %q, want %q", got, row.text, want)
		}
		if !errors.Is(got, failed) {
			t.Errorf("the error of %q is no longer the one the stage failed with", row.text)
		}
		if want == row.text && got != failed {
			t.Errorf("an error whose text names nothing is another error after the boundary: %q", row.text)
		}
	}

	// A typed error is found as before, with the text it was made with.
	typed := &optIRUnsupported{reason: "expression type 0own_u8 is outside the scalar OptIR subset"}
	_, got := Failure[int](fmt.Errorf("wasm: %s: %w", "run", typed)).Get()
	var unsupported *optIRUnsupported
	if !errors.As(got, &unsupported) || unsupported != typed {
		t.Errorf("errors.As does not find the typed error behind %q", got)
	}
	if want := "wasm: run: expression type u8 is outside the scalar OptIR subset"; got.Error() != want {
		t.Errorf("the wrapped error says %q, want %q", got, want)
	}

	// A DiagnosticError is the same error, byte for byte: its diagnostics
	// say their own words.
	refused := &DiagnosticError{Phase: "typecheck", Diagnostics: []*diagnostic.Diagnostic{
		{Range: lsp.Range{}, Message: "a diagnostic made by hand that holds 0own_u8", Source: "compiler"},
	}}
	before := refused.Error()
	_, got = Failure[int](refused).Get()
	if got != error(refused) || got.Error() != before {
		t.Errorf("a DiagnosticError is another error after the boundary: %q, was %q", got, before)
	}
	if _, got := Failure[int](fmt.Errorf("stage: %w", refused)).Get(); got.Error() != "stage: "+before {
		t.Errorf("a wrapped DiagnosticError says %q, was %q", got, "stage: "+before)
	}

	// A stage that did not fail has no error.
	if _, err := Value(1).Get(); err != nil {
		t.Errorf("a stage that did not fail has the error %v", err)
	}
	if err := Value(1).Err(); err != nil {
		t.Errorf("a stage that did not fail has the error %v", err)
	}
}
