package typechecker

import (
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// The field of `offset_of[T](field)` is read off the query where the
// callee stands before one bracket and the one argument is a bare name
// (resolveLayoutBuiltin). OffsetOfField is that reading for the passes
// that rewrite identifiers before the checker runs, which must leave a
// field's label as it is written (compiler/unscoped_names.go).
func TestOffsetOfFieldIsReadAsTheCheckerReadsTheQuery(t *testing.T) {
	for _, row := range []struct {
		call, field string
	}{
		{"offset_of[Rec](count)", "count"},
		{"offset_of[Box[u8]](held)", "held"},
		// Two brackets: an element of a value that has elements, called.
		{"offset_of[0][0](count)", ""},
		// No bracket: a plain call of the name.
		{"offset_of(count)", ""},
		// A query the checker refuses, with no field to name.
		{"offset_of[Rec](a.b)", ""},
		{"offset_of[Rec](count, other)", ""},
		{"offset_of[Rec]()", ""},
		// Another callee, and a member after a dot.
		{"size_of[Rec](count)", ""},
		{"lib.offset_of[Rec](count)", ""},
	} {
		program := parseProgram("x := " + row.call + "\n")
		if len(program.Statements) != 1 {
			t.Fatalf("%s: parsed %d statements", row.call, len(program.Statements))
		}
		declared, isDeclaration := program.Statements[0].(*ast.VariableDeclaration)
		if !isDeclaration {
			t.Fatalf("%s: parsed as %T", row.call, program.Statements[0])
		}
		call, isCall := declared.Value.(*ast.InvocationExpression)
		if !isCall {
			t.Fatalf("%s: parsed as %T", row.call, declared.Value)
		}
		callee, field := OffsetOfField(call)
		got := ""
		if field != nil {
			got = field.Value
			if callee == nil || callee.Value != "offset_of" {
				t.Errorf("%s: the field %s has no callee offset_of", row.call, got)
			}
		} else if callee != nil {
			t.Errorf("%s: a callee and no field", row.call)
		}
		if got != row.field {
			t.Errorf("%s: field %q, want %q", row.call, got, row.field)
		}
	}
}
