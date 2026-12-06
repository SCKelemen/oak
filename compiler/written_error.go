package compiler

import (
	"errors"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// A stage may fail with a plain error that no diagnostic carries: a
// refusal of the codecs, of the Wasm lane, of a derivation. The command
// prints such a text as it stands, and it named a declaration by the
// spelling the compiler holds it under: `codec: 0own_len is not a closed
// record`, `wasm: run: expression type 0own_u8 is outside the scalar OptIR
// subset`. A diagnostic spells its own text when it is made
// (diagnostic.newDiagnostic); the places that make a plain error are many,
// and each of the two above was found by someone running a lane.
//
// Stage.Get and Stage.Err are the boundary every command reads. There the
// text of a plain error names a declaration the compiler holds under a
// spelling of its own as the program wrote it (ast.BuiltinShadowName,
// ast.GivenUpName, ast.InstanceName, ast.LocalTemplateName). The error is
// kept and unwrapped, so a caller that asks what kind of error it holds
// (errors.Is, errors.As) is answered as before. A DiagnosticError is left
// as it is: its diagnostics are rendered by the command that reads them,
// each in its own words.

// writtenError is an error of a stage said with the names the program
// wrote.
type writtenError struct {
	err  error
	text string
}

func (e *writtenError) Error() string { return e.text }
func (e *writtenError) Unwrap() error { return e.err }

// asWritten is what a stage's error says at the boundary.
func asWritten(err error) error {
	if err == nil {
		return nil
	}
	var diagnosed *DiagnosticError
	if errors.As(err, &diagnosed) {
		return err
	}
	text := err.Error()
	if written := writtenText(text); written != text {
		return &writtenError{err: err, text: written}
	}
	return err
}

// writtenText is text with every name that carries a spelling of the
// compiler's own written as the program wrote it.
//
// Such a spelling begins with a digit, which no identifier of a program
// does, so a word that begins with one is the compiler's name for a
// declaration, or it is no name at all: a part of a path or of a file's
// name, which is left as it is (after a separator, before one, or before
// `.oak`), and a string of the program that an error quotes, which is
// left unless the word is the whole of the quotation, as a quoted name
// is. The spelling a declaration of the root takes for a name the
// language means is taken away only before such a name (`0own_u8`,
// `0own_len`); the others stand before a name of the program's choosing
// and are taken away before any.
func writtenText(text string) string {
	var out strings.Builder
	changed, quoted := false, false
	for at := 0; at < len(text); {
		if !wordByte(text[at]) {
			if text[at] == '"' && (at == 0 || text[at-1] != '\\') {
				quoted = !quoted
			}
			out.WriteByte(text[at])
			at++
			continue
		}
		end := at
		for end < len(text) && wordByte(text[end]) {
			end++
		}
		word := text[at:end]
		if written := ast.SourceSpelling(word); written != word && isAName(text, at, end, quoted) {
			if name, givenUp := ast.GivenUp(word); !givenUp || typechecker.BuiltinType(name) || typechecker.CallBuiltinName(name) || typechecker.LayoutQueryName(name) {
				word, changed = written, true
			}
		}
		out.WriteString(word)
		at = end
	}
	if !changed {
		return text
	}
	return out.String()
}

func wordByte(c byte) bool {
	return c == '_' || (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c >= 0x80
}

// isAName reports whether the word of text between start and end stands
// where a name does: not in a path, and inside a quotation only as the
// whole of it.
func isAName(text string, start, end int, quoted bool) bool {
	if start > 0 && (text[start-1] == '/' || text[start-1] == '\\') {
		return false
	}
	rest := text[end:]
	if strings.HasPrefix(rest, "/") || strings.HasPrefix(rest, "\\") || strings.HasPrefix(rest, ".oak") {
		return false
	}
	if quoted {
		return start > 0 && text[start-1] == '"' && strings.HasPrefix(rest, "\"")
	}
	return true
}
