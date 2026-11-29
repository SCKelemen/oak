package parser

import (
	"fmt"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/token"
)

// The core syntax errors (docs/spec/15-diagnostics.md section 2, "Core
// syntax codes"). Each identifies one condition wherever the grammar meets
// it; the message names the construct.
const (
	CodeUnexpectedToken    = "OAK-P1001" // the grammar requires a different token next
	CodeExpectedExpression = "OAK-P1002" // an expression is required and none begins here
	CodeStrayToken         = "OAK-P1003" // a token that cannot begin a statement, such as one closing brace too many
	CodeUnclosedBlock      = "OAK-P1004" // a block is still open at the end of the input
	CodeMalformedToken     = "OAK-P1005" // the scanner could not form a token: an unclosed string, an illegal character
	CodeMalformedNumber    = "OAK-P1006" // a numeric literal does not parse or is out of range
)

// addCodedErrorAtToken records an error with a stable code at a token.
func (p *Parser) addCodedErrorAtToken(tok *token.Token, code, message string) {
	p.diagnostics.AddDiagnostic(diagnostic.NewDiagnosticFromTokenWithCode(p.anchor(tok), "parser", code, message))
}

// anchor returns the token a diagnostic about tok is reported at: tok, or
// the end of the input when tok carries no position. The parser reads one
// token beyond the one it stands on, and a token source may answer past its
// end with an end-of-input that has no position (layout.Normalizer does), so
// "expected ')', received EOF" at the end of a file would name line 0. The
// parser owns the position of every syntax error
// (docs/spec/15-diagnostics.md section 10), so none is reported nowhere.
func (p *Parser) anchor(tok *token.Token) *token.Token {
	if tok.Line == 0 && p.endOfInput.Line > 0 {
		return &p.endOfInput
	}
	return tok
}

// describeToken names a token for a message: its text in quotes, or the end
// of the input.
func describeToken(tok token.Token) string {
	if tok.TokenKind == token.EOF {
		return "end of input"
	}
	if tok.Literal == "" {
		return tok.TokenKind.String()
	}
	return fmt.Sprintf("'%s'", tok.Literal)
}
