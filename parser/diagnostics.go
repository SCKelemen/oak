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
	p.diagnostics.AddDiagnostic(diagnostic.NewDiagnosticFromTokenWithCode(tok, "parser", code, message))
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
