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
	CodeTopLevelStatement  = "OAK-P1007" // a statement at the top level of a source file, which holds imports and declarations
	CodeNestingLimit       = "OAK-P1008" // nesting deeper than the parser's limit, or a row longer than its limit on that (limits.go); the parser stops there

	// OAK-P1009 is retired and was never printed: it was held for the
	// limit on the number of syntax errors, which is a note on the last
	// error (docs/spec/15-diagnostics.md section 2.1 holds its row).
	CodeExpectedType        = "OAK-P1010" // a type is required and none begins here
	CodeReturnRule          = "OAK-P1011" // a return that the rules of early return refuse (docs/spec/10-syntax.md section 2e)
	CodeConditionalThirdArm = "OAK-P1012" // a `|` after the two arms of a Bool conditional (docs/spec/10-syntax.md section 3b)
	CodeTheoremForm         = "OAK-P1013" // a theorem or protocol invariant written with a result type or without a body (docs/spec/125-verification.md sections 2 and 2a)
)

// addCodedErrorAtToken records an error with a stable code at a token.
func (p *Parser) addCodedErrorAtToken(tok *token.Token, code, message string) {
	p.report(diagnostic.NewDiagnosticFromTokenWithCode(p.anchor(tok), "parser", code, message))
}

// anchor returns the token a diagnostic about tok is reported at: tok, or
// the end of the input when tok carries no position. The parser reads one
// token beyond the one it stands on, and a token source may answer past its
// end with an end-of-input that carries no position. "expected ')', received
// EOF" at the end of a file would then name line 0. The parser owns the
// position of every syntax error (docs/spec/15-diagnostics.md section 10),
// so each one names a place in the input.
func (p *Parser) anchor(tok *token.Token) *token.Token {
	if tok.Line == 0 && p.endOfInput.Line > 0 {
		return &p.endOfInput
	}
	return tok
}

// describeToken names a token for a message: its text in quotes, or the end
// of the input. A token without text is named by its kind, as describeKind
// spells it.
func describeToken(tok token.Token) string {
	if tok.TokenKind == token.EOF {
		return "end of input"
	}
	if tok.Literal == "" {
		return describeKind(tok.TokenKind)
	}
	return fmt.Sprintf("'%s'", tok.Literal)
}

// describeKind names a kind of token for a message as the source spells
// it: a punctuation mark or a keyword in quotes, and a kind without one
// spelling by what it is. A message never prints the name the compiler
// gives a kind (`INT`, `IDENTITY`, `EOF`): "expected next token to be
// 'INT', received INT" names nothing a program contains
// (docs/spec/15-diagnostics.md section 4).
func describeKind(kind token.TokenKind) string {
	switch kind {
	case token.IDENT:
		return "an identifier"
	case token.INT:
		return "an integer literal"
	case token.FLOAT:
		return "a floating-point literal"
	case token.STRING:
		return "a string literal"
	case token.EOF:
		return "end of input"
	case token.ILLEGAL:
		return "a malformed token"
	case token.TRIVIA:
		return "white space"
	case token.COMMENT:
		return "a comment"
	}
	return "'" + kind.String() + "'"
}
