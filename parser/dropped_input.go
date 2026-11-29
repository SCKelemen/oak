package parser

import (
	"fmt"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/token"
)

// Source text is never dropped (docs/spec/15-diagnostics.md section 10). A
// statement or an expression the parser cannot finish is a syntax error at
// the token where it stopped. It is never an absent node: the tree without
// it is a different program, and that program would build.
//
// Each production reports its own failure where it happens: a required
// expression goes through parseRequiredExpression, which answers a token
// that begins none (`return ,`) with OAK-P1002 at that token. requireStatement
// is the guard behind the productions: the two statement lists, a block's and
// the program's, hand it every statement that came back nil.

// diagnosticMark is the number of diagnostics recorded so far; errorSince
// tells from it whether a production that failed said why. The mark is a
// length, so a statement list takes one per statement for nothing, where
// counting DiagnosticCollector.Errors would rebuild the error list each time.
func (p *Parser) diagnosticMark() int {
	return len(p.diagnostics.Diagnostics())
}

// errorSince reports whether an error has been recorded since mark.
func (p *Parser) errorSince(mark int) bool {
	for _, d := range p.diagnostics.Diagnostics()[mark:] {
		if d.Severity == diagnostic.SeverityError {
			return true
		}
	}
	return false
}

// requireStatement is called for a statement that began at start and parsed
// to nothing. A `;` is the empty statement, the one case the grammar has
// (docs/spec/10-syntax.md section 5), and a production that recorded an
// error since mark has said what is wrong. Anything else is a production
// that gave up in silence: the token it stopped at is reported as one the
// grammar cannot continue with (OAK-P1001), so the mistake is a diagnostic
// and not a statement missing from the tree.
func (p *Parser) requireStatement(start token.Token, mark int) {
	if start.TokenKind == token.SEMI || p.errorSince(mark) {
		return
	}
	p.addCodedErrorAtToken(&p.currentToken, CodeUnexpectedToken, fmt.Sprintf("unexpected %s: the statement that begins on line %d cannot continue here", describeToken(p.currentToken), start.Line))
}
