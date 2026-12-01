package parser

import (
	"fmt"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/source"
	"github.com/SCKelemen/oak/token"
)

// The parser's limits (docs/spec/10-syntax.md section 15). The parser
// descends by recursion, and so does every pass that reads its tree, so a
// file may ask for more stack than a process has: two megabytes of `[`
// ended the compiler and the language server with a Go stack overflow,
// which no program recovers from. Two numbers bound what one file can ask
// for. Neither is a rule of the language.

// MaxNestingDepth is the deepest nesting the parser accepts: the number of
// statements, expressions, types and patterns that hold one another at any
// place of a file. Past it the parser reports OAK-P1008 once, at the token
// that passes it, and stops.
//
// What counts is the depth of the tree, however it is built. A production
// that can hold itself counts one level when it is entered (descend). An
// operator applied to what stands on its left puts that operand one level
// down without any recursion, `a + b + c` being `(a + b) + c`, so each
// operator, call, index, field access and `?` after an expression counts
// one level as well (deepen). An early return nests the statements after
// it into the branch that did not return when the function is complete
// (parser/return.go), so the tree of a function with early returns is
// measured after that (maxTreeDepth).
const MaxNestingDepth = 1000

// MaxSyntaxErrors is the number of syntax errors the parser reports for
// one file. The error that reaches it carries a note that says so, and the
// parser stops: what the parser recovers after twenty mistakes is not what
// the programmer wrote, and a file of nothing but errors used to be told
// about every one of them (100,000 diagnostics for 400 KB of `try`).
const MaxSyntaxErrors = 20

// treeLevels is the number of nodes that one level of nesting puts on a
// path of the tree, at most: a conditional whose branch is a block holds
// its statements four nodes down (the match, the arm, the block expression
// and the block). So the tree of a file is at most treeLevels times
// MaxNestingDepth nodes deep, which is the bound every later pass may
// rely on; limits_test.go holds the parser to it.
const treeLevels = 4

// descend opens one level of nesting around the production that is about
// to be parsed and returns what ascend needs to close it. It reports false,
// with the diagnostic recorded, when the level would be one too many.
//
// depth is the number of open levels. reach is the deepest level of the
// tree built so far under the level that is open: a level starts with a
// reach of its own depth, and hands the deepest reach of what it held to
// the level around it when it closes.
func (p *Parser) descend() (outer int, ok bool) {
	if p.depth >= p.maxDepth {
		p.nestedTooDeep(&p.currentToken)
		return 0, false
	}
	outer = p.reach
	p.depth++
	p.reach = p.depth
	return outer, true
}

// ascend closes the level descend opened.
func (p *Parser) ascend(outer int) {
	p.depth--
	if outer > p.reach {
		p.reach = outer
	}
}

// deepen records that a node is about to be built above everything the open
// level has built so far, which moves all of it one level down: the left
// operand of an operator, the callee of a call, the scrutinee of a `?`.
// This is how a chain reaches any depth without recursion. at is the token
// that asks for the node. It reports false, with the diagnostic recorded,
// when the tree would be one level too deep.
func (p *Parser) deepen(at *token.Token) bool {
	if p.reach >= p.maxDepth {
		p.nestedTooDeep(at)
		return false
	}
	p.reach++
	return true
}

// nestedTooDeep reports the nesting limit at the token that passes it and
// stops the parser.
func (p *Parser) nestedTooDeep(at *token.Token) {
	p.addCodedErrorAtToken(at, CodeNestingLimit, fmt.Sprintf("nesting is deeper than %d levels here, the limit of the parser, which reads no further (docs/spec/10-syntax.md section 15)", p.maxDepth))
	p.stop()
}

// report records a diagnostic of the parser. Every one goes through here,
// so the count of errors is a number (the productions ask after each
// statement, operand and list item whether an error was recorded, which
// was a copy of the error list each time) and the limit on them is held in
// one place. A parser that has stopped records nothing.
func (p *Parser) report(d *diagnostic.Diagnostic) {
	if p.stopped {
		return
	}
	p.diagnostics.AddDiagnostic(d)
	if d.Severity != diagnostic.SeverityError {
		return
	}
	p.errorCount++
	if p.errorCount >= p.maxErrors {
		d.AddNote(fmt.Sprintf("%d syntax errors is the limit for one file: the parser stops here and reports nothing after it (docs/spec/10-syntax.md section 15)", p.maxErrors))
		p.stop()
	}
}

// stop ends the parse where it stands: the rest of the input reads as its
// end, so every production that is open returns as it does for a file that
// ends early, without descending again, and nothing more is reported. The
// tree holds what was complete.
func (p *Parser) stop() {
	if p.stopped {
		return
	}
	p.stopped = true
	end := p.currentToken
	end.TokenKind, end.Literal, end.Synthetic = token.EOF, "", true
	end.EndLine, end.EndColumn, end.ByteEnd = end.Line, end.Column, end.ByteStart
	p.source = endedSource{end: end, file: p.SourceFile()}
	p.currentToken, p.peekToken = end, end
}

// endedSource is the token source of a parser that has stopped: the end of
// the input at every offset. It keeps the identity of the file, which the
// tools ask the parser for after the parse.
type endedSource struct {
	end  token.Token
	file *source.File
}

func (s endedSource) NextToken() token.Token   { return s.end }
func (s endedSource) Peek(int) token.Token     { return s.end }
func (s endedSource) SourceFile() *source.File { return s.file }
