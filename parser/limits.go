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
// which no program recovers from. Four numbers bound what one file can
// ask for. None is a rule of the language.

// MaxNestingDepth is the deepest nesting the parser accepts: the number of
// statements, expressions, types and patterns that hold one another at any
// place of a file. Past it the parser reports OAK-P1008 once, at the token
// that passes it, and stops.
//
// What counts is what the source nests: a production that can hold itself
// counts one level when it is entered (descend), and the parser recurses
// once for each. What stands in a row is not nested, however deep a tree
// it makes, and no length of it is a level: the operators of a line, where
// `a + b + c` is `(a + b) + c`, and the statements after an early return,
// which the lowering puts into the branch that did not return (return.go).
// A row has the two limits below.
const MaxNestingDepth = 1024

// MaxOperatorChain is the number of operators that may follow one another.
// An operator applied to what stands on its left puts that operand one
// node down without any recursion in the parser, and so does a call, an
// index, a field access and a `?` after an expression: each is one node of
// a run (deepen), and a line of them, flat as it is written, is a tree as
// deep as the line is long. Every pass behind the parser descends that
// tree by recursion. Past the limit the parser reports OAK-P1008 once, at
// the operator that passes it, and stops.
//
// The number is set by the stack. An operator costs the deepest pass
// behind the parser between one and a half and three and a half kilobytes
// of stack, the most in the emitter of C, so a line as long as the limit
// takes 160 MiB of the 512 MiB a goroutine's stack can grow to in the
// checker, and between 300 and 340 MiB in that emitter.
const MaxOperatorChain = 100000

// MaxReturnChain is the number of guard clauses, `c ? { return e }`, that
// may stand one after another in a function. A return puts the statements
// after it into the branch that did not return when the returns of its
// function are lowered (docs/spec/10-syntax.md section 2e), five nodes
// down, returnLevels, so a run of guard clauses is a tree as deep as the
// run is long. The limit is counted in the nodes of that tree
// (return_depth.go): the statements after a return may stand returnLevels
// times MaxReturnChain nodes below the body of their function, which a run
// of MaxReturnChain guard clauses reaches, and a return that stands deeper
// inside its statement reaches sooner. Past it the parser reports
// OAK-P1008 once, at the statement that stands too deep, and stops.
//
// This number is set by the stack too: a guard clause costs the deepest
// pass about five kilobytes of it, a kilobyte for a node, so a run as long
// as the limit takes about 160 MiB.
const MaxReturnChain = 32768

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
// MaxNestingDepth nodes deep where nothing stands in a long row. A row
// makes it deeper, the operators of a line by one node each as the parser
// reads them and the returns of a function by returnLevels each as they
// are lowered, and no tree is more than returnLevels times MaxReturnChain
// nodes deeper for both (return_depth.go). That is the bound every later
// pass may rely on; limits_test.go holds the parser to it.
const treeLevels = 4

// returnLevels is the number of nodes a guard clause puts between the
// statements before it and the statements after it: its statement, the
// conditional, the arm that did not return, the block expression of that
// arm and its block.
const returnLevels = 5

// descend opens one level of nesting around the production that is about
// to be parsed and returns what ascend needs to close it. It reports false,
// with the diagnostic recorded, when the level would be one too many.
//
// depth is the number of open levels. run is the longest run of the tree
// built so far under the level that is open: the most nodes that operators
// and their like have put on one path of it. A level starts without a run,
// and hands the longest of what it held to the level around it when it
// closes. longestRun is the longest of the file.
func (p *Parser) descend() (outer int, ok bool) {
	if p.depth >= p.maxDepth {
		p.nestedTooDeep(&p.currentToken)
		return 0, false
	}
	outer = p.run
	p.depth++
	p.run = 0
	return outer, true
}

// ascend closes the level descend opened.
func (p *Parser) ascend(outer int) {
	p.depth--
	if outer > p.run {
		p.run = outer
	}
}

// deepen records that a node is about to be built above everything the open
// level has built so far, which moves all of it one node down: the left
// operand of an operator, the callee of a call, the scrutinee of a `?`.
// This is how a row of operators makes a tree of any depth without
// recursion. at is the token that asks for the node. It reports false,
// with the diagnostic recorded, when the run would be one node too long.
func (p *Parser) deepen(at *token.Token) bool {
	if p.run >= p.maxRun {
		p.runTooLong(at)
		return false
	}
	p.run++
	if p.run > p.longestRun {
		p.longestRun = p.run
	}
	return true
}

// nestedTooDeep reports the nesting limit at the token that passes it and
// stops the parser.
func (p *Parser) nestedTooDeep(at *token.Token) {
	p.addCodedErrorAtToken(at, CodeNestingLimit, fmt.Sprintf("nesting is deeper than %d levels here, the limit of the parser, which reads no further (docs/spec/10-syntax.md section 15)", p.maxDepth))
	p.stop()
}

// runTooLong reports the limit on a run at the token that passes it and
// stops the parser.
func (p *Parser) runTooLong(at *token.Token) {
	p.addCodedErrorAtToken(at, CodeNestingLimit, fmt.Sprintf("more than %d operators, calls and accesses follow one another here, the limit of the parser, which reads no further (docs/spec/10-syntax.md section 15)", p.maxRun))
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
// ends early, and nothing more is reported. The tree holds what was
// complete.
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
