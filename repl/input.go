package repl

import (
	"bufio"
	"errors"
	"fmt"
	"io"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// A session reads its input a line at a time (docs/spec/115-tooling.md
// section 1, "The session"): from a terminal through the line editor
// (editor.go), from anything else through a pipeSource.

// errInterrupted is the interrupt key at a prompt: the input typed so far
// is dropped and the session asks again.
var errInterrupted = errors.New("interrupted")

// lineSource yields the lines of a session's input.
type lineSource interface {
	// readLine shows prompt and returns the next line without its
	// terminator. io.EOF is the end of the input.
	readLine(prompt string) (string, error)
}

// maxLineBytes bounds one line of a session's input. A line is read whole
// however long it is up to this bound; a longer one is one error and is
// skipped to its end, so a session reading a file without line breaks
// neither holds the file in memory nor answers each buffer of it.
const maxLineBytes = 1 << 20

// lineTooLongError is a line of more than maxLineBytes bytes.
type lineTooLongError struct {
	line int
}

func (e *lineTooLongError) Error() string {
	return fmt.Sprintf("input line %d is longer than %d bytes", e.line, maxLineBytes)
}

// pipeSource reads the lines of an input that is not a terminal: a pipe, a
// file, a here-document.
type pipeSource struct {
	reader *bufio.Reader
	out    io.Writer
	lines  int // the lines read so far
}

func newPipeSource(in io.Reader, out io.Writer) *pipeSource {
	return &pipeSource{reader: bufio.NewReaderSize(in, 64<<10), out: out}
}

func (s *pipeSource) readLine(prompt string) (string, error) {
	io.WriteString(s.out, prompt)
	var line []byte
	tooLong := false
	for {
		chunk, err := s.reader.ReadSlice('\n')
		switch {
		case len(line)+len(chunk) > maxLineBytes+len("\r\n"):
			// Beyond the bound whatever follows: the line is not kept.
			tooLong, line = true, nil
		case !tooLong:
			line = append(line, chunk...)
		}
		switch {
		case errors.Is(err, bufio.ErrBufferFull):
			continue
		case err == io.EOF && len(chunk) == 0 && len(line) == 0 && !tooLong:
			return "", io.EOF
		case err != nil && err != io.EOF:
			return "", err
		}
		// The line's terminator was read, or the input ended in a line
		// without one.
		s.lines++
		text := strings.TrimSuffix(strings.TrimSuffix(string(line), "\n"), "\r")
		if tooLong || len(text) > maxLineBytes {
			return "", &lineTooLongError{line: s.lines}
		}
		return text, nil
	}
}

// parseInput parses text as one input of a session: Oak source, or a
// directive. incomplete reports that the text is the beginning of an input
// and more lines can complete it: it does not parse, and everything wrong
// with it is at its end. A block is still open, a string is not closed, or
// the parser needed a token where the text stops. An error anywhere before
// the end is a mistake no later line can repair: the input is complete, it
// is reported once, and the next line starts a new input.
func parseInput(text string) (program *ast.Program, errs []*diagnostic.Diagnostic, incomplete bool) {
	p := parser.NewREPL(scanner.New(text))
	program = p.ParseProgram()
	for _, d := range p.Diagnostics() {
		if d.Severity == diagnostic.SeverityError {
			errs = append(errs, d)
		}
	}
	if len(errs) == 0 {
		return program, nil, false
	}
	end, open := endOfInput(text)
	if open {
		// The text stops inside a string or a comment. What the parser
		// makes of the rest follows from that.
		return program, errs, true
	}
	for _, d := range errs {
		if !atEndOfInput(d, end) {
			return program, errs, false
		}
	}
	return program, errs, true
}

// endOfInput is the token that ends text. open reports that the text stops
// inside a string literal or a block comment, either of which may run over
// lines.
func endOfInput(text string) (end token.Token, open bool) {
	tokens := scanner.New(text)
	for {
		tok := tokens.NextToken()
		switch tok.TokenKind {
		case token.EOF:
			return tok, open
		case token.ILLEGAL:
			open = open || strings.HasPrefix(tok.Literal, "unclosed string literal") || strings.HasPrefix(tok.Literal, "unterminated block comment")
		}
	}
}

// atEndOfInput reports whether d is an error of an input that stops too
// early: a block still open at the end (OAK-P1004, reported at its brace),
// or a token the parser needed where the input ends.
func atEndOfInput(d *diagnostic.Diagnostic, end token.Token) bool {
	if d.Code == parser.CodeUnclosedBlock {
		return true
	}
	return d.Range.Start.Line == end.Line-1 && d.Range.Start.Character == end.Column-1
}
