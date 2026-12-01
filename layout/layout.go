// Package layout normalizes Oak's optional indentation-delimited statement bodies
// into the same brace-delimited token structure consumed by the parser.
//
// Layout is syntax sugar only. Synthetic tokens use the ordinary LBRACE/RBRACE
// kinds and are marked Token.Synthetic so later tooling can preserve source style.
package layout

import (
	"slices"

	"github.com/SCKelemen/oak/source"
	"github.com/SCKelemen/oak/token"
)

// Source is kept as a compatibility alias while token.Source becomes the shared
// compiler-wide token stream contract.
type Source = token.Source

// Normalizer presents a normalized token stream.
type Normalizer struct {
	tokens []token.Token
	index  int
	file   *source.File
	// steps is the number of tokens normalization stepped over, its loop
	// and its scans together: what scaling_test.go holds linear.
	steps int
}

// New consumes source once and constructs a deterministic normalized stream.
// The compiler-side allocation here is intentional: normalization is tooling,
// not target runtime code, and a materialized stream makes equivalence testing
// and diagnostics straightforward.
func New(src token.Source) *Normalizer {
	var file *source.File
	if located, ok := src.(token.LocatedSource); ok {
		file = located.SourceFile()
	}

	// Small files get an exact-sized stream. For longer files, sample
	// the observed bytes per token once to avoid repeatedly reallocating
	// the full token slice. Cap the estimate so a long final comment
	// or string cannot reserve space proportional to its byte length.
	var sample [64]token.Token
	for i := range sample {
		sample[i] = src.NextToken()
		if sample[i].TokenKind == token.EOF {
			tokens, steps := normalize(slices.Clone(sample[:i+1]))
			return &Normalizer{tokens: tokens, file: file, steps: steps}
		}
	}
	capacity := 2 * len(sample)
	if file != nil {
		bytesPerToken := max(1, sample[len(sample)-1].ByteEnd/len(sample))
		capacity = max(capacity, min(8192, len(file.Text)/bytesPerToken))
	}
	raw := make([]token.Token, len(sample), capacity)
	copy(raw, sample[:])
	size := 0
	if file != nil {
		size = len(file.Text)
	}
	for {
		tok := src.NextToken()
		if len(raw) == cap(raw) {
			raw = withRoom(raw, tok.ByteStart, size)
		}
		raw = append(raw, tok)
		if tok.TokenKind == token.EOF {
			break
		}
	}
	tokens, steps := normalize(raw)
	return &Normalizer{tokens: tokens, file: file, steps: steps}
}

// withRoom returns tokens, which is full, with room for more: for as many
// as the rest of the file holds if it goes on as it began, read being the
// bytes behind the tokens so far and size the bytes of the file. The room
// is never more than five times what has been read, so a file that ends in
// one long comment or string still reserves nothing for its bytes, and
// never less than a quarter more.
//
// The growth append gives a large slice copies it some five times over
// before a long file is read: six megabytes of parentheses, six million
// tokens, held 2.7 GB on the way to a stream of 580 MB.
func withRoom(tokens []token.Token, read, size int) []token.Token {
	held := len(tokens)
	room := 2 * held
	if read > 0 && size > read {
		rest := float64(held) * float64(size-read) / float64(read)
		if room = held + int(1.02*rest) + 64; room > 5*held {
			room = 4 * held
		}
	}
	grown := make([]token.Token, held, max(room, held+held/4+64))
	copy(grown, tokens)
	return grown
}

// NextToken implements token.Source.
func (n *Normalizer) NextToken() token.Token {
	if n.index >= len(n.tokens) {
		// Past the end, keep answering with the source's own EOF, as the
		// scanner does, so a diagnostic about a missing token (the parser
		// looks two tokens ahead) points at the end of the source rather
		// than at no position.
		if last := len(n.tokens) - 1; last >= 0 && n.tokens[last].TokenKind == token.EOF {
			return n.tokens[last]
		}
		return token.Token{TokenKind: token.EOF}
	}
	tok := n.tokens[n.index]
	n.index++
	return tok
}

// Peek exposes the normalized stream directly to parser lookahead.
// The positioned EOF terminates a lookahead into the remaining stream.
func (n *Normalizer) Peek(offset int) token.Token {
	if offset < 0 {
		return token.Token{TokenKind: token.ILLEGAL, Literal: "negative token lookahead"}
	}
	remaining := len(n.tokens) - n.index
	if remaining == 0 {
		// The same positioned EOF NextToken answers past the end.
		if last := len(n.tokens) - 1; last >= 0 && n.tokens[last].TokenKind == token.EOF {
			return n.tokens[last]
		}
		return token.Token{TokenKind: token.EOF}
	}
	if offset >= remaining {
		return n.tokens[len(n.tokens)-1]
	}
	return n.tokens[n.index+offset]
}

// SourceFile preserves source identity across normalization.
func (n *Normalizer) SourceFile() *source.File { return n.file }

type pendingBody struct {
	active   bool
	kind     token.TokenKind
	indent   int
	optional bool // identifier-first signatures may be definition-less asm declarations
}

// normalize returns the normalized stream and the number of tokens it
// stepped over to make it.
func normalize(raw []token.Token) ([]token.Token, int) {
	// Most explicitly braced files need no edits. Copy runs of input only
	// when inserting a token, so those files can keep their original slice.
	var out []token.Token
	copied := 0
	insert := func(at int, added token.Token) {
		if out == nil {
			out = make([]token.Token, 0, len(raw)+8)
		}
		out = append(out, raw[copied:at]...)
		out = append(out, added)
		copied = at
	}
	type layoutBody struct {
		indent, explicitDepth int
	}
	bodies := make([]layoutBody, 0, 8)
	headers := make(map[int]pendingBody)
	groups := &brackets{tokens: raw}
	explicitDepth := 0
	headerEnd := -1
	typeEnd := -1

	var pending pendingBody
	var previous token.Token
	havePrevious := false
	parenDepth := 0
	bracketDepth := 0
	line := 0
	lineIndent := 1

	for i, tok := range raw {
		if tok.TokenKind == token.TRIVIA || tok.TokenKind == token.COMMENT {
			continue
		}

		if tok.TokenKind == token.EOF {
			for len(bodies) > 0 {
				insert(i, synthetic(token.RBRACE, tok))
				bodies = bodies[:len(bodies)-1]
			}
			raw = raw[:i+1]
			break
		}

		newLine := havePrevious && tok.Line > previous.Line
		if tok.Line != line {
			line = tok.Line
			lineIndent = tok.Column
		}

		// Parentheses, brackets, and recognized callable headers are continuation
		// contexts. Indentation inside them never opens or closes a body.
		continuation := parenDepth > 0 || bracketDepth > 0 || i <= headerEnd

		// Braces delimit their own extent irrespective of indentation. In
		// particular, a left-aligned line inside an explicit block cannot
		// close a layout body outside that block.
		if tok.TokenKind == token.RBRACE {
			for len(bodies) > 0 && bodies[len(bodies)-1].explicitDepth >= explicitDepth {
				insert(i, synthetic(token.RBRACE, tok))
				bodies = bodies[:len(bodies)-1]
			}
			pending.active = false
		}

		// An explicit body or initializer on the next line still belongs to
		// the callable header. Check this before indentation.
		if pending.active && (tok.TokenKind == token.LBRACE || (tok.TokenKind == token.ASSIGN && pending.kind == token.FN)) {
			pending.active = false
		}

		if newLine && !continuation {
			if pending.active {
				if tok.Column > pending.indent {
					insert(i, synthetic(token.LBRACE, tok))
					bodies = append(bodies, layoutBody{tok.Column, explicitDepth})
				} else if !pending.optional {
					insert(i, token.Token{
						TokenKind: token.ILLEGAL,
						Literal:   "expected indented body",
						Line:      tok.Line,
						Column:    tok.Column,
						EndLine:   tok.Line,
						EndColumn: tok.Column,
						ByteStart: tok.ByteStart,
						ByteEnd:   tok.ByteStart,
						Synthetic: true,
					})
				}
				pending.active = false
			}
			for len(bodies) > 0 && bodies[len(bodies)-1].explicitDepth == explicitDepth && tok.Column < bodies[len(bodies)-1].indent {
				insert(i, synthetic(token.RBRACE, tok))
				bodies = bodies[:len(bodies)-1]
			}
		}

		// A callable's same-line continuation is an expression body or
		// initializer. `unsafe` likewise is a marker in `via unsafe f(...)`.
		if pending.active && !newLine && (pending.kind == token.FN || pending.kind == token.UNSAFE) {
			pending.active = false
		}

		// Locate only the boundary of a callable header, without interpreting
		// its types or clauses. Waiting until that boundary keeps multiline
		// parameters, return types, and clause braces out of layout decisions.
		if tok.TokenKind == token.FN || (tok.TokenKind == token.IDENT && !continuation && i > typeEnd) {
			if end, ok := callableHeaderEnd(groups, i, lineIndent); ok {
				if end > headerEnd {
					headerEnd = end
				}
				if _, found := headers[end]; !found && !interfaceMethodHeader(raw, i) {
					headers[end] = pendingBody{active: true, kind: token.FN, indent: lineIndent, optional: tok.TokenKind != token.FN}
				}
			}
		}

		// Type spans contain fields, not local declarations. In particular,
		// `callback: () -> T` inside an explicit record must never open a
		// layout body merely because its next field is more indented.
		if i >= typeEnd {
			if end, ok := declaredTypeEnd(groups, i); ok {
				typeEnd = end
			}
		}

		switch tok.TokenKind {
		case token.WHILE, token.UNSAFE:
			pending = pendingBody{
				active: true,
				kind:   tok.TokenKind,
				indent: lineIndent,
			}
		case token.LBRACE:
			explicitDepth++
		case token.RBRACE:
			if explicitDepth > 0 {
				explicitDepth--
			}
		case token.LPAREN:
			parenDepth++
		case token.RPAREN:
			if parenDepth > 0 {
				parenDepth--
			}
		case token.LBRACK:
			bracketDepth++
		case token.RBRACK:
			if bracketDepth > 0 {
				bracketDepth--
			}
		}

		if header, ok := headers[i]; ok {
			pending = header
			delete(headers, i)
		}

		previous = tok
		havePrevious = true
	}

	steps := len(groups.tokens) + groups.steps
	if out == nil {
		return raw, steps
	}
	return append(out, raw[copied:]...), steps
}

func synthetic(kind token.TokenKind, at token.Token) token.Token {
	literal := "{"
	if kind == token.RBRACE {
		literal = "}"
	}
	return token.Token{
		TokenKind: kind,
		Literal:   literal,
		Line:      at.Line,
		Column:    at.Column,
		EndLine:   at.Line,
		EndColumn: at.Column,
		ByteStart: at.ByteStart,
		ByteEnd:   at.ByteStart,
		Synthetic: true,
	}
}
