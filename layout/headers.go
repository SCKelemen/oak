package layout

import "github.com/SCKelemen/oak/token"

// brackets is the bracket structure of a token stream: for each opening
// parenthesis, bracket and brace, the token that closes it.
//
// The header scans below ask where a group ends at every callable and every
// annotation, and a group may hold any number of them: each `fn` of
// `fn(fn(fn(...)))` asked again for the end of everything inside it, by
// walking it, so the time to normalize a file was the square of its
// nesting (80 KB of `fn(` took six seconds). The answer for every group is
// found once, in one pass over the tokens with a stack that lives on the
// heap, and no scan descends.
type brackets struct {
	tokens []token.Token
	// close holds, at the index of an opening token, the index of the token
	// that closes its group, and unclosed where the group is not one: it is
	// still open at the end of the input, or a closing token of another
	// kind stands inside it. It is built by the first scan that needs it.
	close []int32
	// valueOnly is the place of the first value-only token at or after the
	// last place declaredTypeEnd asked about (firstValueOnly).
	valueOnly int
	// steps counts the tokens the scans stepped over, the pass's own
	// measure of its work: scaling_test.go holds it linear in the input.
	steps int
}

const unclosed = -1

// closeOf returns the index of the token that closes the group opened at
// index, or unclosed.
func (b *brackets) closeOf(index int) int {
	if b.close == nil {
		b.match()
	}
	return int(b.close[index])
}

// match fills close. A group is closed by the next closing token of its own
// kind at its own depth. A closing token of another kind ends no group and
// leaves every group that is open around it without a close: a scan that
// meets `( [ )` has found no group at either opening.
func (b *brackets) match() {
	b.close = make([]int32, len(b.tokens))
	b.steps += len(b.tokens)
	var open []int32
	for i, tok := range b.tokens {
		var opener token.TokenKind
		switch tok.TokenKind {
		case token.LPAREN, token.LBRACK, token.LBRACE:
			b.close[i] = unclosed
			open = append(open, int32(i))
			continue
		case token.RPAREN:
			opener = token.LPAREN
		case token.RBRACK:
			opener = token.LBRACK
		case token.RBRACE:
			opener = token.LBRACE
		default:
			continue
		}
		if last := len(open) - 1; last >= 0 && b.tokens[open[last]].TokenKind == opener {
			b.close[open[last]] = int32(i)
			open = open[:last]
		} else {
			open = open[:0]
		}
	}
}

// headerCursor recognizes balanced surface spans, not their validity or meaning.
// The parser remains responsible for parameter/type/clause validation. This cursor
// only finds where a callable may start an indentation-delimited body.
type headerCursor struct {
	*brackets
	index int
	last  int
}

func (c *headerCursor) kind() token.TokenKind {
	if c.index >= len(c.tokens) {
		return token.EOF
	}
	return c.tokens[c.index].TokenKind
}

func (c *headerCursor) advance() {
	c.steps++
	c.last = c.index
	c.index++
	for c.index < len(c.tokens) && (c.kind() == token.TRIVIA || c.kind() == token.COMMENT) {
		c.index++
	}
}

// group steps over a bracketed group, from its opening token to the token
// after its closing one. It reports false, and leaves the cursor where it
// was, when the token is not an opening one or the group is not closed.
func (c *headerCursor) group() bool {
	switch c.kind() {
	case token.LPAREN, token.LBRACK, token.LBRACE:
	default:
		return false
	}
	end := c.closeOf(c.index)
	if end == unclosed {
		return false
	}
	c.index = end
	c.advance()
	return true
}

func callableHeaderEnd(b *brackets, start, indent int) (int, bool) {
	tokens := b.tokens
	c := headerCursor{brackets: b, index: start}
	keyword := c.kind() == token.FN
	theorem := false
	if keyword {
		c.advance()
		if c.kind() == token.LBRACK && !c.group() {
			return 0, false
		}
		if c.kind() == token.LPAREN {
			// A receiver group is followed by a method name and its own
			// parameters. Otherwise this group belongs to a function literal.
			receiver := c
			if !receiver.group() {
				return 0, false
			}
			if receiver.kind() == token.IDENT {
				c = receiver
			}
		}
		if c.kind() == token.IDENT {
			c.advance()
		}
	} else {
		// Quantifiers have an explicit brace grammar, not callable syntax.
		if tokens[start].Literal == "forall" || tokens[start].Literal == "exists" {
			return 0, false
		}
		c.advance() // declaration name
		if c.kind() == token.LBRACK && !c.group() {
			return 0, false
		}
		if c.kind() == token.COLON {
			c.advance()
			if c.kind() == token.IDENT && c.tokens[c.index].Literal == "theorem" {
				theorem = true
				c.advance()
			}
		}
	}
	if c.kind() != token.LPAREN {
		return 0, false
	}
	// Match the parser's callable/ordinary-call distinction: an annotated
	// parameter at the outer level, or an empty list with a result annotation.
	params := c
	params.advance()
	empty := params.kind() == token.RPAREN
	annotated := false
	for params.kind() != token.RPAREN {
		switch params.kind() {
		case token.EOF:
			return 0, false
		case token.LPAREN, token.LBRACK, token.LBRACE:
			if !params.group() {
				return 0, false
			}
		default:
			annotated = annotated || params.kind() == token.COLON
			params.advance()
		}
	}
	params.advance()
	if !keyword && !theorem && !annotated && !(empty && (params.kind() == token.COLON || params.kind() == token.ARROW)) {
		return 0, false
	}
	c = params
	if c.kind() == token.COLON || c.kind() == token.ARROW {
		c.advance()
		if !c.typeSpan() {
			return 0, false
		}
	}
	// Callable markers and the closed set of semantic clauses. Their
	// contents are balanced only; the owning parser validates each one.
	if c.kind() == token.LPAREN {
		marker := c
		marker.advance()
		if marker.kind() == token.IDENT && marker.tokens[marker.index].Literal == "kernel" {
			marker.advance()
			if marker.kind() == token.RPAREN {
				marker.advance()
				// A legacy bare expression body may itself be `(kernel)`.
				// Only a following definition/clause, or an indented body,
				// makes this the callable marker rather than that expression.
				clause := !keyword || marker.kind() == token.ASSIGN || marker.kind() == token.LBRACE
				if marker.kind() == token.IDENT {
					switch marker.tokens[marker.index].Literal {
					case "effects", "forbids", "laws", "dispatch":
						clause = true
					}
				}
				if marker.kind() != token.EOF {
					next := marker.tokens[marker.index]
					clause = clause || (next.Line > marker.tokens[marker.last].EndLine && next.Column > indent)
				}
				if clause {
					c = marker
				}
			}
		}
	}
	for c.kind() == token.IDENT {
		switch c.tokens[c.index].Literal {
		case "effects", "forbids", "laws", "dispatch":
			clause := c
			clause.advance()
			if clause.kind() != token.LBRACE {
				// These are ordinary identifiers unless the clause's
				// opening brace follows: a body can bind `effects := 1`.
				return c.last, true
			}
			c = clause
			if !c.group() {
				return 0, false
			}
		default:
			return c.last, true
		}
	}
	return c.last, true
}

// typeSpan skips the structural extent of a type, including a result that is
// itself a function type. It never constructs types or accepts source: a span
// recognized here is still parsed and checked through the ordinary front end.
//
// A type that ends in another one, the element of an array, the result of a
// function and the right side of an intersection, is read by going round
// the loop again and not by a call: a file may write any number of them in
// a row.
func (c *headerCursor) typeSpan() bool {
	for {
		switch c.kind() {
		case token.IDENT, token.TYPE:
			c.advance()
			for c.kind() == token.DOT {
				c.advance()
				if c.kind() != token.IDENT {
					return false
				}
				c.advance()
			}
			if c.kind() == token.LBRACK && !c.group() {
				return false
			}
		case token.LBRACK:
			if !c.group() {
				return false
			}
			continue // the element type
		case token.LPAREN:
			if !c.group() {
				return false
			}
			if c.kind() == token.ARROW {
				c.advance()
				continue // the result type
			}
		case token.STRUCT:
			c.advance()
			if c.kind() == token.LPAREN && !c.group() {
				return false
			}
			if c.kind() != token.LBRACE || !c.group() {
				return false
			}
		case token.LBRACE:
			if !c.group() {
				return false
			}
		default:
			return false
		}
		if c.kind() != token.AMP {
			return true
		}
		c.advance() // the type the intersection continues with
	}
}

// Interface methods declare a signature, never a body. The `fn` belongs to
// `Name: interface = fn ...` (or its prefix compatibility spelling), so its
// full header is a continuation span but must not require/open a layout body.
func interfaceMethodHeader(tokens []token.Token, start int) bool {
	if tokens[start].TokenKind != token.FN {
		return false
	}
	previous := func() token.TokenKind {
		for start--; start >= 0; start-- {
			kind := tokens[start].TokenKind
			if kind != token.TRIVIA && kind != token.COMMENT {
				return kind
			}
		}
		return token.EOF
	}
	return previous() == token.ASSIGN && previous() == token.INTERFACE
}

// declaredTypeEnd recognizes type-position extents that can contain explicit
// record fields: annotations, type-definition right-hand sides, and struct
// forms. It suppresses declaration lookahead only, never braces or expression
// parsing. Value-only tokens distinguish parenthesized/record expressions from
// type spans when a colon is also usable as a record-value field separator.
func declaredTypeEnd(b *brackets, start int) (int, bool) {
	c := headerCursor{brackets: b, index: start}
	switch c.kind() {
	case token.STRUCT:
	case token.TYPE:
		c.advance()
		if c.kind() != token.ASSIGN {
			return 0, false
		}
		c.advance()
	case token.COLON:
		c.advance()
	default:
		return 0, false
	}
	if !c.typeSpan() {
		return 0, false
	}
	if b.firstValueOnly(start) <= c.last {
		return 0, false
	}
	return c.last, true
}

// firstValueOnly returns the index of the first token at or after start
// that only a value holds, which is what tells a parenthesized or record
// expression from a type span. normalize asks about places in the order of
// the tokens, so the answer is found by moving one mark forward: looking
// through each span again made a file of nested annotations quadratic.
func (b *brackets) firstValueOnly(start int) int {
	if b.valueOnly < start {
		b.valueOnly = start
	}
	for ; b.valueOnly < len(b.tokens); b.valueOnly++ {
		b.steps++
		switch b.tokens[b.valueOnly].TokenKind {
		case token.FN, token.QMARK, token.COLON_ASSIGN, token.WHILE, token.RETURN, token.DEFER, token.UNSAFE:
			return b.valueOnly
		}
	}
	return b.valueOnly
}
