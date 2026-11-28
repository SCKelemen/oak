package scanner

import (
	"testing"
	"time"
	"unicode/utf8"

	"github.com/SCKelemen/oak/internal/fuzzseed"
	"github.com/SCKelemen/oak/token"
)

// FuzzScan feeds the scanner arbitrary bytes, including invalid UTF-8 (which
// an editor buffer can hold even though compilation rejects it). The scanner
// is lossless: its tokens, trivia and comments included, tile the input, so
// every token before EOF consumes at least one byte and the stream ends.
func FuzzScan(f *testing.F) {
	for _, src := range fuzzseed.Sources(f, fuzzseed.MaxSeedBytes) {
		f.Add(src)
	}
	f.Fuzz(func(t *testing.T, src string) {
		var tokens []token.Token
		fuzzseed.Within(t, 10*time.Second, func() {
			s := New(src)
			for len(tokens) <= len(src) {
				tok := s.NextToken()
				tokens = append(tokens, tok)
				if tok.TokenKind == token.EOF {
					return
				}
			}
		})
		last := tokens[len(tokens)-1]
		if last.TokenKind != token.EOF {
			t.Fatalf("no EOF after %d tokens for %d bytes", len(tokens), len(src))
		}
		next := 0
		for i, tok := range tokens[:len(tokens)-1] {
			if tok.ByteStart != next || tok.ByteEnd <= tok.ByteStart || tok.ByteEnd > len(src) {
				t.Fatalf("token %d %s %q covers [%d,%d), want it to start at %d and consume at least one byte of %d",
					i, tok.TokenKind, tok.Literal, tok.ByteStart, tok.ByteEnd, next, len(src))
			}
			if tok.Line < 1 || tok.Column < 1 {
				t.Fatalf("token %d %s at %d:%d: positions are 1-based", i, tok.TokenKind, tok.Line, tok.Column)
			}
			next = tok.ByteEnd
		}
		if next != len(src) || last.ByteStart != len(src) {
			t.Fatalf("tokens end at %d and EOF starts at %d, want both at %d", next, last.ByteStart, len(src))
		}
		if utf8.ValidString(src) {
			for i, tok := range tokens {
				if tok.TokenKind == token.ILLEGAL && tok.Literal == "" {
					t.Fatalf("token %d is ILLEGAL with no text", i)
				}
			}
		}
	})
}
