package layout

import (
	"testing"
	"time"

	"github.com/SCKelemen/oak/internal/fuzzseed"
	"github.com/SCKelemen/oak/token"
)

// FuzzLayout checks the layout normalizer's invariants on arbitrary input:
// it keeps every original significant token unchanged, and the braces it
// inserts are zero-width and balanced among themselves.
func FuzzLayout(f *testing.F) {
	for _, src := range fuzzseed.Sources(f, fuzzseed.MaxSeedBytes) {
		f.Add(src)
	}
	f.Fuzz(func(t *testing.T, src string) {
		var source, normalized []token.Token
		fuzzseed.Within(t, 10*time.Second, func() {
			source = sourceSignificant(src)
			normalized = normalizedSignificant(src)
		})
		assertOriginalTokensEqual(t, source, originalTokens(normalized))
		assertSyntheticBracesBalanced(t, normalized)
		for i, tok := range normalized {
			if !tok.Synthetic || (tok.TokenKind != token.LBRACE && tok.TokenKind != token.RBRACE) {
				continue
			}
			if tok.ByteStart != tok.ByteEnd || tok.Line != tok.EndLine || tok.Column != tok.EndColumn {
				t.Fatalf("synthetic brace %d is not zero-width: %#v", i, tok)
			}
		}
	})
}
