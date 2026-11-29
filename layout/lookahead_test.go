package layout_test

import (
	"testing"

	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

func TestNormalizedLookaheadPreservesRawTokensAndPosition(t *testing.T) {
	for _, source := range []string{
		"",
		"f: (x: u32): u32 = (x + u32(3)) * x",
		"f: (x: u32): u32\n  // trivia before the body\n  x + 3\n",
	} {
		reference := layout.New(scanner.New(source))
		var raw []token.Token
		for {
			next := reference.NextToken()
			raw = append(raw, next)
			if next.TokenKind == token.EOF {
				break
			}
		}
		stream := layout.New(scanner.New(source))
		for i, want := range raw {
			for _, offset := range []int{0, 5, 1, len(raw) + 7, 0} {
				expected := raw[min(i+offset, len(raw)-1)]
				if got := stream.Peek(offset); got != expected {
					t.Fatalf("position %d offset %d got %+v, want %+v", i, offset, got, expected)
				}
			}
			if got := stream.NextToken(); got != want {
				t.Fatalf("consuming position %d got %+v, want %+v", i, got, want)
			}
		}
		if got := stream.Peek(0); got != stream.NextToken() || got.TokenKind != token.EOF {
			t.Fatalf("exhausted stream returned %+v", got)
		}
		if stream.Peek(-1).TokenKind != token.ILLEGAL {
			t.Fatal("negative lookahead must be reported as illegal")
		}
	}
}
