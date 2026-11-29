package scanner

import (
	"testing"

	"github.com/SCKelemen/oak/token"
)

// Floating-point literals (docs/spec/20-types.md section 11.3.2): a fraction
// or an exponent makes the literal FLOAT; integers, radix forms, and member
// access after an integer stay as they were.
func TestFloatLiterals(t *testing.T) {
	tests := []struct {
		input string
		kind  token.TokenKind
		lit   string
	}{
		{"1.5", token.FLOAT, "1.5"},
		{"2.0e-5", token.FLOAT, "2.0e-5"},
		{"1e3", token.FLOAT, "1e3"},
		{"7E+2", token.FLOAT, "7E+2"},
		{"1_000.5", token.FLOAT, "1000.5"},
		{"0.0", token.FLOAT, "0.0"},
		{"42", token.INT, "42"},
		{"0xFF", token.INT, "16rFF"},
		{"16rFF", token.INT, "16rFF"},
		// Hexadecimal floating-point literals (C99 6.4.4.2): exact.
		{"0x1.8p1", token.FLOAT, "0x1.8p1"},
		{"0x1p-126", token.FLOAT, "0x1p-126"},
		{"0x1P+3", token.FLOAT, "0x1P+3"},
		{"0xA.Fp0", token.FLOAT, "0xA.Fp0"},
		{"0x1_0p1", token.FLOAT, "0x10p1"},
	}
	for _, tt := range tests {
		tok := New(tt.input).NextToken()
		if tok.TokenKind != tt.kind || tok.Literal != tt.lit {
			t.Errorf("%q: got %s %q, want %s %q", tt.input, tok.TokenKind, tok.Literal, tt.kind, tt.lit)
		}
	}
}

func TestIntegerFollowedByDotIsNotAFloat(t *testing.T) {
	s := New("xs[0].x")
	var kinds []token.TokenKind
	for {
		tok := s.NextToken()
		if tok.TokenKind == token.EOF {
			break
		}
		if tok.TokenKind == token.TRIVIA {
			continue
		}
		kinds = append(kinds, tok.TokenKind)
	}
	want := []token.TokenKind{token.IDENT, token.LBRACK, token.INT, token.RBRACK, token.DOT, token.IDENT}
	if len(kinds) != len(want) {
		t.Fatalf("kinds = %v, want %v", kinds, want)
	}
	for i := range want {
		if kinds[i] != want[i] {
			t.Fatalf("kinds = %v, want %v", kinds, want)
		}
	}
}

// numberTokens scans input and returns its INT and FLOAT tokens in order.
func numberTokens(t *testing.T, input string) []token.Token {
	t.Helper()
	s := New(input)
	var numbers []token.Token
	for i := 0; i <= len(input); i++ {
		tok := s.NextToken()
		switch tok.TokenKind {
		case token.EOF:
			return numbers
		case token.INT, token.FLOAT:
			numbers = append(numbers, tok)
		}
	}
	t.Fatalf("%q: scanner did not reach EOF", input)
	return nil
}

// The kind of a number literal is decided by that literal alone: a fraction or
// an exponent makes it FLOAT (docs/spec/20-types.md section 11.3.2), and the
// 0x/0b sugar and the radix form are integers (docs/spec/10-syntax.md section
// 3b). The radix paths of readNumber used to return without deciding, so a
// radix literal kept the kind of the number literal before it: after
// `half: f64 = 0.5`, `mask: u64 = 0xFF` scanned as FLOAT "16rFF" and the
// program did not parse.
//
// Every ordered pair of the spellings below is scanned, on consecutive
// declaration lines as in that program, so each radix form follows each float
// form and each float form follows each radix form. Oak has no literal
// suffixes (a literal takes its type from its context), so the float forms are
// the fraction, the exponent and the hexadecimal form.
func TestNumberKindIsDecidedByEachLiteral(t *testing.T) {
	spellings := []struct {
		input string
		kind  token.TokenKind
		lit   string
	}{
		{"0.5", token.FLOAT, "0.5"},
		{"1e3", token.FLOAT, "1e3"},
		{"2.0e-5", token.FLOAT, "2.0e-5"},
		{"0x1p3", token.FLOAT, "0x1p3"},
		{"0x1.8p1", token.FLOAT, "0x1.8p1"},
		{"7", token.INT, "7"},
		{"0xFF", token.INT, "16rFF"},
		{"0b1010", token.INT, "2r1010"},
		{"2r1", token.INT, "2r1"},
		{"16rFF", token.INT, "16rFF"},
		// Malformed spellings keep an INT token for the parser to reject, each
		// on a return path of its own: the sugar prefix without digits, and a
		// radix outside 2..16, where the digits are a decimal integer and the
		// rest scans as an identifier.
		{"0x", token.INT, "0x"},
		{"99r1", token.INT, "99"},
	}
	for _, first := range spellings {
		for _, second := range spellings {
			input := "a = " + first.input + "\nb = " + second.input + "\n"
			got := numberTokens(t, input)
			if len(got) != 2 {
				t.Errorf("%q: got %d number tokens, want 2", input, len(got))
				continue
			}
			if got[0].TokenKind != first.kind || got[0].Literal != first.lit {
				t.Errorf("%q: first literal is %s %q, want %s %q", input, got[0].TokenKind, got[0].Literal, first.kind, first.lit)
			}
			if got[1].TokenKind != second.kind || got[1].Literal != second.lit {
				t.Errorf("%q: second literal is %s %q, want %s %q", input, got[1].TokenKind, got[1].Literal, second.kind, second.lit)
			}
		}
	}
}
