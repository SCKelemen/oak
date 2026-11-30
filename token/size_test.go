package token

import (
	"testing"
	"unsafe"
)

// Every syntax node holds a token by value, most of them several, so a
// larger token is paid for by every node of every program. At 104 bytes a
// node moved into the next allocation class (an identifier of 112 bytes is
// allocated as 128), and the peak memory of a compile of the largest Oak
// package in the tree rose by 6%. The token is 96 bytes: a new field has to
// find its room inside that, as Generated found it beside TokenKind and
// Synthetic, or show what the cost buys.
func TestTokenSize(t *testing.T) {
	if size := unsafe.Sizeof(Token{}); size != 96 {
		t.Fatalf("a Token is %d bytes, want 96: every syntax node pays for a larger token", size)
	}
	// The kind and the flag share one word, which is what leaves a word
	// for the record of generated syntax.
	var tok Token
	if kind, flag := unsafe.Offsetof(tok.TokenKind), unsafe.Offsetof(tok.Synthetic); flag/8 != kind/8 {
		t.Errorf("TokenKind is at offset %d and Synthetic at %d: they no longer share a word", kind, flag)
	}
}
