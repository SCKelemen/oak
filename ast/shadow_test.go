package ast

import "testing"

// The internal spelling of a function declared under a builtin's name
// (docs/spec/83-modules.md section 3.4) is one no program can write, it
// decodes to the name it was made from, and text that carries it reads as
// the program wrote it.
func TestBuiltinShadowSpelling(t *testing.T) {
	internal := BuiltinShadowName("len")
	if internal[0] < '0' || internal[0] > '9' {
		t.Fatalf("%q begins like an identifier a program could write", internal)
	}
	if name, shadowed := BuiltinShadowed(internal); !shadowed || name != "len" {
		t.Fatalf("BuiltinShadowed(%q) = %q, %v", internal, name, shadowed)
	}
	for _, plain := range []string{"len", "0fn_", "oak_0fn_len", ""} {
		if name, shadowed := BuiltinShadowed(plain); shadowed {
			t.Errorf("BuiltinShadowed(%q) = %q, true", plain, name)
		}
	}
	for _, tc := range []struct{ text, want string }{
		{"0fn_len", "len"},
		{"function 0fn_assert expects 2 arguments", "function assert expects 2 arguments"},
		{"fn 0fn_len(a: u32) -> u32 calls 0fn_view(a)", "fn len(a: u32) -> u32 calls view(a)"},
		{"main(0fn_len)", "main(len)"},
		{"no internal names here", "no internal names here"},
		// Only at the start of a word.
		{"x0fn_len and a_0fn_b", "x0fn_len and a_0fn_b"},
	} {
		if got := SourceSpelling(tc.text); got != tc.want {
			t.Errorf("SourceSpelling(%q) = %q, want %q", tc.text, got, tc.want)
		}
	}
}
