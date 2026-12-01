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

// A generic function declared inside a body is known under a name of its
// own, which a message spells as the program wrote the function.
func TestLocalTemplateSpelling(t *testing.T) {
	for text, want := range map[string]string{
		LocalTemplateName(3, "pick"):                           "pick",
		LocalTemplateName(12, "pick") + "_u32":                 "pick_u32",
		"cannot instantiate " + LocalTemplateName(0, "pick"):   "cannot instantiate pick",
		LocalTemplateName(1, BuiltinShadowName("len")) + "[T]": "len[T]",
		"x0in3_pick":   "x0in3_pick",
		"0in_pick":     "0in_pick",
		"0inx_pick":    "0inx_pick",
		"0in3pick":     "0in3pick",
		"a 0in7_b, c":  "a b, c",
		"pick and len": "pick and len",
	} {
		if got := SourceSpelling(text); got != want {
			t.Errorf("SourceSpelling(%q) = %q, want %q", text, got, want)
		}
	}
}
