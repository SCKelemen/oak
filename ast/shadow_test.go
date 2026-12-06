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

// The name the compiler keeps an instance of a generic function under
// (docs/spec/20-types.md section 11.2) is one no program can write and no
// builtin has, it decodes to the instance's spelling, and text that
// carries it reads as the spelling.
func TestInstanceSpelling(t *testing.T) {
	internal := InstanceName("u8_trunc_u32")
	if internal[0] < '0' || internal[0] > '9' {
		t.Fatalf("%q begins like an identifier a program could write", internal)
	}
	if spelling, isInstance := InstanceNamed(internal); !isInstance || spelling != "u8_trunc_u32" {
		t.Fatalf("InstanceNamed(%q) = %q, %v", internal, spelling, isInstance)
	}
	// An instance and a function declared under a builtin's name are two
	// names, whatever they are spelled like.
	if internal == BuiltinShadowName("u8_trunc_u32") {
		t.Fatalf("an instance spelled u8_trunc_u32 has the name of a function declared under that name: %q", internal)
	}
	if _, shadowed := BuiltinShadowed(internal); shadowed {
		t.Errorf("BuiltinShadowed(%q) reads an instance as a function declared under a builtin's name", internal)
	}
	for _, plain := range []string{"same_u32", "0spec_", BuiltinShadowName("len"), LocalTemplateName(1, "pick") + "_u32", ""} {
		if spelling, isInstance := InstanceNamed(plain); isInstance {
			t.Errorf("InstanceNamed(%q) = %q, true", plain, spelling)
		}
	}
	for text, want := range map[string]string{
		internal:                                 "u8_trunc_u32",
		"cannot call " + InstanceName("same_u8"): "cannot call same_u8",
		InstanceName("a") + "(" + BuiltinShadowName("len") + ")": "a(len)",
		"x0spec_same_u32": "x0spec_same_u32",
	} {
		if got := SourceSpelling(text); got != want {
			t.Errorf("SourceSpelling(%q) = %q, want %q", text, got, want)
		}
	}
}

// RenameUses renames a name where it is read as one, binders included, and
// leaves a member label alone: the name after a dot, a variant, a field
// accessor, a method.
func TestRenameUses(t *testing.T) {
	id := func(name string) *Identifier { return &Identifier{Value: name} }
	callee, argument := id("len"), id("len")
	field, method := id("len"), id("len")
	variant, accessor, receiverMethod := id("len"), id("len"), id("len")
	binder, bound, later := id("len"), id("len"), id("len")
	other := id("length")
	statements := []Statement{
		&ExpressionStatement{Expression: &InvocationExpression{Function: callee, Arguments: []Expression{argument}}},
		&ExpressionStatement{Expression: &IndexExpression{Left: id("p"), Index: field, Dot: true}},
		&ExpressionStatement{Expression: &InvocationExpression{Function: &IndexExpression{Left: id("v"), Index: method, Dot: true}}},
		&ExpressionStatement{Expression: &VariantExpression{Variant: variant}},
		&ExpressionStatement{Expression: &FieldAccessorExpression{Field: accessor}},
		&FunctionStatement{Name: receiverMethod, Receiver: &FunctionParameter{Name: id("self")}},
		&ExpressionStatement{Expression: &MatchExpression{Scrutinee: other, Arms: []*MatchArm{{Pattern: &BindingPattern{Name: binder}, Body: bound}}}},
		&VariableDeclaration{Name: id("n"), Value: &IndexExpression{Left: later, Index: id("i")}},
	}
	RenameUses(statements, "len", BuiltinShadowName("len"))
	for what, name := range map[string]*Identifier{"a callee": callee, "an argument": argument, "the binder of an arm": binder, "a name in the arm": bound, "an indexed name": later} {
		if name.Value != BuiltinShadowName("len") {
			t.Errorf("%s keeps the spelling %q", what, name.Value)
		}
	}
	for what, name := range map[string]*Identifier{"a field after a dot": field, "a method after a dot": method, "a variant": variant, "a field accessor": accessor, "the name of a method": receiverMethod} {
		if name.Value != "len" {
			t.Errorf("%s is a label and was renamed to %q", what, name.Value)
		}
	}
	if other.Value != "length" {
		t.Errorf("another name was renamed to %q", other.Value)
	}
}

// A binder that a pass of the compiler declares (docs/spec/83-modules.md
// section 7) has a spelling no program can write, it tells which pass
// made it, and it decodes to the name the pass has for it. A message
// names a binder of generated text by that name; the host form's and a
// session's have no name a reader knows, and are written as they are.
func TestCompilerBinderSpelling(t *testing.T) {
	passes := []BinderPass{BinderOfGeneratedText, BinderOfTheHostForm, BinderOfASession}
	seen := map[string]BinderPass{}
	for _, pass := range passes {
		for _, name := range []string{"src", "oak_done", "priv_v", "value", "a"} {
			internal := CompilerBinder(pass, name)
			if internal[0] < '0' || internal[0] > '9' {
				t.Errorf("%q begins like an identifier a program could write", internal)
			}
			for i := 0; i+1 < len(internal)-len(name); i++ {
				if internal[i] == '_' && internal[i+1] == '_' {
					t.Errorf("%q holds the sequence of a package member's internal name", internal)
				}
			}
			if got, isBinder := CompilerBinderNamed(internal); !isBinder || got != name {
				t.Errorf("CompilerBinderNamed(%q) = %q, %v, want %q", internal, got, isBinder, name)
			}
			if other, taken := seen[internal]; taken && other != pass {
				t.Errorf("%q is the spelling of two passes", internal)
			}
			seen[internal] = pass
			// It is none of the compiler's other names.
			if _, shadowed := BuiltinShadowed(internal); shadowed {
				t.Errorf("%q reads as a function declared under a builtin's name", internal)
			}
			if _, isInstance := InstanceNamed(internal); isInstance {
				t.Errorf("%q reads as an instance of a generic function", internal)
			}
		}
	}
	for _, plain := range []string{"src", "0gen_", "0host_", "0repl_", "oak_0gen_src", "gen_src", "0fn_len", "0spec_same_u32", LocalTemplateName(0, "pick"), ""} {
		if name, isBinder := CompilerBinderNamed(plain); isBinder {
			t.Errorf("CompilerBinderNamed(%q) = %q, true", plain, name)
		}
	}
	generated := func(name string) string { return CompilerBinder(BinderOfGeneratedText, name) }
	for _, tc := range []struct{ text, want string }{
		{generated("src"), "src"},
		{"parameter '" + generated("src") + "' already declared in outer scope", "parameter 'src' already declared in outer scope"},
		{"cannot assign to " + generated("oak_done") + ": " + generated("state") + " is borrowed", "cannot assign to oak_done: state is borrowed"},
		{generated(BuiltinShadowName("len")), "len"},
		// Only at the start of a word.
		{"x" + generated("src") + " and a_" + generated("b"), "x" + generated("src") + " and a_" + generated("b")},
		// The other two passes have no name of the program to give.
		{CompilerBinder(BinderOfTheHostForm, "lane"), CompilerBinder(BinderOfTheHostForm, "lane")},
		{CompilerBinder(BinderOfASession, "value"), CompilerBinder(BinderOfASession, "value")},
	} {
		if got := SourceSpelling(tc.text); got != tc.want {
			t.Errorf("SourceSpelling(%q) = %q, want %q", tc.text, got, tc.want)
		}
	}
}
