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

// The names the compiler makes from a generic function declared inside a
// body, the template's own and the name of an instance of it, are told
// from every name a program can write and from the other names the
// compiler makes (docs/spec/20-types.md section 11.2): a stage that is
// handed such a name as the callee of a call knows that no binding of the
// program carries it.
func TestLocalTemplateNamed(t *testing.T) {
	for _, internal := range []string{
		LocalTemplateName(0, "pick"),
		LocalTemplateName(12, "pick") + "_u32",
		LocalTemplateName(1, BuiltinShadowName("len")) + "_Has",
	} {
		if !LocalTemplateNamed(internal) {
			t.Errorf("LocalTemplateNamed(%q) = false", internal)
		}
	}
	for _, other := range []string{"pick", "pick_u32", "in0_pick", "0in_pick", "0inx_pick", "0in12", "0in12pick", "x0in0_pick", InstanceName("pick_u32"), BuiltinShadowName("len"), ""} {
		if LocalTemplateNamed(other) {
			t.Errorf("LocalTemplateNamed(%q) = true", other)
		}
	}
}
