package asm

import "testing"

// What the model differential found (TestModelDifferential, 2026-12-01),
// each as machine code that computes what the Oak side used to build: none
// of it may be proven. The Oak side read these bodies without the
// checker's types (asm.Verify is not handed them) and guessed a width the
// language does not give them; a unit whose machine code made the same
// mistake was proven. The native lowering reads the checker and did not
// make it (compiler/e2e_native_model_differential_test.go), so on that
// lane the guess was a refused build, never a wrong one.

// A conditional is typed by its context: the checker hands the expected
// type down through negation, complement, and the left operand of an
// arithmetic, bitwise, or shift operator, and a conditional under one has
// that type, its arms widened one by one (typechecker
// checkMatchExpressionContext). `-(b ? a | a)` over u8 in a u16 result is
// a 16-bit negation. The Oak side negated at the arms' 8 bits.
func TestVerifyConditionalTypedByItsContext(t *testing.T) {
	for _, c := range []struct{ name, decl, body, narrow, wide string }{
		{
			name: "negation", decl: "f: (a: u8, b: Bool) -> u16", body: "-(b ? a | a)",
			narrow: "  bind w0 = a\n  bind w1 = b\n  neg w0, w0\n  and w0, w0, #255\n  ret",
			wide:   "  bind w0 = a\n  bind w1 = b\n  and w0, w0, #255\n  neg w0, w0\n  and w0, w0, #65535\n  ret",
		},
		{
			name: "complement", decl: "f: (a: u8, b: Bool) -> u32", body: "^(b ? a | a)",
			narrow: "  bind w0 = a\n  bind w1 = b\n  mvn w0, w0\n  and w0, w0, #255\n  ret",
			wide:   "  bind w0 = a\n  bind w1 = b\n  and w0, w0, #255\n  mvn w0, w0\n  ret",
		},
		{
			name: "left operand of a sum", decl: "f: (a: u32, d: u8, c: Bool) -> u64", body: "(c ? d | d) + a",
			narrow: "  bind w0 = a\n  bind w1 = d\n  bind w2 = c\n  and w1, w1, #255\n  add w0, w1, w0\n  ret",
			wide:   "  bind w0 = a\n  bind w1 = d\n  bind w2 = c\n  and x1, x1, #255\n  mov w0, w0\n  add x0, x1, x0\n  ret",
		},
		{
			name: "left operand of a shift", decl: "f: (a: u8, c: Bool) -> u64", body: "(c ? a | a) << 4",
			narrow: "  bind w0 = a\n  bind w1 = c\n  lsl w0, w0, #4\n  and w0, w0, #255\n  ret",
			wide:   "  bind w0 = a\n  bind w1 = c\n  and x0, x0, #255\n  lsl x0, x0, #4\n  ret",
		},
		{
			name: "literal arms", decl: "f: (c: Bool, x: u8) -> u32", body: "(c ? 200 | 100) + x",
			narrow: "  bind w0 = c\n  bind w1 = x\n  clobber w9, w10\n  mov w9, #200\n  mov w10, #100\n  tst w0, #1\n  csel w9, w9, w10, ne\n  add w0, w9, w1\n  and w0, w0, #255\n  ret",
			wide:   "  bind w0 = c\n  bind w1 = x\n  clobber w9, w10\n  mov w9, #200\n  mov w10, #100\n  tst w0, #1\n  csel w9, w9, w10, ne\n  and w1, w1, #255\n  add w0, w9, w1\n  ret",
		},
	} {
		t.Run(c.name, func(t *testing.T) {
			if v := verifyCase(t, c.decl, c.body, c.narrow); v.Kind == VerdictProven {
				t.Errorf("%s computed at the arms' width: must not be proven, got %s: %s", c.body, v.Kind, v.Message)
			}
			// The Oak side does not know the context's type without the
			// checker, so it does not lower the body: the right machine
			// code is not called wrong.
			if v := verifyCase(t, c.decl, c.body, c.wide); v.Kind == VerdictMismatch {
				t.Errorf("%s computed at the context's width: must not be a mismatch, got %s: %s", c.body, v.Kind, v.Message)
			}
		})
	}
	// Where the context's type is the arms' own, nothing is guessed and
	// the body is proven as before.
	same := "f: (a: u8, b: u8, c: u8) -> u8"
	if v := verifyCase(t, same, "(a < b ? a | b) + c", "  bind w0 = a\n  bind w1 = b\n  bind w2 = c\n  and w0, w0, #255\n  and w1, w1, #255\n  cmp w0, w1\n  csel w0, w0, w1, lo\n  add w0, w0, w2\n  ret"); v.Kind != VerdictProven {
		t.Errorf("(a < b ? a | b) + c at one width: want proven, got %s: %s", v.Kind, v.Message)
	}
}

// The saturating and trapping arithmetic forms yield the named type
// (docs/spec/20-types.md section 11.1a). The Oak side had no type for such
// a call, so an operator over one took its width from the other operand or
// from the context: `-u16_saturating_add(c, c)` in a u32 result was
// negated at 32 bits.
func TestVerifyArithmeticFamilyOperandWidth(t *testing.T) {
	decl := "f: (c: u16) -> u32"
	body := "-u16_saturating_add(c, c)"
	sum := "  bind w0 = c\n  clobber w9, w10\n  and w0, w0, #65535\n  add w9, w0, w0\n  mov w10, #65535\n  cmp w9, w10\n  csel w9, w10, w9, hi\n"
	if v := verifyCase(t, decl, body, sum+"  neg w0, w9\n  ret"); v.Kind == VerdictProven {
		t.Errorf("%s negated at 32 bits: must not be proven, got %s: %s", body, v.Kind, v.Message)
	}
	if v := verifyCase(t, decl, body, sum+"  neg w9, w9\n  and w0, w9, #65535\n  ret"); v.Kind != VerdictProven {
		t.Errorf("%s negated at 16 bits: want proven, got %s: %s", body, v.Kind, v.Message)
	}
	// The other operand's width is not the call's.
	product := "g: (a: u8, c: u16) -> u16"
	wide := "  bind w0 = a\n  bind w1 = c\n  clobber w9\n  and w0, w0, #255\n  and w1, w1, #65535\n  subs w9, w1, w0\n  csel w9, w9, wzr, hs\n  mul w0, w0, w9\n  and w0, w0, #65535\n  ret"
	narrow := "  bind w0 = a\n  bind w1 = c\n  clobber w9\n  and w0, w0, #255\n  and w1, w1, #65535\n  subs w9, w1, w0\n  csel w9, w9, wzr, hs\n  mul w0, w0, w9\n  and w0, w0, #255\n  ret"
	if v := verifyCase(t, product, "a * u16_saturating_sub(c, u16(a))", narrow); v.Kind == VerdictProven {
		t.Errorf("a * u16_saturating_sub(c, u16(a)) multiplied at 8 bits: must not be proven, got %s: %s", v.Kind, v.Message)
	}
	if v := verifyCase(t, product, "a * u16_saturating_sub(c, u16(a))", wide); v.Kind == VerdictMismatch {
		t.Errorf("a * u16_saturating_sub(c, u16(a)) multiplied at 16 bits: must not be a mismatch, got %s: %s", v.Kind, v.Message)
	}
}

// A float intrinsic over literals alone is f64 whatever its context
// (typechecker checkFloatIntrinsic): `is_normal(1.0e-40)` is true, the
// value being normal in f64 and subnormal in f32. The Oak side took the
// context's 32 bits.
func TestVerifyLiteralFloatIntrinsicIsF64(t *testing.T) {
	decl := "f: (b: f64) -> Bool"
	if v := verifyCase(t, decl, "is_normal(1.0e-40)", "  bind d0 = b\n  mov w0, #0\n  ret"); v.Kind == VerdictProven {
		t.Errorf("is_normal(1.0e-40) read at f32: must not be proven, got %s: %s", v.Kind, v.Message)
	}
	if v := verifyCase(t, decl, "is_normal(1.0e-40)", "  bind d0 = b\n  mov w0, #1\n  ret"); v.Kind != VerdictProven {
		t.Errorf("is_normal(1.0e-40) read at f64: want proven, got %s: %s", v.Kind, v.Message)
	}
}

// The theorem decider is handed the checker's types, and two of the
// readings were wrong with them attached too: a negation or complement of
// a saturating or trapping form was computed at the context's width, and
// an intrinsic over literals alone at the context's width. A false theorem
// was decided proven: `negation_escapes` and `literal_is_subnormal` below
// are false in the language (the interpreter refutes each) and were proven.
func TestTheoremModelDifferentialFindings(t *testing.T) {
	functions, decls := checkWordLevelFixture(t, `
negation_stays_in_u16: (c: u16, d: u32): Bool = (d != u32(65535)) || ((-u16_saturating_add(c, c)) <= d)
negation_escapes: (c: u16, d: u32): Bool = (c == u16(0)) || (d != u32(65535)) || ((-u16_saturating_add(c, c)) > d)
literal_is_normal: (a: u8): Bool = is_normal(1.0e-40)
literal_is_subnormal: (a: u8): Bool = !is_normal(1.0e-40)
`)
	for name, want := range map[string]DecisionKind{
		"negation_stays_in_u16": DecisionProven,
		"negation_escapes":      DecisionRefuted,
		"literal_is_normal":     DecisionProven,
		"literal_is_subnormal":  DecisionRefuted,
	} {
		if d := DecideTheoremWith(functions[name], functions, nil, decls); d.Kind != want {
			t.Errorf("%s: want %v, got %v: %s", name, want, d.Kind, d.Message)
		}
	}
}
