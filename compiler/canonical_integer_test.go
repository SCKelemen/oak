package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/opt"
)

func TestPostSpecializationIntegerCanonicalization(t *testing.T) {
	source := `
canonicalInt[T]: (x: u32, witness: T): u32 {
  a: u32 = x + u32(0)
  b: u32 = u32(0) + a
  c: u32 = b - u32(0)
  d: u32 = c * u32(1)
  e: u32 = u32(1) * d
  f: u32 = e / u32(1)
  g: u32 = f | u32(0)
  h: u32 = u32(0) | g
  i: u32 = h ^ u32(0)
  j: u32 = u32(0) ^ i
  k: u32 = j << u32(0)
  k >> u32(0)
}
main: (): i32 {
  canonicalInt(u32(42), u8(0)) == u32(42) ? 42 | 1
}
`
	comp := New().WithSource("canonical_integer.oak", source)
	comp.options.InlineHelpers = true
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}

	var specialized *ast.FunctionStatement
	for _, statement := range model.Tree.Root.Statements {
		function, ok := statement.(*ast.FunctionStatement)
		// An instance is named by its spelling behind a prefix no program
		// writes (ast.InstanceName).
		if ok && function.Name != nil && strings.HasPrefix(ast.SourceSpelling(function.Name.Value), "canonicalInt_") {
			specialized = function
			break
		}
	}
	if specialized == nil {
		t.Fatal("canonicalInt[T] was not monomorphized before canonicalization")
	}
	body := specialized.Body.String()
	for _, operator := range []string{" + ", " - ", " * ", " / ", " | ", " ^ ", " << ", " >> "} {
		if strings.Contains(body, operator) {
			t.Fatalf("specialized body retained %q: %s", operator, body)
		}
	}
	found := false
	for _, remark := range model.Optimizations.Remarks {
		// A remark names the function as a message does, by its spelling.
		if remark.Transform != OptimizationCanonicalInteger || remark.Function != ast.SourceSpelling(specialized.Name.Value) {
			continue
		}
		found = true
		if remark.Kind != opt.Passed || !strings.Contains(remark.Message, "canonicalized 12 fixed-width integer expression(s)") || !strings.Contains(remark.Message, "post-specialization program re-typechecked") || len(remark.Facts) != 2 {
			t.Fatalf("integer canonicalization remark = %+v", remark)
		}
	}
	if !found {
		t.Fatalf("no integer canonicalization remark for %s: %+v", ast.SourceSpelling(specialized.Name.Value), model.Optimizations.Remarks)
	}
	if code, abnormal := buildAndRun(t, "canonical_integer", source); abnormal || code != 42 {
		t.Fatalf("canonicalized C result = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

func TestIntegerCanonicalizationExcludesFloatsAndOperandDeletingRules(t *testing.T) {
	source := `
floatKeep: (x: f32): f32 = x + 0.0
widenKeep: (x: u8): u16 = x + u16(0)
integerKeep: (x: u32): u32 {
  y: u32 = x * u32(0)
  y % u32(1)
}
main: (): i32 = 0
`
	comp := New().WithSource("canonical_exclusions.oak", source)
	comp.options.InlineHelpers = true
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	seenFloat, seenWiden, seenInteger := false, false, false
	for _, statement := range model.Tree.Root.Statements {
		function, ok := statement.(*ast.FunctionStatement)
		if !ok || function.Name == nil {
			continue
		}
		switch function.Name.Value {
		case "floatKeep":
			seenFloat = true
			if got := function.Body.String(); !strings.Contains(got, " + ") {
				t.Fatalf("float identity was rewritten: %s", got)
			}
		case "widenKeep":
			seenWiden = true
			if got := function.Body.String(); !strings.Contains(got, " + ") {
				t.Fatalf("widening identity was rewritten: %s", got)
			}
		case "integerKeep":
			seenInteger = true
			got := function.Body.String()
			if !strings.Contains(got, " * ") || !strings.Contains(got, " % ") {
				t.Fatalf("operand-deleting identity was rewritten: %s", got)
			}
		}
	}
	if !seenFloat || !seenWiden || !seenInteger {
		t.Fatalf("exclusion functions missing: float=%v widen=%v integer=%v", seenFloat, seenWiden, seenInteger)
	}
	for _, remark := range model.Optimizations.Remarks {
		if remark.Transform == OptimizationCanonicalInteger && (remark.Function == "floatKeep" || remark.Function == "widenKeep" || remark.Function == "integerKeep") {
			t.Fatalf("excluded expression reported as canonicalized: %+v", remark)
		}
	}
}

// An identity is left as the program wrote it where the operand the
// rewrite would keep has its type from the operand it would remove: a
// literal, an operator between literals, a complement of one, or a
// conditional of them takes its type from the zero or the one beside it
// (docs/spec/25-type-inference.md section 3a). The rewrite kept such an
// operand and took its context away, and the check of the rewritten tree
// read another program and refused it, as `optimizer failed`, where
// `oak vet` had accepted it: `-1` beside a u8, a complement of an int, a
// binding that had become an int, and, since the checker holds a literal
// without context to the range of int, a literal past it
// (docs/notes/library-language-requests-2026-11.md, D53). Each program
// here gives 42 in the interpreter, on the C lane and natively.
func TestIntegerCanonicalizationKeepsAnOperandThatItsPeerTypes(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		keeps        []string
	}{
		// Refused by a build before the guard.
		{"a_minus_over_a_sum_with_zero", "f: (): u8 = -(0 + 1)\nmain: (): i32 = f() == u8(255) ? 42 | 7\n", []string{" + "}},
		{"a_complement_beside_a_zero", "f: (): Bool = (u32(0) | ^4294967294) == u32(1)\nmain: (): i32 = f() ? 42 | 7\n", []string{" | "}},
		{"identities_on_both_sides_of_an_equality", "f: (): Bool = u64(1) * 4294967295 == u64(0) + 4294967295\nmain: (): i32 = f() ? 42 | 7\n", []string{" * ", " + "}},
		{"a_binding_inferred_from_an_identity", "f: (): Bool {\n  y := u64(0) + 5\n  y > u64(1)\n}\nmain: (): i32 = f() ? 42 | 7\n", []string{" + "}},
		{"a_binding_inferred_from_an_identity_over_a_conditional", "f: (c: Bool): Bool {\n  y := u64(0) + (c ? 5 | 6)\n  y > u64(1)\n}\nmain: (): i32 = f(true) ? 42 | 7\n", []string{" + "}},
		{"a_conditional_of_a_complement_beside_a_zero", "f: (c: Bool): Bool = (u32(0) | (c ? ^4294967294 | 2)) == u32(1)\nmain: (): i32 = f(true) ? 42 | 7\n", []string{" | "}},
		{"a_wrapping_sum_of_conditionals_beside_zeros", "f: (c: Bool): Bool = (u8(0) + (c ? 200 | 1)) + (u8(0) + 100) == u8(44)\nmain: (): i32 = f(true) ? 42 | 7\n", []string{" + "}},
		// Built before the guard, and refused once a literal without
		// context is held to the range of int.
		{"a_literal_past_int_beside_a_zero", "f: (): Bool = (u64(0) + 4294967295) > (u64(0) + 1)\nmain: (): i32 = f() ? 42 | 7\n", []string{" + "}},
		{"a_negated_literal_past_int_beside_a_zero", "f: (): Bool = (i64(0) + -5000000000) < (i64(0) + 1)\nmain: (): i32 = f() ? 42 | 7\n", []string{" + "}},
		{"a_literal_past_int_shifted_by_zero", "f: (): Bool = (4294967295 << u64(0)) > (u64(0) + 1)\nmain: (): i32 = f() ? 42 | 7\n", []string{" << ", " + "}},
		{"a_conditional_of_literals_past_int_beside_a_zero", "f: (c: Bool): Bool = (u64(0) + (c ? 4294967295 | 1)) > (u64(0) + 1)\nmain: (): i32 = f(true) ? 42 | 7\n", []string{" + "}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			build := func() Compilation {
				comp := New().WithSource("identity.oak", tc.source)
				comp.options.InlineHelpers = true
				return comp
			}
			model, err := build().Check().Get()
			if err != nil {
				t.Fatalf("the check with the rewrites: %v", err)
			}
			found := false
			for _, statement := range model.Tree.Root.Statements {
				function, isFunction := statement.(*ast.FunctionStatement)
				if !isFunction || function.Name == nil || function.Name.Value != "f" {
					continue
				}
				found = true
				body := function.Body.String()
				for _, operator := range tc.keeps {
					if !strings.Contains(body, operator) {
						t.Errorf("the body of f lost %q: %s", operator, body)
					}
				}
			}
			if !found {
				t.Fatal("the checked program has no f")
			}
			for _, remark := range model.Optimizations.Remarks {
				if remark.Transform == OptimizationCanonicalInteger && remark.Function == "f" {
					t.Errorf("an identity of f was rewritten: %+v", remark)
				}
			}
			checkOnEveryLane(t, "identity_"+tc.name, func() Compilation { return New().WithSource("identity.oak", tc.source) }, 42, false)
		})
	}
}

// What owns its type is kept by the rewrite as before: a name, a call, an
// element, and what is built from them, with a literal beside them or not.
// A conditional of integers is none of them: it has the type its position
// expects (compiler/rewritten_types.go), so the shift of `h` stays.
func TestIntegerCanonicalizationStillRewritesWhatOwnsItsType(t *testing.T) {
	const source = `P: type = struct { v: u32 }
id: (x: u32): u32 = x
f: (x: u32, t: [2]u32, p: P, c: Bool): u32 {
  a: u32 = (x + 1) + u32(0)
  b: u32 = u32(0) + (1 + x)
  d: u32 = id(a) * u32(1)
  e: u32 = t[0] | u32(0)
  g: u32 = p.v ^ u32(0)
  h: u32 = (c ? x | b) << u32(0)
  k: u32 = -x - u32(0)
  m: u32 = (x + (c ? 1 | 2)) / u32(1)
  a + b + d + e + g + h + k + m
}
main: (): i32 = 0
`
	comp := New().WithSource("owns.oak", source)
	comp.options.InlineHelpers = true
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, remark := range model.Optimizations.Remarks {
		if remark.Transform == OptimizationCanonicalInteger && remark.Function == "f" {
			if !strings.Contains(remark.Message, "canonicalized 7 fixed-width integer expression(s): add-zero=2, div-one=1, mul-one=1, or-zero=1, sub-zero=1, xor-zero=1;") {
				t.Fatalf("the rewrite of f: %s", remark.Message)
			}
			if body := functionNamed(t, model.Tree.Root, "f").Body.String(); !strings.Contains(body, " << ") {
				t.Fatalf("the shift of a conditional by zero was rewritten: %s", body)
			}
			return
		}
	}
	t.Fatalf("no identity of f was rewritten: %+v", model.Optimizations.Remarks)
}
