package compiler

import (
	"errors"
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/target"
)

// An integer constructor does not take a floating-point operand: the moves
// from a float to an integer are the named conversions of
// docs/spec/20-types.md section 11.3.4. The public pipeline rejects the
// program at type checking, before a backend sees the conversion, with one
// coded diagnostic at the operand that names the conversions to write.
//
// Finding 5 of docs/notes/v1-review-2026-11/redteam-arith-types.md: `u8(x)`
// for x: f64 reached the C backend as a cast, which is undefined for 300.7,
// and the program exited 44 at --opt 0 and 1 at --opt 3.
func TestIntegerConstructorOfFloatIsRejected(t *testing.T) {
	cases := []struct {
		name, source string
		line, column int // 1-based position of the operand
		conversions  []string
	}{
		{
			"the review's reproduction",
			"pub cast: (x: f64): u8 = u8(x)\nmain: (): i32 = i32(cast(300.7))\n",
			1, 29, []string{"u8_trunc_f64(x)", "u8_saturating_f64(x)", "u8_checked_f64(x)"},
		},
		{
			"a literal fails at the literal",
			"main: (): i32 {\n  n: u64 = u64(1.5)\n  0\n}\n",
			2, 16, []string{"u64_trunc_f64(x)", "u64_saturating_f64(x)", "u64_checked_f64(x)"},
		},
		{
			"a literal out of the target's range",
			"main: (): i32 {\n  n: i32 = i32(1e10)\n  n\n}\n",
			2, 16, []string{"i32_trunc_f64(x)", "i32_saturating_f64(x)", "i32_checked_f64(x)"},
		},
		{
			"a global initializer",
			"LIMIT: u8 = u8(300.7)\nmain: (): i32 = i32(LIMIT)\n",
			1, 16, []string{"u8_trunc_f64(x)", "u8_saturating_f64(x)", "u8_checked_f64(x)"},
		},
		{
			"a generic function instantiated at a float",
			"narrow[T]: (x: T): u8 = u8(x)\npub cast: (x: f32): u8 = narrow(x)\nmain: (): i32 = 0\n",
			1, 28, []string{"u8_trunc_f32(x)", "u8_saturating_f32(x)", "u8_checked_f32(x)"},
		},
		{
			"a storage format widens first",
			"pub cast: (x: f16): i16 = i16(x)\nmain: (): i32 = 0\n",
			1, 31, []string{"i16_trunc_f32(f32(x))", "i16_saturating_f32(f32(x))", "i16_checked_f32(f32(x))"},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, err := New().WithSource("constructor.oak", tc.source).Check().Get()
			var rejected *DiagnosticError
			if !errors.As(err, &rejected) {
				t.Fatalf("want a diagnostic rejection, got %v", err)
			}
			if rejected.Phase != "typecheck" {
				t.Fatalf("rejected in phase %q, want typecheck: %v", rejected.Phase, err)
			}
			var found []*diagnostic.Diagnostic
			for _, d := range rejected.Diagnostics {
				if d != nil && d.Severity == diagnostic.SeverityError {
					found = append(found, d)
				}
			}
			if len(found) != 1 {
				t.Fatalf("want one error for the one mistake, got %d:\n%v", len(found), err)
			}
			d := found[0]
			if d.Code != "OAK-T1101" {
				t.Errorf("code %s, want OAK-T1101: %s", d.Code, d.Message)
			}
			if d.Range.Start.Line+1 != tc.line || d.Range.Start.Character+1 != tc.column {
				t.Errorf("at %d:%d, want %d:%d: %s", d.Range.Start.Line+1, d.Range.Start.Character+1, tc.line, tc.column, d.Message)
			}
			for _, conversion := range tc.conversions {
				if !strings.Contains(d.Message, conversion) {
					t.Errorf("message does not name %s: %s", conversion, d.Message)
				}
			}
			if !strings.Contains(d.Message, "docs/spec/20-types.md section 11.3.4") {
				t.Errorf("message does not cite the conversions' section: %s", d.Message)
			}

			// Nothing is emitted for the rejected program.
			if generated, err := New().WithSource("constructor.oak", tc.source).EmitC().Get(); err == nil || generated != "" {
				t.Fatalf("C was emitted for the rejected program (error %v):\n%s", err, generated)
			}
		})
	}
}

// The reproduction written with each conversion the diagnostic names is an
// accepted program, as is every constructor the chapter does provide. A
// target-width type is constructed from the conversion at its width, which
// is the data model's (docs/spec/90-backend.md section 2a): the host's,
// since these compilations name no target.
func TestIntegerConstructorOfFloatNamedConversionsCheck(t *testing.T) {
	intBits, _ := target.Host().DataModel()
	sources := map[string]string{
		"saturating": "pub cast: (x: f64): u8 = u8_saturating_f64(x)\nmain: (): i32 = i32(cast(300.7))\n",
		"trunc":      "pub cast: (x: f64): u8 = u8_trunc_f64(x)\nmain: (): i32 = i32(cast(44.9))\n",
		"checked": "Result[T, E]: type = Ok: T | Err: E\nOverflow: type = | Overflow\n" +
			"pub cast: (x: f64): Result[u8, Overflow] = u8_checked_f64(x)\n" +
			"main: (): i32 = cast(300.7) ?\n  | .Ok(v) => i32(v)\n  | .Err(e) => 0\n",
		"target width":   fmt.Sprintf("pub cast: (x: f64): int = int(i%d_trunc_f64(x))\nmain: (): i32 = 0\n", intBits),
		"u128":           "pub cast: (x: f64): u128 = u128(u64_saturating_f64(x))\nmain: (): i32 = 0\n",
		"storage format": "pub cast: (x: f16): i16 = i16_trunc_f32(f32(x))\nmain: (): i32 = 0\n",
		"constructors":   "pub wide: (x: f32): f64 = f64(x)\npub same: (x: u8): u32 = u32(x)\nmain: (): i32 = i32(u8(7))\n",
	}
	for name, source := range sources {
		t.Run(name, func(t *testing.T) {
			if _, err := New().WithSource("conversion.oak", source).Check().Get(); err != nil {
				t.Fatalf("want the program accepted, got %v\n%s", err, source)
			}
		})
	}
}

// A refinement's construction checks a value of its integer base
// (section 12) and refuses a floating-point operand, for a plain refinement
// and a const-generic one.
func TestRefinementConstructionOfFloatIsRejected(t *testing.T) {
	sources := map[string]string{
		"plain":   "Slot: type = u16 where value < u16(8)\npub slot: (x: f64): Slot = Slot(x)\nmain: (): i32 = 0\n",
		"generic": "IrqId[N: u32]: type = u16 where value < N\npub irq: (x: f64): IrqId[4] = IrqId[4](x)\nmain: (): i32 = 0\n",
		"literal": "Slot: type = u16 where value < u16(8)\npub slot: (): Slot = Slot(1.5)\nmain: (): i32 = 0\n",
	}
	for name, source := range sources {
		t.Run(name, func(t *testing.T) {
			_, err := New().WithSource("refinement.oak", source).Check().Get()
			var rejected *DiagnosticError
			if !errors.As(err, &rejected) || rejected.Phase != "typecheck" {
				t.Fatalf("want a typecheck rejection, got %v\n%s", err, source)
			}
			if text := err.Error(); !strings.Contains(text, "f64") && !strings.Contains(text, "floating-point literal") {
				t.Fatalf("want the floating-point operand refused, got %v\n%s", err, source)
			}
		})
	}
}
