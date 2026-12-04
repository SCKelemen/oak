package typechecker

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/target"
)

// An integer constructor takes an integer (docs/spec/20-types.md section
// 11.1). A floating-point value reaches an integer type through the named
// conversions of section 11.3.4 (trunc, saturating, checked), and a
// floating-point literal in an integer context is an error at the literal
// (section 11.3.2). The v1 review found `u8(x)` for x: f64 and `u64(1.5)`
// accepted and lowered to a C cast, which is undefined out of range
// (docs/notes/v1-review-2026-11/redteam-arith-types.md, finding 5).

// integerConstructors are the names an integer constructor is written
// with: every width and signedness, the target-width types and the aliases.
var integerConstructors = []string{
	"u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64",
	"int", "uint", "ptr", "uptr", "byte", "rune",
}

var floatOperandTypes = []string{"f32", "f64", "f16", "bf16", "f8e4m3", "f8e5m2"}

// floatOperandForm is one way to write a floating-point operand: the
// declarations it needs, its text, and the type the checker gives it.
type floatOperandForm struct {
	form, declarations, text, typ string
}

// floatOperandValue declares x with a value of the floating-point type
// name. A storage format has no literals (section 11.3.1), so it is
// rounded to.
func floatOperandValue(name string) string {
	if IsStorageFloatName(name) {
		return "x: " + name + " = " + name + "_round_f32(1.5)\n"
	}
	return "x: " + name + " = 1.5\n"
}

func floatOperandForms() []floatOperandForm {
	var operands []floatOperandForm
	// An integer constructor gives a literal no floating-point type, so
	// the literal is f64 (section 11.3.2).
	for _, literal := range []struct{ form, text string }{
		{"literal", "1.5"},
		{"negated literal", "-1.5"},
		{"exponent literal", "1e10"},
		{"hexadecimal literal", "0x1.8p1"},
		{"literal arithmetic", "1.5 + 2.0"},
	} {
		operands = append(operands, floatOperandForm{literal.form, "", literal.text, "f64"})
	}
	for _, name := range floatOperandTypes {
		value := floatOperandValue(name)
		record := value + "P: type = struct { v: " + name + " }\np: P = P{ v: x }\n"
		operands = append(operands,
			floatOperandForm{"variable", value, "x", name},
			floatOperandForm{"call", value + "same: (v: " + name + "): " + name + " = v\n", "same(x)", name},
			floatOperandForm{"field", record, "p.v", name},
			floatOperandForm{"element", value + "a: [2]" + name + " = [x, x]\n", "a[1]", name},
			floatOperandForm{"conditional", value + "c: Bool = true\n", "c ? x | x", name},
		)
		if IsStorageFloatName(name) {
			// No arithmetic either: the remaining forms are conversions.
			operands = append(operands, floatOperandForm{"conversion call", "", name + "_round_f32(1.5)", name})
			continue
		}
		operands = append(operands,
			floatOperandForm{"expression", value, "x * 2.0 + x", name},
			floatOperandForm{"negation", value, "-x", name},
			floatOperandForm{"intrinsic call", value, "sqrt(x)", name},
			floatOperandForm{"constructor call", value, name + "(x)", name},
		)
	}
	return operands
}

// Every integer constructor refuses every floating-point type, however the
// operand is written. The refusal is one diagnostic, at the operand, that
// names the three conversions of section 11.3.4 for the pair.
func TestIntegerConstructorRejectsFloatOperand(t *testing.T) {
	for _, target := range integerConstructors {
		for _, operand := range floatOperandForms() {
			t.Run(fmt.Sprintf("%s of %s %s", target, operand.typ, operand.form), func(t *testing.T) {
				call := "y: " + target + " = " + target + "("
				input := operand.declarations + call + operand.text + ")\n"
				tc := setupTypeChecker(input)
				tc.CheckProgram(parseSyntaxSpec(t, input))

				var errs []*diagnostic.Diagnostic
				for _, d := range tc.Diagnostics() {
					if d.Severity == diagnostic.SeverityError {
						errs = append(errs, d)
					}
				}
				if len(errs) != 1 {
					t.Fatalf("want one error, got %d: %v\n%s", len(errs), tc.Errors(), input)
				}
				d := errs[0]
				if d.Code != CodeTypeMismatch {
					t.Errorf("code %q, want %q: %s", d.Code, CodeTypeMismatch, d.Message)
				}
				if want := fmt.Sprintf("integer constructor %s takes an integer, got %s;", target, operand.typ); !strings.Contains(d.Message, want) {
					t.Errorf("message %q does not say %q", d.Message, want)
				}
				trunc, saturating, checked := tc.integerOfFloatSpellings(target, operand.typ)
				for _, spelling := range []string{trunc, saturating, checked} {
					if !strings.Contains(d.Message, spelling) {
						t.Errorf("message %q does not name %s", d.Message, spelling)
					}
				}
				if !strings.Contains(d.Message, "docs/spec/20-types.md section 11.3.4") {
					t.Errorf("message %q does not cite the conversions' section", d.Message)
				}

				// The diagnostic is at the operand: on its line, inside its
				// text, and at its first character where the operand begins
				// with the token its node is positioned by.
				line, first := strings.Count(operand.declarations, "\n"), len(call)
				start := d.Range.Start
				if start.Line != line || start.Character < first || start.Character >= first+len(operand.text) {
					t.Errorf("diagnostic at %d:%d, want line %d within columns %d..%d (0-based)\n%s",
						start.Line, start.Character, line, first, first+len(operand.text)-1, input)
				}
				switch operand.form {
				case "variable", "literal", "negated literal", "exponent literal", "hexadecimal literal", "negation":
					if start.Character != first {
						t.Errorf("diagnostic at column %d, want the operand's first column %d (0-based)\n%s", start.Character, first, input)
					}
				}
			})
		}
	}
}

// The conversions the diagnostic names are ones the checker admits, at the
// type the constructor names, under both data models: a target-width type
// converts at the width its target gives it.
func TestIntegerConstructorFloatDiagnosticNamesAdmittedConversions(t *testing.T) {
	models := []struct {
		name             string
		intSize, ptrSize int
	}{{"LP64", 32, 64}, {"ILP32", 32, 32}}
	for _, model := range models {
		for _, target := range integerConstructors {
			for _, source := range floatOperandTypes {
				t.Run(fmt.Sprintf("%s %s of %s", model.name, target, source), func(t *testing.T) {
					tc := NewWithPlatformSizes(object.NewEnvironment(), model.intSize, model.ptrSize)
					// The spellings are the language's. The compiled lanes
					// have no lowering for the constructor of a
					// target-width type and refuse it (BuiltinWithoutLowering).
					tc.SetCompiledLaneChecks(false)
					trunc, saturating, checked := tc.integerOfFloatSpellings(target, source)
					// checked is {fixed}_checked_{source}(...): Result[fixed, Overflow].
					fixed, _, _ := strings.Cut(checked, "_")
					input := "Result[T, E]: type = Ok: T | Err: E\nOverflow: type = Overflow\n" +
						floatOperandValue(source) +
						"a: " + target + " = " + trunc + "\n" +
						"b: " + target + " = " + saturating + "\n" +
						"c: Result[" + fixed + ", Overflow] = " + checked + "\n"
					tc.CheckProgram(parseSyntaxSpec(t, input))
					if errs := tc.Errors(); len(errs) != 0 {
						t.Fatalf("the named conversions do not check: %v\n%s", errs, input)
					}
				})
			}
		}
	}
}

// The spellings themselves, for one pair of each kind. A target-width type
// is spelled at the width of the data model New takes, the host target's
// (docs/spec/90-backend.md section 2a).
func TestIntegerOfFloatSpellings(t *testing.T) {
	intBits, ptrBits := target.Host().DataModel()
	signedInt, unsignedInt := fmt.Sprintf("i%d", intBits), fmt.Sprintf("u%d", intBits)
	unsignedPtr := fmt.Sprintf("u%d", ptrBits)
	tests := []struct {
		target, source             string
		trunc, saturating, checked string
	}{
		{"u8", "f64", "u8_trunc_f64(x)", "u8_saturating_f64(x)", "u8_checked_f64(x)"},
		{"i64", "f32", "i64_trunc_f32(x)", "i64_saturating_f32(x)", "i64_checked_f32(x)"},
		// An alias is its carrier.
		{"byte", "f32", "u8_trunc_f32(x)", "u8_saturating_f32(x)", "u8_checked_f32(x)"},
		{"rune", "f64", "u32_trunc_f64(x)", "u32_saturating_f64(x)", "u32_checked_f64(x)"},
		// A target-width type is constructed from the conversion at its width.
		{"int", "f64", "int(" + signedInt + "_trunc_f64(x))", "int(" + signedInt + "_saturating_f64(x))", signedInt + "_checked_f64(x)"},
		{"uptr", "f32", "uptr(" + unsignedPtr + "_trunc_f32(x))", "uptr(" + unsignedPtr + "_saturating_f32(x))", unsignedPtr + "_checked_f32(x)"},
		// u128 is only a source of conversions: it widens from u64.
		{"u128", "f64", "u128(u64_trunc_f64(x))", "u128(u64_saturating_f64(x))", "u64_checked_f64(x)"},
		// A storage format widens to f32 first.
		{"u16", "bf16", "u16_trunc_f32(f32(x))", "u16_saturating_f32(f32(x))", "u16_checked_f32(f32(x))"},
		{"uint", "f8e4m3", "uint(" + unsignedInt + "_trunc_f32(f32(x)))", "uint(" + unsignedInt + "_saturating_f32(f32(x)))", unsignedInt + "_checked_f32(f32(x))"},
	}
	tc := New(object.NewEnvironment())
	for _, tt := range tests {
		trunc, saturating, checked := tc.integerOfFloatSpellings(tt.target, tt.source)
		if trunc != tt.trunc || saturating != tt.saturating || checked != tt.checked {
			t.Errorf("%s of %s: got %s, %s, %s; want %s, %s, %s", tt.target, tt.source,
				trunc, saturating, checked, tt.trunc, tt.saturating, tt.checked)
		}
	}
}

// The constructor's rule for integer operands is the widening rule of
// section 11.1, for every pair of integer types: the same signedness and no
// narrower a target, or an unsigned source and a strictly wider signed
// target. The target-width types have the widths of the data model the
// checker is made with, the host target's (docs/spec/90-backend.md section
// 2a).
func TestIntegerConstructorStillWidensIntegers(t *testing.T) {
	type integer struct {
		bits   int
		signed bool
	}
	intBits, ptrBits := target.Host().DataModel()
	integers := map[string]integer{
		"u8": {8, false}, "u16": {16, false}, "u32": {32, false}, "u64": {64, false}, "u128": {128, false},
		"i8": {8, true}, "i16": {16, true}, "i32": {32, true}, "i64": {64, true},
		"int": {intBits, true}, "uint": {intBits, false}, "ptr": {ptrBits, true}, "uptr": {ptrBits, false},
		"byte": {8, false}, "rune": {32, false},
	}
	for _, target := range integerConstructors {
		for _, source := range integerConstructors {
			t.Run(target+" of "+source, func(t *testing.T) {
				input := "x: " + source + " = 1\ny: " + target + " = " + target + "(x)\n"
				tc := setupTypeChecker(input)
				// The widening rule is the language's, and is asked without
				// the restrictions of the compiled lanes: those have no
				// lowering for the constructor of a target-width type and
				// refuse the call for that (BuiltinWithoutLowering).
				tc.SetCompiledLaneChecks(false)
				tc.CheckProgram(parseSyntaxSpec(t, input))

				from, to := integers[source], integers[target]
				widens := from.signed == to.signed && from.bits <= to.bits
				if !from.signed && to.signed {
					widens = from.bits < to.bits
				}
				errs := tc.Errors()
				if widens != (len(errs) == 0) {
					t.Fatalf("widens=%v, got errors %v\n%s", widens, errs, input)
				}
				if !widens && !strings.Contains(errs[0], "cannot widen ") {
					t.Fatalf("want the widening rule's refusal first, got %v\n%s", errs, input)
				}
			})
		}
	}
}

// A refinement over an integer base checks a value of its base (section
// 12), so its construction does not take a floating-point operand either.
func TestRefinementConstructorRejectsFloatOperand(t *testing.T) {
	for _, base := range []string{"u8", "i32", "u64"} {
		refinement := "Small: type = " + base + " where value < " + base + "(8)\n"
		for _, operand := range floatOperandForms() {
			t.Run(fmt.Sprintf("%s base, %s %s", base, operand.typ, operand.form), func(t *testing.T) {
				input := refinement + operand.declarations + "s: Small = Small(" + operand.text + ")\n"
				tc := setupTypeChecker(input)
				tc.CheckProgram(parseSyntaxSpec(t, input))
				errs := strings.Join(tc.Errors(), "\n")
				// A literal is refused as a literal in an integer context
				// (section 11.3.2), any other operand by its type.
				if !strings.Contains(errs, operand.typ) && !strings.Contains(errs, "floating-point literal") {
					t.Fatalf("want the floating-point operand refused, got %q\n%s", errs, input)
				}
			})
		}
	}
}

// The other constructor rows of section 11.3.4 stand: no float constructor
// takes an integer (the rounding is spelled), widening between
// floating-point types is implicit and exact, narrowing is spelled, and a
// storage format widens to f32 only and has no constructor.
func TestFloatConstructorsAreUnchanged(t *testing.T) {
	check := func(t *testing.T, input, want string) {
		t.Helper()
		tc := setupTypeChecker(input)
		tc.CheckProgram(parseSyntaxSpec(t, input))
		errs := strings.Join(tc.Errors(), "\n")
		if want == "" && errs != "" {
			t.Fatalf("want no error, got %q\n%s", errs, input)
		}
		if want != "" && !strings.Contains(errs, want) {
			t.Fatalf("want an error naming %q, got %q\n%s", want, errs, input)
		}
	}
	for _, target := range []string{"f32", "f64"} {
		// The reverse direction: every integer type, by its fixed width.
		for _, source := range integerConstructors {
			t.Run(target+" of "+source, func(t *testing.T) {
				tc := New(object.NewEnvironment())
				want := target + "_round_" + tc.FixedWidthName(source) + "(x)"
				if source == "ptr" {
					// Refused like the rest, without the spelling: the float
					// constructor does not read ptr as an integer type.
					want = "got ptr"
				}
				check(t, "x: "+source+" = 1\ny: "+target+" = "+target+"(x)\n", want)
			})
		}
		t.Run(target+" of an integer literal", func(t *testing.T) {
			check(t, "y: "+target+" = "+target+"(1)\n", "spell it 1.0")
		})
		t.Run(target+" of a literal", func(t *testing.T) {
			check(t, "y: "+target+" = "+target+"(1.5)\nz: "+target+" = "+target+"(-2.5e3)\n", "")
		})
		t.Run(target+" of itself", func(t *testing.T) {
			check(t, floatOperandValue(target)+"y: "+target+" = "+target+"(x)\n", "")
		})
	}
	t.Run("f64 of f32 widens", func(t *testing.T) {
		check(t, floatOperandValue("f32")+"y: f64 = f64(x)\n", "")
	})
	t.Run("f32 of f64 is spelled", func(t *testing.T) {
		check(t, floatOperandValue("f64")+"y: f32 = f32(x)\n", "f32_round_f64(x)")
	})
	for _, storage := range []string{"f16", "bf16", "f8e4m3", "f8e5m2"} {
		t.Run("f32 of "+storage+" widens", func(t *testing.T) {
			check(t, floatOperandValue(storage)+"y: f32 = f32(x)\n", "")
		})
		t.Run("f64 of "+storage+" goes through f32", func(t *testing.T) {
			check(t, floatOperandValue(storage)+"y: f64 = f64(x)\n", storage+" widens to f32 only")
		})
		t.Run(storage+" has no constructor", func(t *testing.T) {
			check(t, floatOperandValue("f32")+"y: "+storage+" = "+storage+"(x)\n", storage+"_round_f32(x)")
		})
	}
}

// The conversions themselves are untouched: each fixed-width integer has
// its trunc, saturating and checked forms from f32 and f64.
func TestFloatToIntegerConversionsAreUnchanged(t *testing.T) {
	for _, target := range []string{"u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64"} {
		for _, source := range []string{"f32", "f64"} {
			t.Run(target+" from "+source, func(t *testing.T) {
				pair := target + "_%s_" + source + "(x)"
				input := "Result[T, E]: type = Ok: T | Err: E\nOverflow: type = Overflow\n" +
					floatOperandValue(source) +
					"a: " + target + " = " + fmt.Sprintf(pair, "trunc") + "\n" +
					"b: " + target + " = " + fmt.Sprintf(pair, "saturating") + "\n" +
					"c: Result[" + target + ", Overflow] = " + fmt.Sprintf(pair, "checked") + "\n"
				tc := setupTypeChecker(input)
				tc.CheckProgram(parseSyntaxSpec(t, input))
				if errs := tc.Errors(); len(errs) != 0 {
					t.Fatalf("want no error, got %v\n%s", errs, input)
				}
			})
		}
	}
}
