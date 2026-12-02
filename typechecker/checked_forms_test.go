package typechecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// checkedForms are the three families that give `Result[target,
// Overflow]`: a checked conversion, checked arithmetic and a checked
// conversion from a float (docs/spec/20-types.md sections 11.1, 11.1a and
// 11.3.4).
var checkedForms = map[string]string{
	"conversion": "f: (x: u32): u32 {\n  r := u8_checked_u32(x)\n  u32(1)\n}\n",
	"arithmetic": "f: (x: u8): u32 {\n  r := u8_checked_add(x, u8(1))\n  u32(1)\n}\n",
	"from float": "f: (x: f64): u32 {\n  r := u8_checked_f64(x)\n  u32(1)\n}\n",
}

// checkedFormDiagnostics checks declarations and one checked form, and
// returns the messages of the diagnostics that carry OAK-T1107 and the
// other errors.
func checkedFormDiagnostics(t *testing.T, source string) (refusals, others []string) {
	t.Helper()
	p := parser.New(layout.New(scanner.New(source)))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("parse errors: %v\n%s", errs, source)
	}
	tc := New(object.NewEnvironment())
	tc.CheckProgram(program)
	for _, d := range tc.Diagnostics() {
		if d.Code == CodeCheckedResult {
			refusals = append(refusals, d.Message)
		} else {
			others = append(others, d.Code+": "+d.Message)
		}
	}
	return refusals, others
}

// A checked form is made of the variants `Ok` and `Err` of the type the
// program calls Result and of the variant `Overflow` of the type it calls
// Overflow, found by name (docs/spec/20-types.md section 11.1). The order
// of the variants, and variants beside them, take nothing away.
func TestCheckedFormFindsItsVariantsByName(t *testing.T) {
	for name, declarations := range map[string]string{
		"as the library declares them": "Result[T, E]: type = Ok: T | Err: E\nOverflow: type = | Overflow\n",
		"Err first":                    "Result[T, E]: type = Err: E | Ok: T\nOverflow: type = | Overflow\n",
		"with a bar":                   "Result[T, E]: type = | Ok: T | Err: E\nOverflow: type = | Overflow\n",
		"other parameter names":        "Result[Value, Cause]: type = Ok: Value | Err: Cause\nOverflow: type = | Overflow\n",
		"a third variant of Result":    "Result[T, E]: type = Ok: T | Err: E | Pending\nOverflow: type = | Overflow\n",
		"a variant before Overflow":    "Result[T, E]: type = Ok: T | Err: E\nOverflow: type = | Underflow | Overflow\n",
		"a variant after Overflow":     "Result[T, E]: type = Ok: T | Err: E\nOverflow: type = | Overflow | Underflow\n",
		"a variant with a payload":     "Result[T, E]: type = Ok: T | Err: E\nOverflow: type = Detail: u32 | Overflow\n",
		// The spelling the checker lets through as it is
		// (isUnitSingletonVariant): the compiled lanes refuse the
		// declaration, and the interpreter runs the form.
		"Overflow declared as its own name": "Result[T, E]: type = Ok: T | Err: E\nOverflow: type = Overflow\n",
		"declared after the form":           "",
	} {
		for form, use := range checkedForms {
			source := declarations + use
			if declarations == "" {
				source = use + "Result[T, E]: type = Err: E | Ok: T\nOverflow: type = | Overflow\n"
			}
			if refusals, others := checkedFormDiagnostics(t, source); len(refusals) != 0 || len(others) != 0 {
				t.Errorf("%s, %s: refused:\n%s", name, form, strings.Join(append(refusals, others...), "\n"))
			}
		}
	}
}

// A checked form whose Result or Overflow lacks one of the names is
// refused where it stands, with what is lacking (OAK-T1107). Before the
// rule each lane chose a variant in its own way, by position or by what a
// variant holds, and a program without the names was built one way and
// proved another; one that declared neither type and discarded the value
// passed the checker and stopped in the C compiler.
func TestCheckedFormWithoutItsNamesIsRefused(t *testing.T) {
	const overflow = "Overflow: type = | Overflow\n"
	const result = "Result[T, E]: type = Ok: T | Err: E\n"
	for name, c := range map[string]struct{ declarations, lacks string }{
		"no Result":                {overflow, "this program declares no sum type Result"},
		"no Overflow":              {result, "this program declares no sum type Overflow"},
		"neither":                  {"", "this program declares no sum type Result"},
		"other names":              {"Result[T, E]: type = Bad: E | Good: T\n" + overflow, "has no variant Ok: it declares Bad and Good"},
		"no Err":                   {"Result[T, E]: type = Ok: T | Bad: E\n" + overflow, "has no variant Err: it declares Ok and Bad"},
		"Ok holds the cause":       {"Result[T, E]: type = Ok: E | Err: T\n" + overflow, "the variant Ok of the type this program calls Result holds E, not the first type parameter, T"},
		"Err holds the value":      {"Result[T, E]: type = Ok: T | Err: T\n" + overflow, "the variant Err of the type this program calls Result holds T, not the second type parameter, E"},
		"Ok holds nothing":         {"Result[T, E]: type = Ok | Err: E\n" + overflow, "the variant Ok of the type this program calls Result holds nothing"},
		"one parameter":            {"Result[T]: type = Ok: T | Err\n" + overflow, "takes 1 type parameter, not the two of Result[T, E]"},
		"three parameters":         {"Result[T, E, X]: type = Ok: T | Err: E | Other: X\n" + overflow, "takes 3 type parameters, not the two of Result[T, E]"},
		"Result is a record":       {"Result: type = struct { ok: Bool }\n" + overflow, "this program declares no sum type Result"},
		"Overflow of other names":  {result + "Overflow: type = Detail: u32 | Plain\n", "has no variant Overflow: it declares Detail and Plain"},
		"Overflow with a payload":  {result + "Overflow: type = Overflow: u32 | Plain\n", "the variant Overflow of the type this program calls Overflow holds u32"},
		"Overflow with parameters": {result + "Overflow[T]: type = | Overflow | Other: T\n", "the type this program calls Overflow takes 1 type parameter"},
		"Overflow is a record":     {result + "Overflow: type = struct { code: u32 }\n", "this program declares no sum type Overflow"},
	} {
		for form, use := range checkedForms {
			refusals, others := checkedFormDiagnostics(t, c.declarations+use)
			if len(refusals) != 1 || !strings.Contains(refusals[0], c.lacks) {
				t.Errorf("%s, %s: want one refusal that says %q, got %q (and %q)", name, form, c.lacks, refusals, others)
				continue
			}
			// The refusal names the form and the type it gives.
			if want := "gives Result[u8, Overflow]"; !strings.Contains(refusals[0], want) {
				t.Errorf("%s, %s: the refusal does not say %q: %s", name, form, want, refusals[0])
			}
		}
	}
	// The saturating and trapping forms give the type itself and ask for
	// neither declaration.
	if refusals, others := checkedFormDiagnostics(t, "f: (x: u32): u8 = u8_saturating_u32(x)\ng: (x: u8): u8 = u8_saturating_add(x, u8(1))\nh: (x: u8): u8 = u8_trapping_add(x, u8(1))\nk: (x: u32): u8 = u8_trunc_u32(x)\n"); len(refusals) != 0 || len(others) != 0 {
		t.Errorf("a form that gives no Result is refused: %q %q", refusals, others)
	}
}
