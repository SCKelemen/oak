package compiler

import (
	"errors"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/tryshapes"
)

// A `try` is lowered before checking to the match the library wrote by
// hand, with the pair of variants the spelling of the function's result
// names (docs/spec/10-syntax.md section 2d). The arms of that match were
// read as the program's own, so a `try` that could not propagate was
// refused in words about a match the program does not hold: "variant None
// not found in ADT Option" for a program's own Option with other
// variants, "match is not exhaustive" for a Result with a third variant,
// "variant pattern used on non-ADT type" for a record under the name
// (library request D69).
//
// The type checker judges the function's result and the operand where it
// resolves both (typechecker/propagation.go), and the tests here hold the
// programs of internal/tryshapes, the table that found it, to what each
// says: accepted, or refused once, at the `try`, with the code of a `try`
// and the program's types.

// positionOfTry is where the one `try` of a program stands, as a
// diagnostic's range starts: line and column from zero.
func positionOfTry(t *testing.T, source string) (line, column int) {
	t.Helper()
	at := strings.Index(source, "try ")
	if at < 0 {
		t.Fatal("the program has no try")
	}
	before := source[:at]
	return strings.Count(before, "\n"), at - (strings.LastIndex(before, "\n") + 1)
}

// atTheTry reports whether a diagnostic stands at the program's `try`.
func atTheTry(d *diagnostic.Diagnostic, line, column int) bool {
	return int(d.Range.Start.Line) == line && int(d.Range.Start.Character) == column
}

// generatedWords are words of the diagnostics the arms of the lowered
// match were refused with: they name what the lowering wrote.
var generatedWords = []string{"ADT", "match is not exhaustive", "match arm", "variant pattern", "payload:", "constructor result"}

// TestATryIsRefusedAtTheTryInTheProgramsTypes holds every program of the
// table to its verdict, on the check `oak vet` makes and on the one a
// build makes.
func TestATryIsRefusedAtTheTryInTheProgramsTypes(t *testing.T) {
	counts := map[string]int{}
	for _, p := range tryshapes.Programs() {
		line, column := positionOfTry(t, p.Source)
		for _, check := range []struct {
			name string
			comp Compilation
		}{
			{"oak vet", New().WithSource(p.Name+".oak", p.Source).WithCodegenChecks()},
			{"a build", New().WithSource(p.Name+".oak", p.Source)},
		} {
			model, err := check.comp.Check().Get()
			var all []*diagnostic.Diagnostic
			var refusal *DiagnosticError
			switch {
			case err == nil:
				all = model.Diagnostics
			case errors.As(err, &refusal):
				all = refusal.Diagnostics
			default:
				t.Errorf("%s: %s stopped without a diagnostic: %v", p.Name, check.name, err)
				continue
			}
			var errs, here []*diagnostic.Diagnostic
			for _, d := range all {
				if d.Severity == diagnostic.SeverityError {
					errs = append(errs, d)
				}
				if atTheTry(d, line, column) {
					here = append(here, d)
				}
			}
			switch {
			case p.Other != "":
				// Refused where the cause is written, and the try adds
				// nothing.
				found := false
				for _, d := range errs {
					found = found || d.Code == p.Other
				}
				if !found || len(here) != 0 {
					t.Errorf("%s: %s: want %s and nothing at the try, got %v", p.Name, check.name, p.Other, saidBy(all))
				}
			case p.Refused == "":
				if len(errs) != 0 {
					t.Errorf("%s: %s refuses a program that propagates: %v", p.Name, check.name, saidBy(errs))
				}
				// No diagnostic stands at the try: the arms are the
				// lowering's, and a warning about one of them is a
				// warning about text the program did not write.
				for _, d := range here {
					t.Errorf("%s: %s reports %s at the try of a program that propagates: %s", p.Name, check.name, d.Code, d.Message)
				}
			default:
				if len(errs) != 1 || !atTheTry(errs[0], line, column) {
					t.Errorf("%s: %s: want one refusal, at the try (%d:%d), got %v", p.Name, check.name, line+1, column+1, saidBy(errs))
					continue
				}
				d := errs[0]
				if d.Code != p.Refused || !strings.HasPrefix(d.Message, "try") || !strings.Contains(d.Message, p.Says) {
					t.Errorf("%s: %s: want %s with %q, got %s %q", p.Name, check.name, p.Refused, p.Says, d.Code, d.Message)
				}
				for _, word := range generatedWords {
					if strings.Contains(d.Message, word) {
						t.Errorf("%s: %s: the refusal speaks of the match the lowering wrote (%q): %s", p.Name, check.name, word, d.Message)
					}
				}
			}
		}
		counts[p.Refused+p.Other]++
	}
	t.Logf("verdicts: %v", counts)
}

// TestATryThatPropagatesOnEveryLane runs a program of each kind of type a
// `try` propagates through, at each site, through the interpreter, the C
// backend and the native backend.
func TestATryThatPropagatesOnEveryLane(t *testing.T) {
	want := map[string]bool{
		"lib-result.function":                         true,
		"lib-option.literal":                          true,
		"lib-result-tail.declared-in-a-body":          true,
		"own-result-same.generic-instance":            true,
		"own-result-payloads-differ.function":         true,
		"own-option-none-first.literal":               true,
		"own-result-operand-of-another-name.function": true,
		// The arm the lowering writes for Err is the arm of another
		// instance here, and the program builds without a word about it.
		"own-result-indexed.generic-instance": true,
		"result-of-a-parameter.function":      true,
	}
	for _, p := range tryshapes.Programs() {
		if !want[p.Name] {
			continue
		}
		delete(want, p.Name)
		if p.Refused != "" || p.Other != "" {
			t.Errorf("%s: the table refuses the program", p.Name)
			continue
		}
		source := p.Source
		t.Run(p.Name, func(t *testing.T) {
			comp := func() Compilation { return New().WithSource("try.oak", source) }
			checkOnEveryLane(t, "try_"+strings.NewReplacer(".", "_", "-", "_").Replace(p.Name), comp, int64(p.Value), false)
		})
	}
	for name := range want {
		t.Errorf("%s: no such program is generated", name)
	}
}

// TestATryInAFunctionThatDoesNotPropagateNamesItsResult holds the
// lowering's refusal to what the function's result is written as: a `try`
// that stands in a function whose result is not spelled as one of the
// two is told what it is spelled as, and one in a function that does
// propagate, where the function's value is not made, is told where a
// `try` stands.
func TestATryInAFunctionThatDoesNotPropagateNamesItsResult(t *testing.T) {
	const source = `import(std)
half: (n: u32): Result[u32, u32] = n % 2 == 0 ? .Ok(n / 2) | .Err(n)
none: (n: u32) {
  q: u32 = try half(n)
}
scalar: (n: u32): u32 {
  literal := fn(m: u32): u64 {
    q: u32 = try half(m)
    u64(q)
  }
  inner: (m: u32): Result[u32, u32] {
    while m > 0 {
      q: u32 = try half(m)
    }
    .Ok(m)
  }
  q: u32 = try half(n)
  q
}
main: (): i32 = 0
`
	_, err := New().WithSource("results.oak", source).Check().Get()
	var refusal *DiagnosticError
	if !errors.As(err, &refusal) {
		t.Fatalf("want the refusals of the lowering, got %v", err)
	}
	want := []string{
		"the function declares no result, and a try propagates only from a function whose result is written Result[…] or Option[…]",
		"the function's result is written u64, and a try propagates only from a function whose result is written Result[…] or Option[…]",
		"propagate only in a block whose value is the function's Result or Option",
		"the function's result is written u32, and a try propagates only from a function whose result is written Result[…] or Option[…]",
	}
	if len(refusal.Diagnostics) != len(want) {
		t.Fatalf("want %d refusals, got %v", len(want), saidBy(refusal.Diagnostics))
	}
	for i, d := range refusal.Diagnostics {
		if d.Code != CodeTryShape || !strings.HasPrefix(d.Message, "try here does not return from the function: ") || !strings.Contains(d.Message, want[i]) {
			t.Errorf("refusal %d: want %s with %q, got %s %q", i+1, CodeTryShape, want[i], d.Code, d.Message)
		}
	}
}

// TestATryOverANameNothingDeclaresSaysWhatEveryUseSays holds a `try` whose
// operand, or whose function's result, is written with a name that no
// declaration of a type has. Such a name is no type: it is reported where
// it is written, and every use of it that needs the sum type says "ADT
// type Option not found" (OAK-T1002). Nothing is judged of it at the
// `try`, which says those words once, for the operand before the result,
// and never that a type that is not there "is not a sum type". Found by
// the sweep of the tree: a library file checked alone, without the file of
// its package that declares Result, was told so at each `try`.
func TestATryOverANameNothingDeclaresSaysWhatEveryUseSays(t *testing.T) {
	for _, row := range []struct{ name, source, missing string }{
		{"the operand and the result under one name", `half: (n: u32): Option[u32] = n % 2 == 0 ? .Some(n / 2) | .None
f: (n: u32): Option[u32] {
  q: u32 = try half(n)
  .Some(q + 1)
}
main: (): i32 = 42
`, "Option"},
		{"the operand", `Option[T]: type = | Some: T | None
half: (n: u32): Missing[u32] = n % 2 == 0 ? .Some(n / 2) | .None
f: (n: u32): Option[u32] {
  q: u32 = try half(n)
  .Some(q + 1)
}
main: (): i32 = 42
`, "Missing"},
		{"the result", `Outcome[A, E]: type = | Ok: A | Err: E
half: (n: u32): Outcome[u32, u32] = n % 2 == 0 ? .Ok(n / 2) | .Err(n)
f: (n: u32): Result[u32, u32] {
  q: u32 = try half(n)
  f(q)
}
main: (): i32 = 42
`, "Result"},
		{"the operand under one name and the result under another", `half: (n: u32): Missing[u32] = n % 2 == 0 ? .Some(n / 2) | .None
f: (n: u32): Option[u32] {
  q: u32 = try half(n)
  .Some(q + 1)
}
main: (): i32 = 42
`, "Missing"},
	} {
		t.Run(row.name, func(t *testing.T) {
			line, column := positionOfTry(t, row.source)
			for _, check := range []struct {
				name string
				comp Compilation
			}{
				{"oak vet", New().WithSource("undeclared.oak", row.source).WithCodegenChecks()},
				{"a build", New().WithSource("undeclared.oak", row.source)},
			} {
				_, err := check.comp.Check().Get()
				var refusal *DiagnosticError
				if !errors.As(err, &refusal) {
					t.Fatalf("%s: want a refusal with its diagnostics, got %v", check.name, err)
				}
				var here []*diagnostic.Diagnostic
				for _, d := range refusal.Diagnostics {
					if d.Code == "OAK-M0402" {
						t.Errorf("%s: the try judges a type that is not there: %s", check.name, d.Message)
					}
					if atTheTry(d, line, column) {
						here = append(here, d)
					}
				}
				want := "ADT type " + row.missing + " not found"
				if len(here) != 1 || here[0].Code != "OAK-T1002" || !strings.Contains(here[0].Message, want) {
					t.Errorf("%s: want OAK-T1002 %q once at the try, got %v of %v", check.name, want, saidBy(here), saidBy(refusal.Diagnostics))
				}
			}
		})
	}
}

// TestAnArmTheLoweringWroteIsNotReported holds the warnings of the
// pattern analysis off the arms of a lowered `try`, under each profile.
// The arm for Err of an indexed sum that excludes Err was reported as an
// arm to remove (OAK-T0203) in an instance of a generic function, and the
// strict profile refused the program for it; so was the arm of a `try`
// whose operand an enclosing arm has narrowed.
func TestAnArmTheLoweringWroteIsNotReported(t *testing.T) {
	cases := map[string]string{
		"an indexed sum in an instance": `Result[T]: type = | Ok: u32 => Result[u32] | Err: Bool => Result[Bool]
half: (n: u32): Result[u32] = .Ok(n / 2)
g[T]: (n: u32, also: T): Result[u32] {
  q: u32 = try half(n)
  .Ok(q + 1)
}
f: (n: u32): Result[u32] = g(n, u8(3))
main: (): i32 = f(82) ? | .Ok(v) => i32(u8_trunc_u32(v))
`,
		"an operand an enclosing arm narrowed": `Result[A, E]: type = | Ok: A | Err: E
f: (r: Result[u32, u32]): Result[u32, u32] {
  r ? | .Ok(seen) => {
    q: u32 = try r
    .Ok(q + seen - seen)
  } | .Err(e) => .Err(e)
}
main: (): i32 = f(.Ok(42)) ? | .Ok(v) => i32(u8_trunc_u32(v)) | .Err(e) => 1
`,
	}
	for name, source := range cases {
		for _, profile := range []string{"default", "strict"} {
			model, err := New().WithSource("arm.oak", source).WithProfile(profile).WithCodegenChecks().Check().Get()
			if err != nil {
				t.Errorf("%s, the %s profile: refused: %v", name, profile, err)
				continue
			}
			for _, d := range model.Diagnostics {
				if d.Code == "OAK-T0202" || d.Code == "OAK-T0203" {
					t.Errorf("%s, the %s profile: %s is reported for an arm the lowering wrote: %s", name, profile, d.Code, d.Message)
				}
			}
		}
		source := source
		t.Run(name, func(t *testing.T) {
			comp := func() Compilation { return New().WithSource("arm.oak", source) }
			checkOnEveryLane(t, "try_arm_"+strings.ReplaceAll(name, " ", "_"), comp, 42, false)
		})
	}
}
