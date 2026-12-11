package compiler

import (
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/ruledout"
)

// An arm that the pattern analysis rules out is semantically never: its
// type stays out of the join of the match and it is reported
// (docs/spec/35-pattern-analysis.md section 7). What stands in it is an
// expression of the program all the same, and every lane writes it. The
// type checker left it unread, so it was written as it is spelled: a
// name that nothing declares, a member of a library or the construction
// of a refinement stopped the C compiler in a program `oak vet` had
// accepted, and an operator was C's, with no trap on a zero divisor and
// no wrapping of a signed sum. The tests here hold the checker to reading
// such an arm as it reads any other.

// emittedFunction returns the C emitted for one function of a program,
// from its header comment to the brace that closes it.
func emittedFunction(t *testing.T, emitted, name string) string {
	t.Helper()
	marker := "// @identifier: " + name + "\n"
	start := strings.Index(emitted, marker)
	if start < 0 {
		t.Fatalf("the emitted C has no function %s", name)
	}
	rest := emitted[start+len(marker):]
	if end := strings.Index(rest, "\n}\n"); end >= 0 {
		rest = rest[:end+2]
	}
	return rest
}

// saidBy lists what a refusal says, each diagnostic as its code and its
// message, in order of the text.
func saidBy(diagnostics []*diagnostic.Diagnostic) []string {
	var said []string
	for _, d := range diagnostics {
		if d.Severity == diagnostic.SeverityError {
			said = append(said, d.Code+" "+d.Message)
		}
	}
	sort.Strings(said)
	return said
}

// refusedWith checks a program as `oak vet` does and returns what it is
// refused with, and nil for a program that is accepted.
func refusedWith(t *testing.T, comp Compilation) []string {
	t.Helper()
	_, err := comp.WithCodegenChecks().Check().Get()
	if err == nil {
		return nil
	}
	refusal, coded := err.(*DiagnosticError)
	if !coded {
		t.Fatalf("the check stopped without a diagnostic: %v", err)
	}
	return saidBy(refusal.Diagnostics)
}

// TestAnArmTheMatchRulesOutIsChecked holds it for the generated programs
// (internal/ruledout): each body in an arm that an enclosing arm's
// narrowing rules out, in one that reads its own binder there, in one
// that earlier arms cover, and in one for a variant the scrutinee's
// instance excludes, beside the same body in an arm the analysis keeps.
// A body that is refused in the arm the analysis keeps is refused in the
// others with what the control says, by the check and by the emitter. A
// body that is well typed is accepted with the arm reported, the C
// emitted for it has the form the checker's records give it, and the
// program gives its value.
func TestAnArmTheMatchRulesOutIsChecked(t *testing.T) {
	programs := ruledout.Programs()
	compilation := func(program ruledout.Program) Compilation {
		return New().WithSource(program.Name+".oak", program.Source)
	}
	controls := map[string][]string{}
	for _, program := range programs {
		if program.Control == program.Name {
			controls[program.Name] = refusedWith(t, compilation(program))
		}
	}
	for _, program := range programs {
		t.Run(program.Name, func(t *testing.T) {
			comp := compilation(program)
			said := refusedWith(t, comp)
			if program.Refused != "" {
				if said == nil {
					t.Fatalf("accepted; the body is refused with %s where the analysis keeps its arm\n%s", program.Refused, program.Source)
				}
				for _, line := range said {
					if !strings.HasPrefix(line, program.Refused+" ") {
						t.Errorf("refused with %q, want %s alone", line, program.Refused)
					}
				}
				if control := controls[program.Control]; strings.Join(said, "\n") != strings.Join(control, "\n") {
					t.Errorf("refused with\n  %s\nand the same body in an arm the analysis keeps with\n  %s", strings.Join(said, "\n  "), strings.Join(control, "\n  "))
				}
				if _, err := comp.EmitC().Get(); err == nil {
					t.Errorf("the check refuses the program and the emitter writes it")
				}
				return
			}
			if said != nil {
				t.Fatalf("refused: %s\n%s", strings.Join(said, "; "), program.Source)
			}
			model, err := comp.WithCodegenChecks().Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			reported := false
			for _, d := range model.Diagnostics {
				reported = reported || d.Code == program.Warning
			}
			if program.Warning != "" && !reported {
				// The row is about an arm the analysis rules out.
				t.Fatalf("the arm is not reported with %s: the analysis keeps it\n%s", program.Warning, program.Source)
			}
			emitted, err := comp.EmitC().Get()
			if err != nil {
				t.Fatalf("the check accepts the program and the emitter refuses it: %v", err)
			}
			if f := emittedFunction(t, emitted, "f"); !strings.Contains(f, program.Holds) {
				// The arm was written as it is spelled, or a pass before
				// the emitter took the body apart and the row holds
				// nothing.
				t.Fatalf("the C emitted for f does not hold %q:\n%s", program.Holds, f)
			}
			if testing.Short() {
				return
			}
			if _, code, abnormal := buildAndRunFrom(t, "ruledout", comp); abnormal || code != program.Value%256 {
				t.Fatalf("the program exits %d (abnormally: %t), want %d\n%s", code, abnormal, program.Value%256, program.Source)
			}
		})
	}
}

// armTheWarningMisnames is a function whose inner match has an arm the
// analysis ruled out while the narrowing was kept across an assignment,
// and that runs: the scrutinee is assigned after the enclosing arm
// matched it. checkedArm is the same body in the enclosing arm.
const (
	armTheWarningMisnames = `Opt: type = None | Some: u32
f: (seed: Opt, a: PARAMETER, b: PARAMETER): PARAMETER {
  o: Opt = seed
  o ? .Some(i) => {
    o = .None
    o ? .Some(j) => KEPT | .None => BODY
  } | .None => KEPT
}
main: (): i32 = i32(u8_trunc_u32(RESULT))
`
	checkedArm = `Opt: type = None | Some: u32
f: (seed: Opt, a: PARAMETER, b: PARAMETER): PARAMETER {
  o: Opt = seed
  o ? .Some(i) => BODY | .None => KEPT
}
main: (): i32 = i32(u8_trunc_u32(RESULT))
`
)

// TestAnArmTheWarningMisnamesRunsAsChecked holds the operators of an arm
// that the analysis ruled out and that ran all the same to what they are
// in an arm it keeps. The narrowing of a scrutinee survived an assignment
// to it (narrowing_test.go), so the arm for the constructor that was
// assigned was reported as impossible and was the one taken. Left unread,
// its division
// was C's: with a zero divisor the program gave 0 at one optimization
// level, 1 at the others and a trap natively, and a sanitized build
// reported undefined behavior, where the checked division traps.
func TestAnArmTheWarningMisnamesRunsAsChecked(t *testing.T) {
	if testing.Short() {
		t.Skip("builds and runs programs")
	}
	for _, row := range []struct {
		name, parameter, body, arguments, result string
		holds                                    string
	}{
		{name: "division by zero", parameter: "u32", body: "a / b", arguments: "40, 0", result: "CALL", holds: "oak_div_u32("},
		{name: "remainder by zero", parameter: "u32", body: "a % b", arguments: "40, 0", result: "CALL", holds: "oak_rem_u32("},
		{name: "shift past the width", parameter: "u32", body: "a << b", arguments: "40, 40", result: "CALL", holds: "oak_shl_u32("},
		{name: "signed sum past the maximum", parameter: "i32", body: "a + b", arguments: "2147483647, 1", result: "u32_bits_i32(CALL)", holds: "oak_add_i32("},
		{name: "signed product past the maximum", parameter: "i32", body: "a * b", arguments: "2147483647, 2", result: "u32_bits_i32(CALL)", holds: "oak_mul_i32("},
		{name: "signed quotient past the maximum", parameter: "i32", body: "a / b", arguments: "-2147483647 - 1, -1", result: "u32_bits_i32(CALL)", holds: "oak_div_i32("},
	} {
		t.Run(row.name, func(t *testing.T) {
			source := func(shape string) string {
				result := strings.ReplaceAll(row.result, "CALL", "f(.Some(1), "+row.arguments+")")
				return strings.NewReplacer("PARAMETER", row.parameter, "BODY", row.body, "KEPT", row.parameter+"(7)", "RESULT", result).Replace(shape)
			}
			type outcome struct {
				code     int
				abnormal bool
			}
			run := func(shape string) outcome {
				comp := New().WithSource("arm.oak", source(shape))
				emitted, err := comp.EmitC().Get()
				if err != nil {
					t.Fatalf("%v\n%s", err, source(shape))
				}
				if f := emittedFunction(t, emitted, "f"); !strings.Contains(f, row.holds) {
					t.Fatalf("the C emitted for f does not hold %q:\n%s", row.holds, f)
				}
				_, code, abnormal := buildAndRunFrom(t, "arm", comp)
				return outcome{code, abnormal}
			}
			if got, want := run(armTheWarningMisnames), run(checkedArm); got != want {
				t.Fatalf("the arm that runs exits %d (abnormally: %t), and the same body in an arm the analysis keeps %d (abnormally: %t)\n%s", got.code, got.abnormal, want.code, want.abnormal, source(armTheWarningMisnames))
			}
		})
	}
}

// TestAnArmOfAnotherInstanceIsLeftToIt holds an arm for a variant the
// instance's indices exclude. The template writes it for the instance
// that has the variant, where its body is typed by the variant's result;
// in the instance that excludes it the body is read for the errors every
// instance reports, but is not held to that instance's result: at this
// instance's types the body of `.Flag(b) => b` would be a Bool for a
// u32. The evaluator below is accepted and gives its value.
func TestAnArmOfAnotherInstanceIsLeftToIt(t *testing.T) {
	const source = `Expr[T]: type =
  | Int: u32   => Expr[u32]
  | Flag: Bool => Expr[Bool]
  | Id: T      => Expr[T]
eval[T]: (e: Expr[T]): T = e ? .Int(k) => k | .Flag(b) => b | .Id(x) => x
main: (): i32 {
  e: Expr[u32] = .Int(40)
  flag: Expr[Bool] = .Flag(true)
  i32(u8_trunc_u32(eval[u32](e))) + (eval[Bool](flag) ? 2 | 0)
}
`
	comp := New().WithSource("evaluator.oak", source)
	if said := refusedWith(t, comp); said != nil {
		t.Fatalf("refused: %s", strings.Join(said, "; "))
	}
	if testing.Short() {
		return
	}
	if _, code, abnormal := buildAndRunFrom(t, "evaluator", comp); abnormal || code != 42 {
		t.Fatalf("the evaluator exits %d (abnormally: %t), want 42", code, abnormal)
	}
}

// TestAnArmOfAnotherInstanceIsChecked holds that an arm for a variant
// the instance's indices exclude is read in that instance too, for the
// errors every instance reports: a name nothing declares, a constructor
// no sum type declares, and a payload of the wrong type. The arm's type
// belongs to the instance that has the variant, so a body that is a
// value of that instance's type is not refused here.
func TestAnArmOfAnotherInstanceIsChecked(t *testing.T) {
	const declarations = `Expr[T]: type =
  | Int: u32   => Expr[u32]
  | Flag: Bool => Expr[Bool]
  | Id: T      => Expr[T]
`
	for _, row := range []struct{ name, body, refused string }{
		{name: "an undeclared call", body: ".Flag(b) => nothing_declares_this(b)", refused: "OAK-T1001"},
		{name: "an undeclared constructor", body: ".Flag(b) => .Bogus(b)", refused: "cannot infer ADT type"},
		{name: "a payload of the wrong type", body: ".Flag(b) => .Int(b)", refused: "OAK-T1101"},
		{name: "a body of the instance that has the variant", body: ".Flag(b) => b"},
		{name: "a body of this instance", body: ".Flag(b) => u32(7)"},
	} {
		t.Run(row.name, func(t *testing.T) {
			source := declarations + "eval[T]: (e: Expr[T]): T = e ? .Int(k) => k | " + row.body + " | .Id(x) => x\n" +
				"main: (): i32 {\n  e: Expr[u32] = .Int(40)\n  i32(u8_trunc_u32(eval[u32](e)))\n}\n"
			comp := New().WithSource("excluded.oak", source)
			said := refusedWith(t, comp)
			if row.refused == "" {
				if said != nil {
					t.Fatalf("refused: %s\n%s", strings.Join(said, "; "), source)
				}
				return
			}
			if said == nil {
				t.Fatalf("accepted; the body is refused with %s where the checker reads the arm\n%s", row.refused, source)
			}
			for _, line := range said {
				if !strings.Contains(line, row.refused) {
					t.Errorf("refused with %q, want %s", line, row.refused)
				}
			}
		})
	}
}

// TestAMatchOfArmsThatAreAllRuledOut holds a match no arm of which
// counts. Over an instance of an indexed sum type that has no variant,
// coverage is vacuous (docs/spec/35-pattern-analysis.md section 6) and an
// arm written for the excluded variant is impossible, so the match has
// the type never. Its arm is checked all the same: against the type of
// the position where one types the match, in statement position where
// the match is a statement, and with no expected type where nothing
// types it.
func TestAMatchOfArmsThatAreAllRuledOut(t *testing.T) {
	const only = "Only[T]: type = | A: u32 => Only[u32]\n"
	for _, row := range []struct{ name, function, refused, holds string }{
		{name: "typed by the result", holds: "oak_div_u32(",
			function: "f: (e: Only[Bool], k: u32): u32 = e ? .A(j) => j / k\n"},
		{name: "typed by the result, a name that nothing declares", refused: "OAK-T1001",
			function: "f: (e: Only[Bool], k: u32): u32 = e ? .A(j) => nothing_declares_this(j) + k\n"},
		{name: "a statement", holds: "oak_div_u32(",
			function: "f: (e: Only[Bool], k: u32): u32 {\n  n: u32 = k\n  e ? .A(j) => { n = n / j }\n  n\n}\n"},
		{name: "a statement, a name that nothing declares", refused: "OAK-T1001",
			function: "f: (e: Only[Bool], k: u32): u32 {\n  n: u32 = k\n  e ? .A(j) => { n = nothing_declares_this(j) }\n  n\n}\n"},
		{name: "typed by nothing, a name that nothing declares", refused: "OAK-T1001",
			function: "f: (e: Only[Bool], k: u32): u32 {\n  x := e ? .A(j) => nothing_declares_this(j) + k\n  u32(7)\n}\n"},
	} {
		t.Run(row.name, func(t *testing.T) {
			source := only + row.function + "main: (): i32 = 42\n"
			comp := New().WithSource("alone.oak", source)
			said := refusedWith(t, comp)
			if row.refused != "" {
				if said == nil {
					t.Fatalf("accepted; the body is refused with %s in any arm\n%s", row.refused, source)
				}
				for _, line := range said {
					if !strings.HasPrefix(line, row.refused+" ") {
						t.Errorf("refused with %q, want %s alone", line, row.refused)
					}
				}
				return
			}
			if said != nil {
				t.Fatalf("refused: %s\n%s", strings.Join(said, "; "), source)
			}
			emitted, err := comp.EmitC().Get()
			if err != nil {
				t.Fatalf("the check accepts the program and the emitter refuses it: %v", err)
			}
			if f := emittedFunction(t, emitted, "f"); !strings.Contains(f, row.holds) {
				t.Fatalf("the C emitted for f does not hold %q:\n%s", row.holds, f)
			}
			if testing.Short() {
				return
			}
			if _, code, abnormal := buildAndRunFrom(t, "alone", comp); abnormal || code != 42 {
				t.Fatalf("the program exits %d (abnormally: %t), want 42", code, abnormal)
			}
		})
	}
}
