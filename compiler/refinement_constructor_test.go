package compiler

import (
	"errors"
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/typechecker"
)

// The construction `Name(v)` of a refinement is checked: the value is
// returned if the predicate holds and the program traps otherwise
// (docs/spec/20-types.md section 12). A program may name a refinement like
// a builtin type, `u8: type = u16 where value < 300`, and `u8(300)` is then
// that construction and no conversion. What a call is, the checker says
// (ast.CallRefinement); its spelling does not.
//
// The evaluation of top-level initializers (codegen/global_folds.go) writes
// a constructor of a fixed-width integer type over one literal as the
// program wrote it, since the builtin conversion of a literal the checker
// held to the type's range is exact. For a while it read that constructor
// by its name. A refinement named like a builtin, over a literal or a
// negated literal, was then written as it stood: the predicate was not
// asked where the initializer is evaluated, so a binding outside it was
// accepted by `oak vet` and went to the C compiler as a call in a static
// initializer, which the C compiler refused, and one inside it did the
// same wherever the checker had not discharged the predicate itself
// (`i8(-2)` under `value > -3`), a program that built before
// (docs/notes/library-language-requests-2026-11.md, D53).
//
// These tests hold the construction at every integer width, for a
// refinement named like a builtin and for one with a name of its own, over
// a literal, a negated literal and an operator between literals, inside the
// predicate and outside it, in a top-level initializer and in a function.

// constructedBase is an integer type a refinement is declared over, with the
// builtin name the test gives the refinement that is named like a builtin.
type constructedBase struct {
	base, like string
	signed     bool
}

// Every one of the nine names the evaluation writes as it stands is the
// name of a refinement here, over another width.
var constructedBases = []constructedBase{
	{"u8", "u16", false}, {"u16", "u8", false}, {"u32", "u64", false}, {"u64", "u128", false}, {"u128", "u32", false},
	{"i8", "i16", true}, {"i16", "i8", true}, {"i32", "i64", true}, {"i64", "i32", true},
}

// constructionArgument is one way to write the argument of the construction,
// with a value inside the predicate and one outside it. Both fit every
// base: the predicate keeps what is under 100, and above -100 where the
// base is signed.
type constructionArgument struct {
	name, inside, outside string
	insideValue           string
	signedOnly            bool
}

var constructionArguments = []constructionArgument{
	{"a_literal", "42", "120", "42", false},
	{"a_negated_literal", "-42", "-120", "-42", true},
	{"an_operator_between_literals", "40 + 2", "60 + 60", "42", false},
}

func (b constructedBase) predicate() string {
	if b.signed {
		return "value > -100 && value < 100"
	}
	return "value < 100"
}

func (b constructedBase) arguments() []constructionArgument {
	var out []constructionArgument
	for _, argument := range constructionArguments {
		if !argument.signedOnly || b.signed {
			out = append(out, argument)
		}
	}
	return out
}

// constructedNames gives the two names a refinement of the base is declared
// under: a builtin type's and one of its own.
func (b constructedBase) names() []struct{ kind, name string } {
	return []struct{ kind, name string }{{"named_like_a_builtin", b.like}, {"with_a_name_of_its_own", "Small"}}
}

// A construction inside the predicate gives its value on every lane: in a
// top-level initializer where the refinement is named like a builtin (one
// with a name of its own is no constant initializer, below), and in a
// function under either name.
func TestARefinementConstructionInsideItsPredicateHasItsValue(t *testing.T) {
	for _, base := range constructedBases {
		for _, named := range base.names() {
			for _, place := range []string{"initializer", "function"} {
				if place == "initializer" && named.name == "Small" {
					continue
				}
				t.Run(base.base+"/"+named.kind+"/"+place, func(t *testing.T) {
					var source, holds strings.Builder
					fmt.Fprintf(&source, "%s: type = %s where %s\n", named.name, base.base, base.predicate())
					for i, argument := range base.arguments() {
						if place == "initializer" {
							fmt.Fprintf(&source, "g%d := %s(%s)\n", i, named.name, argument.inside)
							fmt.Fprintf(&holds, " && g%d == %s", i, argument.insideValue)
						} else {
							fmt.Fprintf(&source, "f%d: (): %s = %s(%s)\n", i, base.base, named.name, argument.inside)
							fmt.Fprintf(&holds, " && f%d() == %s", i, argument.insideValue)
						}
					}
					fmt.Fprintf(&source, "main: (): i32 = true%s ? 42 | 7\n", holds.String())
					comp := func() Compilation { return New().WithSource("inside.oak", source.String()) }
					if _, err := comp().WithCodegenChecks().Check().Get(); err != nil {
						t.Fatalf("a check for vet: %v\n%s", err, source.String())
					}
					checkOnEveryLane(t, "refinement_inside_"+base.base+"_"+named.kind+"_"+place, comp, 42, false)
				})
			}
		}
	}
}

// A construction outside the predicate, in a top-level initializer of a
// refinement named like a builtin, has no value: the binding is refused
// with the same lines by a check for `oak vet`, by a build and by a native
// build, one diagnostic for each binding, at the binding.
func TestARefinementConstructionOutsideItsPredicateIsNoInitializer(t *testing.T) {
	for _, base := range constructedBases {
		t.Run(base.base, func(t *testing.T) {
			var source strings.Builder
			fmt.Fprintf(&source, "%s: type = %s where %s\n", base.like, base.base, base.predicate())
			var want []string
			for i, argument := range base.arguments() {
				fmt.Fprintf(&source, "g%d := %s(%s)\n", i, base.like, argument.outside)
				want = append(want, fmt.Sprintf("global initializer %s(%s) does not fold: assertion failed", base.like, spelledArgument(argument.outside)))
			}
			source.WriteString("main: (): i32 = 42\n")
			comp := func() Compilation { return New().WithSource("outside.oak", source.String()) }
			said := refusedAlike(t, comp)
			if said == nil {
				return
			}
			if len(said.Diagnostics) != len(want) {
				t.Fatalf("%d diagnostics, want %d:\n%v", len(said.Diagnostics), len(want), said)
			}
			for i, d := range said.Diagnostics {
				if d.Code != typechecker.CodeGlobalInitializerNotConstant || d.Severity != diagnostic.SeverityError {
					t.Errorf("%s of severity %s, want an error %s", d.Code, d.Severity, typechecker.CodeGlobalInitializerNotConstant)
				}
				if line, column := int(d.Range.Start.Line)+1, int(d.Range.Start.Character)+1; line != i+2 || column != 1 {
					t.Errorf("g%d: at %d:%d, want the binding's place, %d:1", i, line, column, i+2)
				}
				if d.Title != want[i] {
					t.Errorf("g%d says\n  %s\nwant\n  %s", i, d.Title, want[i])
				}
			}
			if text := said.Error(); !strings.Contains(text, "it traps where a program evaluates it") {
				t.Errorf("the refusal does not say that the construction traps:\n%s", text)
			}
		})
	}
}

// A construction of a refinement with a name of its own is a call, and no
// constant initializer, inside its predicate or outside it: the binding is
// refused with the same lines by the three, and told that the call runs
// when the program does.
func TestARefinementConstructionUnderItsOwnNameIsNoConstantInitializer(t *testing.T) {
	for _, base := range constructedBases {
		t.Run(base.base, func(t *testing.T) {
			var source strings.Builder
			fmt.Fprintf(&source, "Small: type = %s where %s\n", base.base, base.predicate())
			count := 0
			for _, argument := range base.arguments() {
				fmt.Fprintf(&source, "g%d := Small(%s)\n", count, argument.inside)
				fmt.Fprintf(&source, "g%d := Small(%s)\n", count+1, argument.outside)
				count += 2
			}
			source.WriteString("main: (): i32 = 42\n")
			comp := func() Compilation { return New().WithSource("own.oak", source.String()) }
			said := refusedAlike(t, comp)
			if said == nil {
				return
			}
			if len(said.Diagnostics) != count {
				t.Fatalf("%d diagnostics, want %d:\n%v", len(said.Diagnostics), count, said)
			}
			for i, d := range said.Diagnostics {
				if want := fmt.Sprintf("global g%d has an initializer that is not a compile-time constant", i); d.Code != typechecker.CodeGlobalInitializerNotConstant || d.Title != want {
					t.Errorf("g%d: %s %q, want %s %q", i, d.Code, d.Title, typechecker.CodeGlobalInitializerNotConstant, want)
				}
			}
			if text := said.Error(); !strings.Contains(text, "the initializer calls Small, and a call runs when the program does") {
				t.Errorf("the refusal does not say what the initializer calls:\n%s", text)
			}
		})
	}
}

// A construction outside the predicate in a function is accepted where the
// program is checked and traps where it is evaluated, on every lane, under
// either name.
func TestARefinementConstructionOutsideItsPredicateTrapsInAFunction(t *testing.T) {
	for _, base := range constructedBases {
		for _, named := range base.names() {
			for _, argument := range base.arguments() {
				name := base.base + "/" + named.kind + "/" + argument.name
				t.Run(name, func(t *testing.T) {
					t.Parallel()
					source := fmt.Sprintf("%s: type = %s where %s\nf: (): %s = %s(%s)\nmain: (): i32 = f() == 0 ? 1 | 2\n",
						named.name, base.base, base.predicate(), base.base, named.name, argument.outside)
					comp := func() Compilation { return New().WithSource("traps.oak", source) }
					if _, err := comp().WithCodegenChecks().Check().Get(); err != nil {
						t.Fatalf("a check for vet: %v\n%s", err, source)
					}
					label := strings.NewReplacer("/", "_").Replace(name)
					t.Run("interpreter", func(t *testing.T) {
						if said := interpreterStops(t, comp()); !strings.Contains(said, "assertion failed") {
							t.Errorf("the interpreter says %q, want a failed assertion", said)
						}
					})
					t.Run("c", func(t *testing.T) {
						if _, code, abnormal := buildAndRunFrom(t, "refinement_traps_"+label, comp()); !abnormal {
							t.Errorf("compiled exit=%d, want a trap", code)
						}
					})
					t.Run("native", func(t *testing.T) {
						if code, abnormal := buildNativeAndRun(t, "refinement_traps_"+label+"_native", comp()); !abnormal {
							t.Errorf("native exit=%d, want a trap", code)
						}
					})
				})
			}
		}
	}
}

// spelledArgument is the argument of a construction as a refusal spells it:
// a negated literal and an operator stand in parentheses.
func spelledArgument(argument string) string {
	switch {
	case strings.HasPrefix(argument, "-"):
		return "(" + argument + ")"
	case strings.Contains(argument, " + "):
		return "(" + argument + ")"
	}
	return argument
}

// refusedAlike holds that a check for `oak vet`, a build and a native
// build refuse comp's program in the phase of values and in the same
// words, and returns the refusal, or nil where a lane accepted the program.
func refusedAlike(t *testing.T, comp func() Compilation) *DiagnosticError {
	t.Helper()
	var first *DiagnosticError
	for _, lane := range []struct {
		name  string
		check func() error
	}{
		{"a check for vet", func() error { _, err := comp().WithCodegenChecks().Check().Get(); return err }},
		{"a build", func() error { _, err := comp().EmitC().Get(); return err }},
		{"a native build", func() error {
			_, err := comp().WithNativeBodies().EmitNative(HostObjectFormat()).Get()
			return err
		}},
	} {
		err := lane.check()
		var refusal *DiagnosticError
		if err == nil || !errors.As(err, &refusal) {
			t.Errorf("%s: want the binding refused with a diagnostic, got %v", lane.name, err)
			return nil
		}
		if refusal.Phase != valueTypesPhase {
			t.Errorf("%s refuses in the phase %q, want %q:\n%v", lane.name, refusal.Phase, valueTypesPhase, err)
		}
		if first == nil {
			first = refusal
		} else if refusal.Error() != first.Error() {
			t.Errorf("%s says\n%s\nand a check for vet says\n%s", lane.name, refusal.Error(), first.Error())
		}
	}
	return first
}
