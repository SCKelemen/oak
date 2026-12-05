package compiler

import (
	"errors"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/tryshapes"
	"github.com/SCKelemen/oak/modules"
)

// A `try` means in a package what it means in one file (library request
// D86).
//
// The lowering of a `try` reads the name at the head of the function's
// result, `Result[…]` or `Option[…]` (docs/spec/10-syntax.md section 2d),
// and it runs after the module pass, which gives every member of a
// package that is not the root an internal name. The lowering compared
// the identifier's text, so the package's own `Result` was that name in
// the root and no name it knew anywhere else: one text was accepted as
// one file and refused (OAK-M0401) in a package, in a module nested in a
// file, and in a root that imports the type, and where the root refuses
// it with the checker's code (OAK-M0402) the other placements refused it
// with the lowering's, in another phase. The reading of a protocol's
// fallible transition took the same name the same way.
//
// The tests here hold the programs of internal/tryshapes, each in its
// placements, to the verdict the table gives the program as one file: the
// same code, once, at the `try`, in the same words but for the package a
// type is printed under; the same value on every lane.

// placedQualifier is how a diagnostic prints the package that holds a
// placed program's types before the name of one of them.
const placedQualifier = "example.com/placed/m."

// placedTry is the file of a module that holds the program's `try`, and
// where the `try` stands in it.
func placedTry(t *testing.T, m tryshapes.Module) (file string, line, column int) {
	t.Helper()
	for path, text := range m.Files {
		if strings.HasSuffix(path, ".oak") && strings.Contains(text, "try ") {
			line, column = positionOfTry(t, text)
			return path, line, column
		}
	}
	t.Fatalf("%s: no file of the module holds a try", m.Name)
	return "", 0, 0
}

// placedVerdict is what a build says of a module: "accepted" where it
// emits C, or the phase and the codes of its refusal.
func placedVerdict(t *testing.T, root string) string {
	t.Helper()
	_, err := New().WithPackageDir(root).EmitC().Get()
	if err == nil {
		return "accepted"
	}
	var refusal *DiagnosticError
	if !errors.As(err, &refusal) {
		return "stopped: " + strings.SplitN(err.Error(), "\n", 2)[0]
	}
	seen := map[string]bool{}
	var codes []string
	for _, d := range refusal.Diagnostics {
		if d != nil && !seen[d.Code] {
			seen[d.Code] = true
			codes = append(codes, d.Code)
		}
	}
	sort.Strings(codes)
	return refusal.Phase + ": " + strings.Join(codes, " ")
}

// TestATryMeansInAPackageWhatItMeansInOneFile holds every program of the
// table, in every placement, to the program's verdict: on the check `oak
// vet` makes and on the one a build makes, and to the verdict of its own
// root on what a build emits.
func TestATryMeansInAPackageWhatItMeansInOneFile(t *testing.T) {
	reference := map[string]string{}
	byPlacement := map[string]int{}
	for _, m := range tryshapes.Placed() {
		root := writeModule(t, m.Files)
		file, line, column := placedTry(t, m)
		byPlacement[m.Placement]++

		verdict := placedVerdict(t, root)
		if m.Placement == "root" {
			reference[m.Program] = verdict
		} else if want := reference[m.Program]; verdict != want {
			t.Errorf("%s: a build says %q in the root and %q here", m.Name, want, verdict)
		}
		if accepted := m.Refused == "" && m.Other == ""; accepted != (verdict == "accepted") {
			t.Errorf("%s: a build says %q, and the table has the program accepted: %v", m.Name, verdict, accepted)
		}

		for _, check := range []struct {
			name string
			comp Compilation
		}{
			{"oak vet", New().WithPackageDir(root).WithCodegenChecks()},
			{"a build", New().WithPackageDir(root)},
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
				t.Errorf("%s: %s stopped without a diagnostic: %v", m.Name, check.name, err)
				continue
			}
			var errs, here []*diagnostic.Diagnostic
			for _, d := range all {
				if d.Severity == diagnostic.SeverityError {
					errs = append(errs, d)
				}
				if atTheTry(d, line, column) && (d.File == "" || strings.HasSuffix(d.File, file)) {
					here = append(here, d)
				}
			}
			switch {
			case m.Other != "":
				// Refused where the cause is written, and the try adds
				// nothing.
				found := false
				for _, d := range errs {
					found = found || d.Code == m.Other
				}
				if !found || len(here) != 0 {
					t.Errorf("%s: %s: want %s and nothing at the try, got %v", m.Name, check.name, m.Other, saidBy(all))
				}
			case m.Refused == "":
				if len(errs) != 0 {
					t.Errorf("%s: %s refuses a program that propagates: %v", m.Name, check.name, saidBy(errs))
				}
				for _, d := range here {
					t.Errorf("%s: %s reports %s at the try of a program that propagates: %s", m.Name, check.name, d.Code, d.Message)
				}
			default:
				if len(errs) != 1 || len(here) != 1 || here[0] != errs[0] {
					t.Errorf("%s: %s: want one refusal, at the try (%s:%d:%d), got %v", m.Name, check.name, file, line+1, column+1, saidBy(errs))
					continue
				}
				d := errs[0]
				// The words are the root's, but for the package a type
				// of the program is printed under where another package
				// declares it. A diagnostic holds the internal name
				// until it is printed (modules.DemangleText).
				said := strings.ReplaceAll(modules.DemangleText(d.Message), placedQualifier, "")
				if d.Code != m.Refused || !strings.HasPrefix(said, "try") || !strings.Contains(said, m.Says) {
					t.Errorf("%s: %s: want %s with %q, got %s %q", m.Name, check.name, m.Refused, m.Says, d.Code, d.Message)
				}
				for _, word := range generatedWords {
					if strings.Contains(d.Message, word) {
						t.Errorf("%s: %s: the refusal speaks of the match the lowering wrote (%q): %s", m.Name, check.name, word, d.Message)
					}
				}
			}
		}
	}
	for _, placement := range tryshapes.Placements {
		if byPlacement[placement] == 0 {
			t.Errorf("no module is placed as %s", placement)
		}
	}
	t.Logf("modules by placement: %v", byPlacement)
}

// TestATryInAPackagePropagatesOnEveryLane runs a program that propagates,
// in each placement that gives its type an internal name, through the
// interpreter, the C backend and the native backend.
func TestATryInAPackagePropagatesOnEveryLane(t *testing.T) {
	want := map[string]bool{
		"own-result-same.function.package":                               true,
		"own-result-same.function.nested-module":                         true,
		"own-result-same.function.types-imported-selectively":            true,
		"own-result-same.function.types-opened":                          true,
		"own-result-same.function.types-qualified":                       true,
		"own-option-none-first.literal.nested-module":                    true,
		"own-result-payloads-differ.declared-in-a-body.package":          true,
		"own-result-indexed.generic-instance.types-opened":               true,
		"result-of-a-parameter.function.types-imported-selectively":      true,
		"own-result-operand-of-another-name.function.types-qualified":    true,
		"lib-result.function.nested-module":                              true,
		"lib-option.literal.package":                                     true,
		"own-option-same.generic-instance.root-beside-a-package":         true,
		"own-result-parameters-swapped.declared-in-a-body.nested-module": true,
	}
	for _, m := range tryshapes.Placed() {
		if !want[m.Name] {
			continue
		}
		delete(want, m.Name)
		if m.Refused != "" || m.Other != "" {
			t.Errorf("%s: the table refuses the program", m.Name)
			continue
		}
		m := m
		t.Run(m.Name, func(t *testing.T) {
			root := writeModule(t, m.Files)
			comp := func() Compilation { return New().WithPackageDir(root) }
			checkOnEveryLane(t, "try_"+strings.NewReplacer(".", "_", "-", "_").Replace(m.Name), comp, int64(m.Value), false)
		})
	}
	for name := range want {
		t.Errorf("%s: no such module is generated", name)
	}
}

// TestAFallibleTransitionMeansInAPackageWhatItMeansInOneFile holds a
// protocol's fallible transition (docs/spec/112-protocols.md section 5a)
// to the same: over the program's own Result and over the library's, alone
// and under a `try` that re-raises the handle, a build accepts it in every
// placement and it gives its value on every lane.
func TestAFallibleTransitionMeansInAPackageWhatItMeansInOneFile(t *testing.T) {
	for _, m := range tryshapes.Transitions() {
		m := m
		t.Run(m.Name, func(t *testing.T) {
			root := writeModule(t, m.Files)
			if _, err := New().WithPackageDir(root).WithCodegenChecks().Check().Get(); err != nil {
				t.Fatalf("oak vet refuses the transition: %v", err)
			}
			comp := func() Compilation { return New().WithPackageDir(root) }
			checkOnEveryLane(t, "transition_"+strings.NewReplacer(".", "_", "-", "_").Replace(m.Name), comp, int64(m.Value), false)
		})
	}
}

// TestATryBesideARootThatDeclaresTheName holds the second face of the
// reading: a package that binds nothing under `Result`, or binds a type
// parameter under it, beside a root that declares a `Result`. The module
// pass gives such an identifier of the package a spelling of its own, so
// that it does not name the root's declaration (docs/spec/83-modules.md
// section 3.4), and the lowering read that spelling as no `Result`: the
// `try` was refused as one that does not return from the function
// (OAK-M0401, "the function's result is written Result[u32, u32], and a
// try propagates only from a function whose result is written
// Result[…]"), where the same text as one file is told that nothing
// declares the name, or that a type parameter takes no arguments. What a
// package's text is told does not depend on what the root declares.
func TestATryBesideARootThatDeclaresTheName(t *testing.T) {
	const rootsOwn = `package main

import("example.com/beside/m")

Result[A, E]: type = | Ok: A | Err: E
own: (n: u32): Result[u32, u32] = .Ok(n)
main: (): i32 = m.run()
`
	for _, c := range []struct {
		name, text string
		codes      []string
	}{
		{"a name nothing in the package declares", `g: (n: u32): Result[u32, u32] = .Ok(n)
f: (n: u32): Result[u32, u32] {
  q: u32 = try g(n)
  .Ok(q)
}
`, []string{"OAK-T1002"}},
		{"a type parameter under the name", `Outcome[A, E]: type = | Ok: A | Err: E
half: (n: u32): Outcome[u32, u32] = n % 2 == 0 ? .Ok(n / 2) | .Err(n)
wrap[Result]: (v: Result, n: u32): Result[u32] {
  q: u32 = try half(n)
  v
}
`, []string{"OAK-T1004"}},
	} {
		t.Run(c.name, func(t *testing.T) {
			said := func(err error) []string {
				var refusal *DiagnosticError
				if !errors.As(err, &refusal) {
					t.Fatalf("want a refusal with diagnostics, got %v", err)
				}
				seen := map[string]bool{}
				var codes []string
				for _, d := range refusal.Diagnostics {
					if d.Severity == diagnostic.SeverityError && !seen[d.Code] {
						seen[d.Code] = true
						codes = append(codes, d.Code)
					}
				}
				sort.Strings(codes)
				return codes
			}
			_, alone := New().WithSource("alone.oak", c.text+"main: (): i32 = 42\n").WithCodegenChecks().Check().Get()
			root := writeModule(t, map[string]string{
				"oak.mod":  "module example.com/beside\noak 0.1.0\n",
				"main.oak": rootsOwn,
				"m/m.oak":  "package m\n\n" + c.text + "pub run: (): i32 = 42\n",
			})
			_, beside := New().WithPackageDir(root).WithCodegenChecks().Check().Get()
			one, placed := said(alone), said(beside)
			if strings.Join(one, " ") != strings.Join(c.codes, " ") || strings.Join(placed, " ") != strings.Join(c.codes, " ") {
				t.Errorf("as one file %v, in a package beside a root that declares Result %v; want %v in both", one, placed, c.codes)
			}
		})
	}
}
