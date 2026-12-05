package compiler

import (
	"errors"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/deriveresults"
)

// A derive's request is held to the declaration its result names
// (library request D87).
//
// Three derives take a type from the result of their request
// (docs/spec/83-modules.md section 6.6): `derive.compare` writes its
// `Ordering` into the function it generates, `derive.test_decode` its
// `Option`, and `derive.format` returns the strings library's
// `TextError`. The module pass has resolved the name in the scope of the
// request, as the checker resolves a type written there, and each derive
// read it by its text instead:
//
//   - the `Ordering` was the one whose internal name sorts first among
//     those of every package, so a package with an `Ordering` of its own
//     was refused (OAK-M0202) as soon as the root, or a package whose
//     path sorts before its own, declared one too, and so was the root's
//     request over the library's beside a package whose path begins with
//     a digit;
//   - the `Option` was the text `Option`, which a package's own is in the
//     root and nowhere else, so a request the root is given was refused
//     in a package;
//   - the `TextError` was any declaration under the name, and for the
//     program's own the function the derive wrote, which returns the
//     library's, was refused as returning another type than its signature
//     says (OAK-T1101), in every placement.
//
// The tests here hold the modules of internal/deriveresults: every row of
// each of the three, with its packages as directories and as modules
// nested in one file, under a module path whose packages sort after a
// name of the root and under one whose packages sort before it.

// numberedHelper is the name of a helper generated for a second
// declaration of one type: the type's helper and a number.
var numberedHelper = regexp.MustCompile(`__derive_(?:compare|test_decode)_[A-Za-z0-9_]*[A-Za-z0-9]__[0-9]+\b`)

// requestOf is the file of a module that holds the request for its
// TextError, and where the request's name stands in it.
func requestOf(t *testing.T, m deriveresults.Module) (file string, line, column int) {
	t.Helper()
	for path, text := range m.Files {
		at := strings.Index(text, "point_format: (")
		if at < 0 {
			continue
		}
		before := text[:at]
		return path, strings.Count(before, "\n"), at - (strings.LastIndex(before, "\n") + 1)
	}
	t.Fatalf("%s: no file of the module holds the request", m.Name)
	return "", 0, 0
}

// TestADeriveReadsTheDeclarationItsResultNames holds every module of the
// table to what its row says, on the check `oak vet` makes and on the one
// a build makes: a request whose result names a declaration the derive
// writes is accepted wherever that declaration stands, whatever another
// package declares under the name and however the packages' paths sort,
// and main gives the row's value; a request for a formatter over the
// program's own `TextError` is refused once, where it is written
// (OAK-M0202), in the root, in a nested module and in a package alike.
// A helper takes a numbered name only where one type has requests under
// two declarations.
func TestADeriveReadsTheDeclarationItsResultNames(t *testing.T) {
	const formatSignature = "derive.format requires the signature (v: T, dst: [*]u8): Result[u32, TextError] (the strings library's TextError)"
	byThing := map[string]int{}
	for _, m := range deriveresults.Modules() {
		m := m
		byThing[m.Thing]++
		t.Run(m.Name, func(t *testing.T) {
			root := writeModule(t, m.Files)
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
					t.Errorf("%s stopped without a diagnostic: %v", check.name, err)
					continue
				}
				var errs []*diagnostic.Diagnostic
				for _, d := range all {
					if d.Severity == diagnostic.SeverityError {
						errs = append(errs, d)
					}
				}
				if m.Refused == 0 {
					if len(errs) != 0 {
						t.Errorf("%s refuses a module whose every request names a declaration the derive writes: %v", check.name, saidBy(errs))
					}
					continue
				}
				file, line, column := requestOf(t, m)
				if refusal == nil || refusal.Phase != "derive" || len(errs) != m.Refused {
					t.Errorf("%s: want %d refusal of the derive, at the request (%s:%d:%d), got %v", check.name, m.Refused, file, line+1, column+1, saidBy(errs))
					continue
				}
				d := errs[0]
				if d.Code != CodeDeriveSignature || d.Message != formatSignature || !atTheTry(d, line, column) || (d.File != "" && !strings.HasSuffix(d.File, file)) {
					t.Errorf("%s: want %s at the request (%s:%d:%d) with %q, got %s at %s:%d:%d with %q", check.name, CodeDeriveSignature, file, line+1, column+1, formatSignature,
						d.Code, d.File, d.Range.Start.Line+1, d.Range.Start.Character+1, d.Message)
				}
			}
			if m.Refused != 0 {
				return
			}
			if got := interpretCheckedCompilation(t, New().WithPackageDir(root)); got != int64(m.Value) {
				t.Errorf("main gives %d, want %d", got, m.Value)
			}
			output, err := New().WithPackageDir(root).EmitC().Get()
			if err != nil {
				t.Fatalf("a build emits no C: %v", err)
			}
			numbered := map[string]bool{}
			for _, name := range numberedHelper.FindAllString(output, -1) {
				numbered[name] = true
			}
			// One type under two declarations: a record under its own
			// Ordering and under another package's has two helpers, and
			// so has the record it holds; a command type under two
			// Options has two decoders.
			want := map[string]int{deriveresults.Both: 1, deriveresults.Nested: 2}[m.M]
			if len(numbered) != want {
				t.Errorf("%d helpers take a numbered name, want %d: %v", len(numbered), want, numbered)
			}
		})
	}
	if byThing["ordering"] == 0 || byThing["option"] == 0 || byThing["texterror"] == 0 {
		t.Errorf("modules by thing: %v", byThing)
	}
}

// TestADerivedFunctionOfAPackageRunsOnEveryLane runs modules of the table
// that were refused before, and one of each row that has a helper under a
// numbered name, through the interpreter, the C backend and the native
// backend. A program that imports the testing library is linked with the
// test host, which `oak build --native` adds and the helper of the native
// lane does not: the modules of an Option run through the interpreter and
// the C backend here.
func TestADerivedFunctionOfAPackageRunsOnEveryLane(t *testing.T) {
	want := map[string]bool{
		"ordering.m-own-beside-the-roots.packages.after":               true,
		"ordering.m-own-beside-a-package-before.nested-modules.after":  true,
		"ordering.root-library-beside-a-packages.packages.before":      true,
		"ordering.root-own-and-m-own.nested-modules.before":            true,
		"ordering.root-library-and-m-own-and-a-own.packages.before":    true,
		"ordering.m-by-name.packages.before":                           true,
		"ordering.m-both-of-one-type.packages.after":                   true,
		"ordering.m-nested-under-both.nested-modules.before":           true,
		"option.m-own-alone.packages.after":                            true,
		"option.m-own-beside-the-roots.nested-modules.before":          true,
		"option.m-through-the-alias.packages.before":                   true,
		"option.m-both-of-one-type.nested-modules.after":               true,
		"texterror." + deriveresults.Package + ".nested-module.after":  true,
		"texterror." + deriveresults.PackageByName + ".package.before": true,
	}
	for _, m := range deriveresults.Modules() {
		if !want[m.Name] {
			continue
		}
		delete(want, m.Name)
		m := m
		t.Run(m.Name, func(t *testing.T) {
			root := writeModule(t, m.Files)
			comp := func() Compilation { return New().WithPackageDir(root) }
			name := "derive_" + strings.NewReplacer(".", "_", "-", "_").Replace(m.Name)
			if m.Thing != "option" {
				checkOnEveryLane(t, name, comp, int64(m.Value), false)
				return
			}
			if got := interpretCheckedCompilation(t, comp()); got != int64(m.Value) {
				t.Errorf("interpreted %d, want %d", got, m.Value)
			}
			if _, code, abnormal := buildAndRunFrom(t, name, comp()); abnormal || code != m.Value {
				t.Errorf("compiled exit=(%d, abnormal=%v), want %d", code, abnormal, m.Value)
			}
		})
	}
	for name := range want {
		t.Errorf("%s: no such module is generated", name)
	}
}

// TestADeriveBesideARootThatDeclaresTheName holds the second face of the
// reading: a package that binds nothing under the name its request's
// result writes, beside a root that declares a type of that name. The
// module pass gives such an identifier of the package a spelling of its
// own, so that it does not name the root's declaration
// (docs/spec/83-modules.md section 3.4), and the derives of a decoder and
// of a formatter read that spelling as no `Option` and no `TextError`:
// the request was refused for its signature (OAK-M0202), where the same
// package beside a root that declares nothing under the name is told
// that nothing declares it, or that the package it imports exports it.
// What a package's text is told does not depend on what the root
// declares. A comparison's request is refused for its signature beside
// either root: its `Ordering` must be in scope.
func TestADeriveBesideARootThatDeclaresTheName(t *testing.T) {
	for _, c := range []struct {
		name, declared, text string
		codes                []string
	}{
		{"an Option nothing in the package declares", "Option[T]: type = | None | Some: T\nown: (): Option[i32] = .Some(42)\n", `import(testing)
Step: type = | Push: u8 | Pop
step_encode: (v: Step): TestCommand = derive.test_encode
step_decode: (command: TestCommand): Option[Step] = derive.test_decode
`, []string{"OAK-T1002"}},
		{"a TextError the package does not import by name", "TextError: type = Bad | Worse\nown: (): TextError = .Bad\n", `import("strings")
builder: (): strings.TextBuilder = strings.text_builder()
Point: type = struct { x: i32, y: u8 }
point_format: (v: Point, dst: [*]u8): Result[u32, TextError] = derive.format
`, []string{"OAK-M0117"}},
		{"an Ordering nothing in the package declares", "Ordering: type = Less | Equal | Greater\nown: (): Ordering = .Less\n", `Point: type = struct { x: i32, y: i32 }
point_cmp: (left: Point, right: Point): Ordering = derive.compare
`, []string{"OAK-M0202"}},
	} {
		t.Run(c.name, func(t *testing.T) {
			said := func(root string) []string {
				_, err := New().WithPackageDir(root).WithCodegenChecks().Check().Get()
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
			module := func(declared string) string {
				return writeModule(t, map[string]string{
					"oak.mod":  "module example.com/beside\noak 0.1.0\n",
					"main.oak": "package main\n\nimport(\"example.com/beside/m\")\n\n" + declared + "main: (): i32 = m.run()\n",
					"m/m.oak":  "package m\n\n" + c.text + "pub run: (): i32 = 42\n",
				})
			}
			alone, beside := said(module("")), said(module(c.declared))
			if strings.Join(alone, " ") != strings.Join(c.codes, " ") || strings.Join(beside, " ") != strings.Join(c.codes, " ") {
				t.Errorf("beside a root that declares nothing under the name %v, beside one that declares it %v; want %v beside both", alone, beside, c.codes)
			}
		})
	}
}
