package compiler

import (
	"fmt"
	"reflect"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/regressions"
	"github.com/SCKelemen/oak/typechecker"
)

// Effects are judged after specialization, over the concrete call graph
// (docs/spec/60-effects-allocation.md section 2), and a generic function
// is a template: never checked or emitted as it is declared, with each
// specialization a function of its own that carries the template's clauses
// (docs/spec/20-types.md section 11.2). A template of the package is gone
// from the checked program. One declared inside a body stays in the body
// beside its instances, which no checker types and no lane lowers, and the
// analysis read it with the body around it, by the spelling of what it
// calls: a barrier in a generic function that nothing instantiates made
// `effects { }` on the function around it fail (OAK-E0107) for an effect no
// lane performs. The declaration is not read. What it calls is performed
// by an instance where one is made, which the analysis reads as the
// function it is.
func TestATemplateDeclaredInABodyPerformsNothing(t *testing.T) {
	const sys = "sys: (n: c.Int): c.Int effects { Os.Syscall } = c.extern(\"abs\")\nraw: (n: c.Int): c.Int = c.extern(\"labs\")\nShape: type = { v: u32 }\nHas: type = struct { v: u32 }\n"
	for _, test := range []struct {
		name, source string
		// code and says are the refusal; code is "" for a program the
		// analysis accepts.
		code, says string
	}{
		{"an instruction function that performs nothing, never called", `
f: (x: u32): u32 effects { } {
  g[T]: (v: T): u32 = arm64.rev32(u32(1))
  x
}
`, "", ""},
		{"an instruction function that performs nothing, called", `
f: (x: u32): u32 effects { } {
  g[T]: (v: T): u32 = arm64.rev32(arm64.rev32(u32(1)))
  x + g(u8(0)) - u32(1)
}
`, "", ""},
		{"a conversion of c under a forbids clause", `
f: (x: u32): u32 forbids { Memory.Allocate } {
  g[T]: (v: T): i32 = i32(c.Int(i32(-2)))
  x
}
`, "", ""},
		{"a barrier, never called", `
f: (x: u32): u32 effects { } {
  g[T]: (v: T): T {
    arm64.isb()
    v
  }
  x
}
`, "", ""},
		{"an atomic load, never called", `
f: (x: u32): u32 effects { } {
  g[T]: (cell: [*]Atomic[u32], v: T): u32 = atomic_load_relaxed(cell)
  x
}
`, "", ""},
		{"a foreign function with a clause, never called", `
f: (x: u32): u32 forbids { Os.Syscall } {
  g[T]: (v: T): i32 = i32(sys(c.Int(i32(-2))))
  x
}
`, "", ""},
		{"a foreign function without a clause, never called", `
f: (x: u32): u32 forbids { Os.Syscall } {
  g[T]: (v: T): i32 = i32(raw(c.Int(i32(-2))))
  x
}
`, "", ""},
		{"a function with a constraint, never called", `
f: (x: u32): u32 effects { } {
  g[T: Shape]: (p: T): u32 {
    arm64.isb()
    p.v
  }
  x
}
`, "", ""},
		{"a function with an extensible-record parameter, never called", `
f: (x: u32): u32 effects { } {
  g: (p: { r | v: u32 }): u32 {
    arm64.isb()
    p.v
  }
  x
}
`, "", ""},
		{"the function another body instantiates", `
f: (x: u32): u32 effects { } {
  g[T]: (v: T): T {
    arm64.isb()
    v
  }
  x
}

h: (x: u32): u32 {
  g[T]: (v: T): T {
    arm64.isb()
    v
  }
  g(x)
}
`, "", ""},
		// An instance performs what its template's declaration calls.
		{"a barrier, called", `
f: (x: u32): u32 effects { } {
  g[T]: (v: T): T {
    arm64.isb()
    v
  }
  g(x)
}
`, CodeEffectBody, "which g[u32] performs: f -> g[u32] -> arm64.isb"},
		{"a foreign function with a clause, called", `
f: (x: u32): u32 forbids { Os.Syscall } {
  g[T]: (v: T): i32 = i32(sys(c.Int(i32(-2))))
  u32_bits_i32(g(x))
}
`, CodeEffectForbidden, "which sys performs: f -> g[u32] -> sys"},
		{"a function with a constraint, called", `
f: (x: u32): u32 effects { } {
  g[T: Shape]: (p: T): u32 {
    arm64.isb()
    p.v
  }
  g(Has { v: x })
}
`, CodeEffectBody, "f -> g[Has] -> arm64.isb"},
		// A function that is no template is read with the body it is
		// declared in, called or not, as it was.
		{"a function that is not generic, never called", `
f: (x: u32): u32 effects { } {
  g: (v: u32): u32 {
    arm64.isb()
    v
  }
  x
}
`, CodeEffectBody, "which f performs: f -> arm64.isb"},
	} {
		t.Run(test.name, func(t *testing.T) {
			source := sys + test.source + "\nmain: (): i32 = f(u32(42)) == u32(42) ? 42 | 1\n"
			for lane, check := range map[string]func(Compilation) error{
				"a check":         func(comp Compilation) error { _, err := comp.Check().Get(); return err },
				"a check for vet": func(comp Compilation) error { _, err := comp.WithCodegenChecks().Check().Get(); return err },
				"a build":         func(comp Compilation) error { _, err := comp.EmitC().Get(); return err },
			} {
				err := check(New().WithSource("declared.oak", source))
				switch {
				case test.code == "" && err != nil:
					t.Errorf("%s: refused: %v\n%s", lane, err, source)
				case test.code != "" && (err == nil || !strings.Contains(err.Error(), test.code) || !strings.Contains(err.Error(), test.says)):
					t.Errorf("%s: want %s saying %q, got %v\n%s", lane, test.code, test.says, err, source)
				}
			}
		})
	}
}

// templateOfBodyCases name the cases of the corpus written for the
// declaration of a template that is not read: D48 of
// docs/notes/library-language-requests-2026-11.md, for the effect
// analysis, and D56, for every other stage after the checker. A case of
// D56 holds in its template what a stage looked for, and two of them hold
// what the effect analysis would have read by its spelling: a claim over
// the type parameter (`size_of[T]()`, a call through a value) and a call
// of a function the template declares.
var templateOfBodyCases = []string{"post-review/d48-", "post-review/d56-"}

// writtenForATemplateOfABody reports a case of templateOfBodyCases.
func writtenForATemplateOfABody(name string) bool {
	for _, prefix := range templateOfBodyCases {
		if strings.HasPrefix(name, prefix) {
			return true
		}
	}
	return false
}

// templatesOfBodies counts, for one checked program, the templates
// declared inside bodies, and returns the functions whose effects depend
// on whether the declarations are read: each with the classes of effect,
// and the first site of unknown effects, that it reaches when they are
// read and does not reach when they are not.
func templatesOfBodies(model *SemanticModel) (templates int, moved []string) {
	root, tc := model.Tree.Root, model.TypeChecker
	functions, order := effectFunctions(root)
	globals := globalEffectBindings(root, tc)
	read, unread := map[string]*effectFacts{}, map[string]*effectFacts{}
	for _, name := range order {
		fn := functions[name]
		facts := collectEffectFacts(fn, functions, globals, tc)
		unread[name] = facts
		// The declarations as the analysis read them: with the body, each
		// call known by the spelling of its callee.
		with := *facts
		with.carried = map[string]string{}
		for key, value := range facts.carried {
			with.carried[key] = value
		}
		with.performed = map[string]string{}
		for key, value := range facts.performed {
			with.performed[key] = value
		}
		with.callees = append([]string(nil), facts.callees...)
		with.unknownSites = append([]string(nil), facts.unknownSites...)
		if fn.Body != nil {
			walkSyntax(reflect.ValueOf(fn.Body), func(node any) bool {
				template, isFunction := node.(*ast.FunctionStatement)
				if !isFunction || !typechecker.DeclaresTemplate(template) {
					return true
				}
				templates++
				declared := collectDeclaredEffectFacts(template, functions, globals, tc)
				for key, value := range declared.carried {
					if _, have := with.carried[key]; !have {
						with.carried[key] = value
					}
				}
				for key, value := range declared.performed {
					if _, have := with.performed[key]; !have {
						with.performed[key] = value
					}
				}
				with.callees = append(with.callees, declared.callees...)
				with.unknownSites = append(with.unknownSites, declared.unknownSites...)
				return false
			})
		}
		read[name] = &with
	}
	for _, name := range order {
		was, is := reachableEffects(name, read[name], read), reachableEffects(name, unread[name], unread)
		var differs []string
		for key := range was.effects {
			if _, still := is.effects[key]; !still {
				differs = append(differs, key)
			}
		}
		for key := range is.effects {
			if _, before := was.effects[key]; !before {
				differs = append(differs, "newly "+key)
			}
		}
		if (was.unknownSite == "") != (is.unknownSite == "") {
			differs = append(differs, "unknown: "+was.unknownSite+is.unknownSite)
		}
		if len(differs) != 0 {
			sort.Strings(differs)
			moved = append(moved, fmt.Sprintf("%s (%s)", name, strings.Join(differs, ", ")))
		}
	}
	return templates, moved
}

// TestNoOtherProgramsEffectsMoveWithTheTemplatesOfBodies reads every case
// of the regression corpus that the front end accepts, and the program
// that imports the whole standard library, with the declarations of the
// templates of their bodies read and not read, and compares what every
// function reaches: its classes of effect, and whether it reaches a site
// of unknown effects. They differ only in the cases written for the rule.
func TestNoOtherProgramsEffectsMoveWithTheTemplatesOfBodies(t *testing.T) {
	cases, err := regressions.LoadCases(libraryMarkCorpus)
	if err != nil {
		t.Fatal(err)
	}
	type program struct {
		name string
		comp Compilation
		// required: the program is checked, or the test fails.
		required bool
	}
	library, packages := libraryMarkLibrarySource()
	programs := []program{{
		name:     fmt.Sprintf("the standard library (%d packages)", packages),
		comp:     New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": library}).WithImportsBeforeUse(),
		required: true,
	}}
	for _, c := range cases {
		if !c.Frontend.Accept {
			continue
		}
		comp, err := libraryMarkCompilation(c.Path)
		if err != nil {
			t.Fatal(err)
		}
		programs = append(programs, program{name: c.Name, comp: comp})
	}
	checked, templates, functions, own := 0, 0, 0, 0
	for _, p := range programs {
		model, err := libraryMarkModel(p.comp, false)
		if err != nil {
			if p.required {
				t.Fatalf("%s was not checked: %v", p.name, err)
			}
			// A case that a gate of this configuration refuses is not
			// this test's to judge (TestLibraryMarkCorpus).
			continue
		}
		checked++
		_, order := effectFunctions(model.Tree.Root)
		functions += len(order)
		found, moved := templatesOfBodies(model)
		templates += found
		if len(moved) == 0 {
			continue
		}
		if writtenForATemplateOfABody(p.name) {
			own++
			continue
		}
		t.Errorf("%s: the effects of %s depend on the declaration of a template of a body, which the analysis no longer reads", p.name, strings.Join(moved, "; "))
	}
	if checked < 100 || templates == 0 {
		t.Errorf("%d programs checked and %d templates of bodies found: the test shows nothing", checked, templates)
	}
	if own == 0 {
		t.Errorf("no case under %s has a function whose effects depend on the declaration of a template: the comparison is not shown to tell", strings.Join(templateOfBodyCases, " or "))
	}
	t.Logf("%d programs (the standard library and the cases of the corpus the front end accepts), %d functions, %d templates declared in bodies: the effects of no function depend on the declarations, but in %d cases under %s", checked, functions, templates, own, strings.Join(templateOfBodyCases, " or "))
}
