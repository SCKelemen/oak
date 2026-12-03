package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/semir"
)

// The effect analysis charges a call with what a member of a compiler-known
// library performs when the type checker marked the call as the library's
// (ast.CallLibrary; compiler/effects.go, callsLibrary), and not when its
// callee is only spelled like one.

// The same body, read before a checker has typed it and after: the barrier
// is charged to the function once the checker has said that `arm64` is the
// library there. Read as a declaration no checker types, a generic
// function as its package declares it, the name is the library's by its
// spelling, as it was (collectDeclaredEffectFacts).
func TestEffectAnalysisAsksTheMark(t *testing.T) {
	const source = "settle: (): () = arm64.isb()\nmain: (): i32 = 0\n"
	const barrier = "Machine.Barrier"

	tree, err := New().WithSource("mark.oak", source).Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	functions, _ := effectFunctions(tree.Root)
	unchecked := collectEffectFacts(functionNamed(t, tree.Root, "settle"), functions, nil, nil)
	if len(unchecked.performed) != 0 || len(unchecked.unknownSites) != 1 {
		t.Errorf("before the checker has typed the body, the call performs %v and the unknown sites are %v: nothing has said that arm64 is the library, so the call is one through a value", unchecked.performed, unchecked.unknownSites)
	}
	declared := collectDeclaredEffectFacts(functionNamed(t, tree.Root, "settle"), functions, nil, nil)
	if declared.performed[barrier] != "arm64.isb" || len(declared.unknownSites) != 0 {
		t.Errorf("read as a declaration no checker types, the call performs %v and the unknown sites are %v, want %s through arm64.isb", declared.performed, declared.unknownSites, barrier)
	}

	model, err := New().WithSource("mark.oak", source).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	functions, _ = effectFunctions(model.Tree.Root)
	checked := collectEffectFacts(functionNamed(t, model.Tree.Root, "settle"), functions, nil, model.TypeChecker)
	if checked.performed[barrier] != "arm64.isb" || len(checked.unknownSites) != 0 {
		t.Errorf("once checked, the call performs %v and the unknown sites are %v, want %s through arm64.isb", checked.performed, checked.unknownSites, barrier)
	}
}

// The programs of the library mark under an effects clause
// (library_mark_programs_test.go): `f` declares `effects { }`. Where its
// body holds only the call through the binding, a method or a function of
// the program named like a member that performs a machine effect, the
// clause holds: the call performs nothing of the machine's. Where the body
// calls the library too, the clause is refused for the library's member
// when the member performs an effect, and names it.
func TestABindingNamedLikeALibraryPerformsNothingOfTheMachine(t *testing.T) {
	// The kinds whose f holds only the call through the binding, and those
	// whose f calls the library first. The others reach a function value,
	// whose effects no clause knows.
	onlyOwn := map[string]bool{"parameter": true, "global": true}
	both := map[string]bool{"local": true, "block": true, "arm": true, "loop": true}
	accepted, refused := 0, 0
	for _, p := range libraryPrograms() {
		if !onlyOwn[p.kind] && !both[p.kind] {
			continue
		}
		text, single := p.files[""]
		if !single {
			continue
		}
		clause := strings.NewReplacer("x: u32): u32 {", "x: u32): u32 effects { } {", "x: u32): u32 = ", "x: u32): u32 effects { } = ")
		var lines []string
		declared := 0
		for _, line := range strings.Split(text, "\n") {
			if strings.HasPrefix(line, "f: (") {
				line = clause.Replace(line)
				declared++
			}
			lines = append(lines, line)
		}
		if declared != 1 || !strings.Contains(strings.Join(lines, "\n"), "effects { }") {
			t.Fatalf("%s: f was not given its clause:\n%s", p.name, text)
		}
		_, performs := semir.LookupOperationEffect(p.member.library, p.member.name)
		_, err := New().WithSource(p.name, strings.Join(lines, "\n")).Check().Get()
		operation := p.member.library + "." + p.member.name
		switch {
		case both[p.kind] && performs:
			refused++
			if err == nil || !strings.Contains(err.Error(), CodeEffectBody) || !strings.Contains(err.Error(), "f -> "+operation) {
				t.Errorf("%s: f calls the library's %s and declares effects { }: want %s naming f -> %s, got %v", p.name, operation, CodeEffectBody, operation, err)
			}
		default:
			accepted++
			if err != nil {
				t.Errorf("%s: f declares effects { } and performs none: its call of %s is the program's own, and the library's member, where f calls it, performs none: %v", p.name, operation, err)
			}
		}
	}
	if accepted == 0 || refused == 0 {
		t.Errorf("%d programs accepted and %d refused: the test shows nothing", accepted, refused)
	}
	t.Logf("%d programs hold effects { } on f, and %d are refused for the library's member", accepted, refused)
}

// A generic function is checked only as its instances, and the summary of a
// package's public surface reads its declaration, which no checker typed:
// what a member of the library performs there is still listed, as before.
func TestAPISnapshotListsTheMachineEffectsOfAGenericFunction(t *testing.T) {
	snapshot := mustPackageSnapshot(t, `
pub settle[T]: (x: T): T {
  arm64.isb()
  x
}
pub plain: (): () = arm64.isb()
pub quiet[T]: (x: T): T = x
`)
	for name, want := range map[string]string{"settle": "effects{Machine.Barrier}", "plain": "effects{Machine.Barrier}", "quiet": ""} {
		if got := snapshot.Exports[name].Effects; got != want {
			t.Errorf("%s effects = %q, want %q", name, got, want)
		}
	}
}

// A generic function declared in a body stays in the body as its
// declaration, which no checker types: the checker types its instances.
// The analysis reads the declaration with the body around it and charges
// what it calls to the function around it, as it did: a member of a
// library is known there by its spelling, since its calls carry no mark
// (compiler/effects.go, noteUntypedCalls).
func TestAGenericFunctionDeclaredInABodyIsReadAsDeclared(t *testing.T) {
	for _, test := range []struct {
		name, source, want string
	}{
		{"an instruction function that performs nothing, never called", `
f: (x: u32): u32 effects { } {
  g[T]: (v: T): u32 = arm64.rev32(u32(1))
  x
}
`, ""},
		{"an instruction function that performs nothing, called", `
f: (x: u32): u32 effects { } {
  g[T]: (v: T): u32 = arm64.rev32(arm64.rev32(u32(1)))
  x + g(u8(0)) - u32(1)
}
`, ""},
		{"a conversion of c under a forbids clause", `
f: (x: u32): u32 forbids { Memory.Allocate } {
  g[T]: (v: T): i32 = i32(c.Int(i32(-2)))
  x
}
`, ""},
		{"a barrier, never called", `
f: (x: u32): u32 effects { } {
  g[T]: (v: T): T {
    arm64.isb()
    v
  }
  x
}
`, "f -> arm64.isb"},
	} {
		t.Run(test.name, func(t *testing.T) {
			source := test.source + "\nmain: (): i32 = f(u32(42)) == u32(42) ? 42 | 1\n"
			_, err := New().WithSource("declared.oak", source).Check().Get()
			switch {
			case test.want == "" && err != nil:
				t.Errorf("refused: %v\n%s", err, source)
			case test.want != "" && (err == nil || !strings.Contains(err.Error(), CodeEffectBody) || !strings.Contains(err.Error(), test.want)):
				t.Errorf("want %s naming %s, got %v\n%s", CodeEffectBody, test.want, err, source)
			}
		})
	}
}

// A call through an element of a field is a call through a value, whose
// effects no clause knows, whatever the field and the binding are named:
// `c.borrow[0](x)` under a local `c` with a field `borrow` is written like
// the form `c.borrow[T](p, n)` of the library, which performs nothing, and
// is refused under a `forbids` clause as the same call is under a local
// `t`. Read by its spelling, the clause held over a call of a function
// that allocates.
func TestACallThroughAFieldNamedLikeACFormHasUnknownEffects(t *testing.T) {
	const program = `
Table: type = struct { FIELD: [2](u32) -> u32, n: u32 }

grow: (x: u32): u32 effects { Memory.Allocate } = x + u32(1)

same: (x: u32): u32 = x

quiet: (x: u32): u32 CLAUSE {
  NAME: Table = Table { FIELD: [grow, same], n: u32(2) }
  NAME.FIELD[0](x)
}

main: (): i32 = quiet(u32(41)) == u32(42) ? 42 | 1
`
	for _, field := range []string{"borrow", "borrow_mut"} {
		for _, name := range []string{"t", "c"} {
			for _, clause := range []string{"forbids { Memory.Allocate }", "effects { }"} {
				source := strings.NewReplacer("FIELD", field, "NAME", name, "CLAUSE", clause).Replace(program)
				_, err := New().WithSource("field.oak", source).Check().Get()
				if err == nil || !strings.Contains(err.Error(), CodeEffectUnknown) || !strings.Contains(err.Error(), "a call through a value") {
					t.Errorf("%s.%s[0](x) under %s: want %s for a call through a value, got %v", name, field, clause, CodeEffectUnknown, err)
				}
			}
		}
	}
}
