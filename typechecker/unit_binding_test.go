package typechecker

import (
	"fmt"
	"strings"
	"testing"
)

// A binding of `()`, or of an array of it, is the last restriction of the
// compiled lanes (docs/spec/90-backend.md section 5b). Unit is a value
// type and the interpreter binds its one value, so the checker admits the
// binding with the switch off, as `oak prove` and the REPL check. With the
// switch on, as `oak vet` and a build check, it is OAK-C0302, once, at the
// binding's name, marked as the compiled lanes' refusal and never as the
// language's, for a written and an inferred type, a local and a global.
func TestUnitBindingIsRefusedForTheCompiledLanes(t *testing.T) {
	const bump = "total: i32 = 0\nbump: (): () {\n  total = total + 1\n}\n"
	for _, tt := range []struct {
		name, source, at, typ, help string
	}{
		{"inferred", bump + "main: (): i32 {\n  x := bump()\n  total\n}\n", "6:3", "()", "write the expression alone, without a binding"},
		{"annotated", bump + "main: (): i32 {\n  x: () = bump()\n  total\n}\n", "6:3", "()", "write the expression alone, without a binding"},
		{"value of a match", bump + "main: (): i32 {\n  flag: Bool = true\n  x := flag ? { bump(); bump() } | bump()\n  total\n}\n", "7:3", "()", "write the expression alone, without a binding"},
		{"array", bump + "main: (): i32 {\n  xs := [bump(), bump()]\n  total\n}\n", "6:3", "[]()", "write the expression alone, without a binding"},
		{"annotated array without a value", "main: (): i32 {\n  xs: [2]()\n  0\n}\n", "2:3", "[2]()", "remove the binding: it holds nothing"},
		{"global without a value", "g: ()\nmain: (): i32 = 0\n", "1:1", "()", "remove the binding: it holds nothing; a function names its result after the parameter list: `g: (): () { ... }`"},
		// A function is declared at the top level: the spelling is not
		// offered for a local.
		{"local without a value", "main: (): i32 {\n  x: ()\n  0\n}\n", "2:3", "()", "remove the binding: it holds nothing"},
		{"empty record literal", "main: (): i32 {\n  e := { }\n  0\n}\n", "2:3", "()", "write the expression alone, without a binding"},
		// Each instance of a generic function is checked at the template's
		// positions: the binding is reported once.
		{"in a generic function", bump + "twice[T]: (v: T): T {\n  x := bump()\n  v\n}\nmain: (): i32 {\n  a := twice(u8(1))\n  b := twice(u16(2))\n  i32(a) + i32(b)\n}\n", "6:3", "()", "write the expression alone, without a binding"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			requireRefusalsKeptApart(t, tt.source)
			refused, checker := checkValueTypesBy(t, tt.source, true)
			if len(refused) != 1 || refused[0].Code != CodeUnitBinding || !checker.CompiledLaneRefusal(refused[0]) {
				t.Fatalf("with the compiled-lane checks on: want %s alone, marked as their refusal, got:\n%s", CodeUnitBinding, diagnosticTexts(refused))
			}
			d := refused[0]
			if at := fmt.Sprintf("%d:%d", d.Range.Start.Line+1, d.Range.Start.Character+1); at != tt.at {
				t.Errorf("reported at %s, want %s (the binding's name)", at, tt.at)
			}
			if want := "no compiled lane stores a binding of type " + tt.typ + ":"; !strings.Contains(d.Title, want) {
				t.Errorf("title lacks %q: %s", want, d.Title)
			}
			if printed := d.PlainText(); !strings.Contains(printed+"\n", "= help: "+tt.help+"\n") {
				t.Errorf("help is not %q:\n%s", tt.help, printed)
			}
			if admitted := checkValueTypesWith(t, tt.source, false); len(admitted) != 0 {
				t.Fatalf("refused with the compiled-lane checks off:\n%s", diagnosticTexts(admitted))
			}
		})
	}
}

// Unit stays a value type: a result and a statement of it are admitted
// with the switch on.
func TestUnitResultIsAdmittedOnTheCompiledLanes(t *testing.T) {
	source := "total: i32 = 0\nbump: (): () {\n  total = total + 1\n}\nagain: (): () = bump()\nmain: (): i32 {\n  bump()\n  again()\n  total\n}\n"
	if errors := checkValueTypes(t, source); len(errors) != 0 {
		t.Fatalf("a unit result is refused:\n%s", diagnosticTexts(errors))
	}
}
