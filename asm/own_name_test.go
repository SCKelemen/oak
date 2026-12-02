package asm

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// A unit's label may be spelled as the unit's own function and as no other
// Oak-visible function (docs/spec/94-assembler.md, "The body's own name").
// A function that shares a builtin's spelling carries an internal name, and
// the label is still the program's spelling.
func TestALabelMayCarryItsOwnFunctionsSpelling(t *testing.T) {
	for _, name := range []string{"offset_of", "len", "plain_of"} {
		for _, arch := range []struct{ suffix, body string }{
			{".arm64.oakasm", "  bind w0 = x\n  cbz w0, " + name + "\n  add w0, w0, w0\n" + name + ":\n  ret"},
			{".rv64.oakasm", "  bind a0 = x\n  beqz a0, " + name + "\n  addw a0, a0, a0\n" + name + ":\n  ret"},
		} {
			decl := name + ": (x: u32) -> u32"
			unit, errs := ParseUnit(name+arch.suffix, decl+" = {\n"+arch.body+"\n}\n")
			if len(errs) != 0 {
				t.Fatalf("%s%s: parse: %v", name, arch.suffix, errs)
			}
			signature, err := parseSignature(decl)
			if err != nil {
				t.Fatal(err)
			}
			fn := unit.Functions[0]
			symbols := map[string]bool{name: true, "other": true}
			if name != "plain_of" {
				// What the compiler does with a function that shares a
				// builtin's spelling (compiler/asm_units.go).
				fn.Name = ast.BuiltinShadowName(name)
			}
			if findings := Check(fn, signature, symbols); len(findings) != 0 {
				t.Errorf("%s%s: a label with the function's own spelling was refused: %q", name, arch.suffix, findings)
			}
			// The same label under another function is still refused.
			unit, _ = ParseUnit("other"+arch.suffix, "other: (x: u32) -> u32 = {\n"+arch.body+"\n}\n")
			signature, _ = parseSignature("other: (x: u32) -> u32")
			findings := strings.Join(Check(unit.Functions[0], signature, symbols), "\n")
			if !strings.Contains(findings, "label "+name+" has the name of an Oak-visible function") {
				t.Errorf("%s%s: the label under another function was admitted: %q", name, arch.suffix, findings)
			}
		}
	}
}

// OAK_VERIFY_ONLY names a unit by its internal name or by the spelling a
// verdict line prints (docs/spec/94-assembler.md §8).
func TestVerifyOnlyTakesTheSpelling(t *testing.T) {
	shadowed := ast.BuiltinShadowName("offset_of")
	instance := ast.InstanceName("pick_u32")
	for _, tc := range []struct {
		only, name string
		want       bool
	}{
		{"offset_of", shadowed, true},
		{shadowed, shadowed, true},
		{"pick_u32", instance, true},
		{" other , pick_u32 ", instance, true},
		{instance, instance, true},
		{shadowed, "offset_of", false}, // an internal name selects exactly its unit
		{"offset", shadowed, false},
		{"pick", instance, false},
		{"", instance, false},
	} {
		if got := verifyOnlyNames(tc.only, tc.name); got != tc.want {
			t.Errorf("verifyOnlyNames(%q, %q) = %v, want %v", tc.only, tc.name, got, tc.want)
		}
	}
}
