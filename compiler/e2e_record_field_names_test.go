package compiler

import (
	"errors"
	"strings"
	"testing"
)

// A field of a record literal holds the value of the expression written
// for it, whatever the expression is spelled like: a parameter, a local or
// the binder of a match arm may have the name of a primitive type. The
// interpreter left out a field whose value was an identifier spelled like
// one. The literal then had no such field, a read of it stopped the
// evaluation (`field 'x' not found in record`), and `oak prove` left open a
// theorem that every build satisfies. The checker read the same identifier
// as the type it spells, so a binding spelled `i32` was refused for a field
// of its own type. Each program gives 42, compiled and interpreted.
func TestE2ERecordFieldValueSpelledLikeAType(t *testing.T) {
	for name, src := range map[string]string{
		"a parameter": "P: type = struct { x: u32 }\n" +
			"f: (u8: u32): u32 {\n  p := P { x: u8 }\n  p.x\n}\n" +
			"main: (): i32 = i32_bits_u32(f(u32(42)))\n",
		"the binder of a match arm": "P: type = struct { x: u32, y: u32 }\nR: type = Hold: u32 | Empty\n" +
			"f: (r: R): u32 = r ? .Hold(u16) => P { x: u16, y: 2 }.x + u32(2) | .Empty => u32(0)\n" +
			"main: (): i32 = i32_bits_u32(f(.Hold(u32(40))))\n",
		"a local spelled i32": "P: type = struct { x: u32, y: u32 }\n" +
			"f: (): u32 {\n  i32: u32 = 40\n  p := P { x: i32, y: 2 }\n  p.x + p.y\n}\n" +
			"main: (): i32 = i32_bits_u32(f())\n",
	} {
		t.Run(name, func(t *testing.T) {
			if code, abnormal := buildAndRun(t, "field_value", src); abnormal || code != 42 {
				t.Fatalf("compiled exit = (%d, abnormal=%v), want 42", code, abnormal)
			}
			if got := interpretChecked(t, src); got != 42 {
				t.Fatalf("interpreter main() = %d, want 42", got)
			}
		})
	}
}

// The field takes the binding at the binding's type. Read as the type its
// spelling names, a parameter `u8: u64` gave a field of type u8 a u64 with
// no conversion written: `oak vet` accepted, the built program kept the
// low eight bits, and the interpreter the whole value. The literal is
// refused as the same literal is under any other name.
func TestRecordFieldValueSpelledLikeATypeKeepsItsType(t *testing.T) {
	const src = "P: type = struct { x: u8 }\n" +
		"f: (NAME: u64): u8 {\n  p := P { x: NAME }\n  p.x\n}\n" +
		"main: (): i32 = i32(f(u64(300)))\n"
	for _, name := range []string{"u8", "wide"} {
		_, err := New().WithSource("field.oak", strings.ReplaceAll(src, "NAME", name)).EmitC().Get()
		var rejected *DiagnosticError
		if !errors.As(err, &rejected) || rejected.Phase != "typecheck" {
			t.Fatalf("a parameter named %s: want a rejection of the type check, got %v", name, err)
		}
		found := false
		for _, d := range rejected.Diagnostics {
			found = found || string(d.Code) == "OAK-T1101" && strings.Contains(d.Message, "field x expects u8, got u64")
		}
		if !found {
			t.Errorf("a parameter named %s: no OAK-T1101 for the field among:\n%v", name, err)
		}
	}
}
