package compiler

import "testing"

// A field of a record literal holds the value of the expression written
// for it, whatever the expression is spelled like: a parameter or the
// binder of a match arm may have the name of a primitive type. The
// interpreter left out a field whose value was an identifier spelled like
// one. The literal then had no such field, a read of it stopped the
// evaluation (`field 'x' not found in record`), and `oak prove` left open a
// theorem that every build satisfies. Each program gives 42, compiled and
// interpreted.
func TestE2ERecordFieldValueSpelledLikeAType(t *testing.T) {
	for name, src := range map[string]string{
		"a parameter": "P: type = struct { x: u32 }\n" +
			"f: (u8: u32): u32 {\n  p := P { x: u8 }\n  p.x\n}\n" +
			"main: (): i32 = i32_bits_u32(f(u32(42)))\n",
		"the binder of a match arm": "P: type = struct { x: u32, y: u32 }\nR: type = Hold: u32 | Empty\n" +
			"f: (r: R): u32 = r ? .Hold(u16) => P { x: u16, y: 2 }.x + u32(2) | .Empty => u32(0)\n" +
			"main: (): i32 = i32_bits_u32(f(.Hold(u32(40))))\n",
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
