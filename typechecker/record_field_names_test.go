package typechecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// A field of a record literal holds the value of the binding its
// identifier names, at that binding's type, whatever the binding is
// spelled like. The checker read an identifier spelled like a primitive
// type as the type itself: a parameter `u8: u64` gave a field of type u8 a
// u64 with no conversion written, and a binding named `i32` of type u32
// was refused for a field of type u32 ("expects u32, got i32").
func TestRecordFieldValueNamesItsBinding(t *testing.T) {
	check := func(source string) []string {
		t.Helper()
		p := parser.New(layout.New(scanner.New(source)))
		program := p.ParseProgram()
		if errs := p.Errors(); len(errs) != 0 {
			t.Fatalf("parse errors: %v\n%s", errs, source)
		}
		tc := New(object.NewEnvironment())
		tc.CheckProgram(program)
		var messages []string
		for _, d := range tc.Diagnostics() {
			messages = append(messages, d.Code+": "+d.Message)
		}
		return messages
	}
	for name, source := range map[string]string{
		"a parameter of the field's type":       "P: type = struct { x: u32 }\nf: (u8: u32): u32 {\n  p := P { x: u8 }\n  p.x\n}\n",
		"a parameter spelled i32":               "P: type = struct { x: u32, y: u32 }\nf: (i32: u32): u32 {\n  p := P { x: i32, y: 2 }\n  p.x + p.y\n}\n",
		"a local spelled i32":                   "P: type = struct { x: u32, y: u32 }\nf: (): u32 {\n  i32: u32 = 40\n  p := P { x: i32, y: 2 }\n  p.x + p.y\n}\n",
		"a parameter that widens to the field":  "P: type = struct { x: u32 }\nf: (u16: u8): u32 {\n  p := P { x: u16 }\n  p.x\n}\n",
		"the binder of a match arm":             "P: type = struct { x: u32, y: u32 }\nR: type = Hold: u32 | Empty\nf: (r: R): u32 = r ? .Hold(u16) => P { x: u16, y: 2 }.x | .Empty => u32(0)\n",
		"a float parameter for a float's field": "P: type = struct { x: f32 }\nf: (f64: f32): f32 {\n  p := P { x: f64 }\n  p.x\n}\n",
	} {
		if messages := check(source); len(messages) != 0 {
			t.Errorf("%s: refused:\n%s", name, strings.Join(messages, "\n"))
		}
	}
	for name, c := range map[string]struct{ source, code, want string }{
		"a wider parameter spelled like the field's type": {
			"P: type = struct { x: u8 }\nf: (u8: u64): u8 {\n  p := P { x: u8 }\n  p.x\n}\n",
			CodeTypeMismatch, "record literal: field x expects u8, got u64"},
		"an integer spelled like a float": {
			"P: type = struct { x: f32 }\nf: (f32: u32): f32 {\n  p := P { x: f32 }\n  p.x\n}\n",
			CodeTypeMismatch, "record literal: field x expects f32, got u32"},
	} {
		messages := check(c.source)
		found := false
		for _, message := range messages {
			found = found || strings.HasPrefix(message, c.code+": ") && strings.Contains(message, c.want)
		}
		if !found {
			t.Errorf("%s: want %s %q, got:\n%s", name, c.code, c.want, strings.Join(messages, "\n"))
		}
	}
}
