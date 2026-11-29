package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
)

func TestInlineStableStoreValue(t *testing.T) {
	const source = `
cursor: u32 = 0
mark: (n: u32): u32 { cursor = 1; n }
pub local_store: (i: u32): u32 {
  a: [2]u32 = [3,4]
  a[i] = mark(7)
  a[0] * 10 + a[1]
}
pub global_index: (): u32 {
  a: [2]u32 = [3,4]
  a[cursor] = mark(7)
  a[0] * 10 + a[1]
}
pub changing_argument: (n: u32): u32 {
  a: [2]u32 = [3,4]
  i: u32 = 0
  a[i] = mark(true ? { i = 1; n } | u32(9))
  a[0] * 10 + a[1]
}
main: (): i32 {
  assert(global_index() == 74)
  assert(local_store(0) == 74)
  assert(local_store(1) == 37)
  assert(changing_argument(7) == 74)
  cursor = 0
  42
}
`
	comp := New().WithSource("store.oak", source)
	out, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, test := range []struct {
		function string
		keepCall bool
	}{{"oak_local_store", false}, {"oak_global_index", true}, {"oak_changing_argument", true}} {
		body := cFunctionBody(t, out, test.function)
		if strings.Contains(body, "oak_mark(") != test.keepCall {
			t.Errorf("%s: want remaining RHS call %t\n%s", test.function, test.keepCall, body)
		}
	}
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreter returned %d, want 42", got)
	}
	for _, mixed := range []bool{false, true} {
		c := comp
		if mixed {
			requireArm64Host(t)
			c = c.WithNativeBodies().WithNativeAsm()
		}
		if _, code, abnormal := buildAndRunFrom(t, "store_rhs", c); abnormal || code != 42 {
			t.Fatalf("mixed=%t: exit %d, abnormal %t, want 42", mixed, code, abnormal)
		}
	}
	// Check the same scalar bodies selected by the real mixed-profile link.
	checked := comp.WithNativeBodies().WithNativeAsm()
	checked.options.InlineHelpers = true
	model, err := checked.Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{"local_store", "global_index", "changing_argument"} {
		if verdict := model.NativeVerdicts[name]; verdict.Kind != asm.VerdictProven {
			t.Errorf("%s: %v, fallback %s", name, verdict, model.NativeFallbacks[name])
		}
	}
}
