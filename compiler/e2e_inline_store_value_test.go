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

func TestInlineNestedStoreIndexKeepsPriorReceiver(t *testing.T) {
	const source = `
Row: type = struct { cells: [2]u32 }
offset: u32 = 0
pub choose: (n: u32): u32 { offset = n; u32(0) }
offset_by: (n: u32): u32 = offset + n
quotient: (n: u32): u32 = u32(1) / n
pub changing_receiver: (rows: [*]Row): () {
  rows[choose(1)].cells[offset_by(0)] = 7
}
pub checked_receiver: (rows: [*]Row, n: u32): () {
  rows[n].cells[quotient(n)] = 7
}
main: (): i32 {
  rows: [1]Row
  changing_receiver(span(&rows))
  i32_bits_u32(rows[0].cells[0] * 10 + rows[0].cells[1])
}
`
	if got := interpretChecked(t, source); got != 7 {
		t.Fatalf("source index must observe offset=1: got %d", got)
	}
	comp := New().WithSource("store_index.oak", source)
	c, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	if _, code, abnormal := buildAndRunFrom(t, "store_index", comp); abnormal || code != 7 {
		t.Fatalf("C exit %d, abnormal %t, want 7", code, abnormal)
	}
	for _, tc := range []struct{ caller, callee string }{
		{"oak_changing_receiver", "oak_offset_by("},
		{"oak_checked_receiver", "oak_quotient("},
	} {
		if body := cFunctionBody(t, c, tc.caller); !strings.Contains(body, tc.callee) {
			t.Fatalf("%s moved out of index position in %s", tc.callee, body)
		}
	}
}

func TestInlineTotalStoreValue(t *testing.T) {
	const source = `
Row: type = struct { words: [2]u32 }
Layout: type = struct { base: u32 }
phase: u32 = 0
lit_value: (lit: u32): u32 = u32(1) + (lit & u32(1))
read_phase: (n: u32): u32 = phase + n
quotient: (n: u32): u32 = u32(10) / n
pub select_row: (n: u32): u32 {
  i: u32 = 0
  while i < n { phase = phase + u32(1); i = i + u32(1) }
  0
}
pub assign: (words: [*]u32, base: u32, at: u32, lit: u32): () {
  words[base + at] = lit_value(lit)
}
pub layout_store: (words: [*]u32, l: Layout, at: u32, lit: u32): () {
  words[l.base + at] = lit_value(lit)
}
pub changed: (rows: [*]Row): () {
  rows[select_row(2)].words[0] = read_phase(4)
}
pub checked: (rows: [*]Row, row: u32, n: u32): () {
  rows[row].words[1] = quotient(n)
}
pub through_alias: (rows: [*]Row): () {
  subview := select_row
  rows[subview(3)].words[0] = read_phase(4)
}
main: (): i32 {
  words: [3]u32
  assign(span(&words), 1, 1, 3)
  l: Layout
  l.base = 1
  layout_store(span(&words), l, 0, 2)
  rows: [1]Row
  changed(span(&rows))
  checked(span(&rows), 0, 2)
  assert(words[1] == 1 && words[2] == 2 && rows[0].words[0] == 6 && rows[0].words[1] == 5)
  through_alias(span(&rows))
  assert(rows[0].words[0] == 9)
  42
}
`
	comp := New().WithSource("computed_store.oak", source)
	c, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		caller, helper string
		keep           bool
	}{
		{"oak_assign", "oak_lit_value(", false},
		{"oak_layout_store", "oak_lit_value(", true},
		{"oak_changed", "oak_read_phase(", true},
		{"oak_checked", "oak_quotient(", true},
		{"oak_through_alias", "oak_read_phase(", true},
	} {
		if body := cFunctionBody(t, c, tc.caller); strings.Contains(body, tc.helper) != tc.keep {
			t.Errorf("%s: want remaining %s = %t\n%s", tc.caller, tc.helper, tc.keep, body)
		}
	}
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	if _, code, abnormal := buildAndRunFrom(t, "computed_store", comp); abnormal || code != 42 {
		t.Fatalf("hosted exit %d, abnormal %t", code, abnormal)
	}
	t.Run("ARM64", func(t *testing.T) {
		requireArm64Host(t)
		t.Setenv("OAK_NATIVE_ONLY", "assign")
		mixed := comp.WithNativeBodies().WithNativeAsm()
		mixed.options.InlineHelpers = true
		model, err := mixed.Check().Get()
		if err != nil {
			t.Fatal(err)
		}
		if verdict := model.NativeVerdicts["assign"]; verdict.Kind != asm.VerdictProven {
			t.Fatalf("assign: %v, fallback %s", verdict, model.NativeFallbacks["assign"])
		}
		if _, code, abnormal := buildAndRunFrom(t, "computed_store_native", mixed); abnormal || code != 42 {
			t.Fatalf("native exit %d, abnormal %t", code, abnormal)
		}
	})
}

// A declared refinement wins constructor lookup even when its name is also
// a builtin integer type. Its guard belongs after the checked row access.
func TestInlineStorePrimitiveNamedRefinement(t *testing.T) {
	const source = `
u8: type = u16 where value < 2
Row: type = struct { words: [2]u16 }
guarded: (n: u16): u16 = u8(n)
pub in_value: (rows: [*]Row, row: u32, n: u16): () {
  rows[row].words[0] = guarded(n)
}
pub in_index: (rows: [*]Row, row: u32, n: u16): () {
  rows[row].words[guarded(n)] = 4
}
main: (): i32 {
  rows: [1]Row
  in_value(span(&rows), 0, 1)
  in_index(span(&rows), 0, 1)
  assert(rows[0].words[0] == 1 && rows[0].words[1] == 4)
  42
}
`
	comp := New().WithSource("refined_store.oak", source)
	c, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{"oak_in_value", "oak_in_index"} {
		if body := cFunctionBody(t, c, name); !strings.Contains(body, "oak_guarded(") {
			t.Fatalf("%s must retain the guarded call after the receiver check:\n%s", name, body)
		}
	}
	if _, code, abnormal := buildAndRunFrom(t, "refined_store", comp); abnormal || code != 42 {
		t.Fatalf("hosted exit %d, abnormal %t", code, abnormal)
	}
}
