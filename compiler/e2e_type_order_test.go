package compiler

import (
	"strings"
	"testing"
)

// ADT F4 (Issue #91): top-level type declarations must be order-independent.
// Forward references from a sum type or record to a record, refinement, or
// generic template declared later must resolve to the declared type rather
// than a phantom ADT.
func TestE2EForwardTypeDeclarations(t *testing.T) {
	src := `
TwoCmd: type = TTick: WakeArg | TStop
Outer: type = struct { inner: Inner, count: Pos }
Holder: type = struct { boxed: Box[u32] }

WakeArg: type = struct { arg: u16, delta: u8 }
Inner: type = struct { value: u32 }
Pos: type = u32 where value > u32(0)
Box[T]: type = struct { item: T }

main: (): i32 {
  c: TwoCmd = .TTick(WakeArg { arg: u16(10), delta: u8(7) })
  from_cmd: u32 = c ?
    | .TTick(w) => u32(w.arg) + u32(w.delta)
    | .TStop => u32(0)
  o: Outer = Outer { inner: Inner { value: u32(20) }, count: Pos(u32(2)) }
  h: Holder = Holder { boxed: Box { item: u32(3) } }
  total: u32 = from_cmd + o.inner.value + u32(o.count) + h.boxed.item
  total == u32(42) ? 42 | 1
}
`
	if code, abnormal := buildAndRun(t, "forward_type_decls", src); abnormal || code != 42 {
		t.Fatalf("forward type declarations: exit=(%d, abnormal=%v), want 42", code, abnormal)
	}
	if result := interpretChecked(t, src); result != 42 {
		t.Fatalf("interpreter: got %d, want 42", result)
	}
}

// Typechecker F9: zero-initializing an uninhabited `never` binding would let
// safe code fabricate a bottom value and coerce it to any type.
func TestUninitializedNeverBindingRejected(t *testing.T) {
	for _, tc := range []struct {
		name string
		src  string
	}{
		{
			name: "direct_never",
			src:  "main: (): i32 {\n  n: never\n  x: i32 = n\n  x\n}\n",
		},
		{
			name: "array_of_never",
			src:  "main: (): i32 {\n  ns: [4]never\n  0\n}\n",
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := New().WithSource(tc.name+".oak", tc.src).Check().Get()
			if err == nil {
				t.Fatalf("expected uninitialized %s to be rejected", tc.name)
			}
			if !strings.Contains(err.Error(), "uninhabited type never") {
				t.Fatalf("unexpected error for %s: %v", tc.name, err)
			}
		})
	}
}
