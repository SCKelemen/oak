package compiler

import (
	"os/exec"
	"strings"
	"testing"
)

// Every dynamic projection records a digit. The stores must evaluate their
// projections once, left to right, without copying the owning record or array.
func TestNestedStoreReceiverOrder(t *testing.T) {
	const source = `
Row: type = struct { words: [2]u32, tag: u32 }
trace: u32 = 0
pub step: (digit: u32, result: u32): u32 {
  i: u32 = 0
  while i < u32(1) { trace = trace * u32(10) + digit; i = i + u32(1) }
  result
}
pub observed: (digit: u32): u32 = trace * u32(10) + digit
pub update: (rows: [*]Row): () {
  rows[step(1, 1)].words[step(2, 0)] = observed(3)
  rows[step(3, 0)].tag = observed(4)
}
pub update_window: (words: [*]u32): () {
  subslice(words, step(1, 1), u32(2))[step(2, 0)] = observed(3)
}
main: (): i32 {
  rows: [2]Row
  update(span(&rows))
  assert(trace == 123)
  assert(rows[1].words[0] == 123)
  assert(rows[0].tag == 1234)
  assert(rows[0].words[0] == 0 && rows[1].tag == 0)
  trace = 0
  words: [3]u32
  update_window(span(&words))
  assert(trace == 12 && words[1] == 123 && words[0] == 0)
  42
}
`
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreter returned %d, want 42", got)
	}
	c := New().WithSource("nested_store.oak", source)
	t.Run("hosted", func(t *testing.T) {
		if _, code, abnormal := buildAndRunFrom(t, "nested_store", c); abnormal || code != 42 {
			t.Fatalf("exit=(%d,%t), want 42", code, abnormal)
		}
	})
	t.Run("mixed", func(t *testing.T) {
		requireArm64Host(t)
		// Exercise the corrected C store calling the Oak-generated ARM64
		// index worker, including its mutations of the shared trace.
		t.Setenv("OAK_NATIVE_ONLY", "step")
		mixed := c.WithNativeBodies().WithNativeAsm()
		native, err := mixed.EmitNative(HostObjectFormat()).Get()
		if err != nil || len(native.Object) == 0 {
			t.Fatalf("native step worker: %v, object bytes %d", err, len(native.Object))
		}
		if _, code, abnormal := buildAndRunFrom(t, "nested_store", mixed); abnormal || code != 42 {
			t.Fatalf("exit=(%d,%t), want 42", code, abnormal)
		}
	})
}

// A checked intermediate projection traps before the RHS. The final bounds
// check runs after the RHS, so a failing assertion there must be observable.
func TestNestedStoreBoundsOrder(t *testing.T) {
	const source = `
Row: type = struct { words: [2]u32 }
pub rhs: (ok: Bool): u32 { assert(ok); u32(1) }
pub update: (rows: [*]Row, row: u32, index: u32): () {
  rows[row].words[index] = rhs(false)
}
main: (): i32 {
  rows: [1]Row
  update(span(&rows), ROW, 7)
  42
}
`
	for _, test := range []struct {
		name      string
		row       string
		assertion bool
	}{{"intermediate", "1", false}, {"final", "0", true}} {
		t.Run(test.name, func(t *testing.T) {
			c := New().WithSource("store_bounds.oak", strings.Replace(source, "ROW", test.row, 1))
			binary := buildE2EBinary(t, "store_bounds", c)
			out, err := exec.Command(binary).CombinedOutput()
			if _, stopped := err.(*exec.ExitError); !stopped || strings.Contains(string(out), "assertion failed") != test.assertion {
				t.Fatalf("program returned %v with %q, want trap with assertion=%t", err, out, test.assertion)
			}
		})
	}
}
