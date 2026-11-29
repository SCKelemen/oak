package compiler

import "testing"

func TestQuantifiedUnitPayload(t *testing.T) {
	const src = `Mode: type = Off: () | On
mark: (n: [*]u32): () { n[0] = n[0] + 1 }
matches: (m: Mode): Bool {
	m ?
	  | .Off(u) => { .Off(u) == m }
	  | .On => false
}
main: (): u32 {
  count: [1]u32
  off: Mode = .Off(mark(span(&count)))
  found := exists (m: Mode) { m == off }
  all := forall (m: Mode) { m == off || m == .On }
  found && all && matches(off) ? count[0] | 99
}`
	if got := interpretChecked(t, src); got != 1 {
		t.Fatalf("interpreter returned %d, want exactly one unit-producing call", got)
	}
	if got, abnormal := buildAndRun(t, "quant_unit", src); abnormal || got != 1 {
		t.Fatalf("C returned %d, abnormal %t, want 1", got, abnormal)
	}
}
