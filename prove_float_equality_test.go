package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// An aggregate delegates equality to its field or active variant's type.
func TestProveFloatAggregateEquality(t *testing.T) {
	const src = `Cell: type = struct { value: f32 }
Number: type = Empty | Some: f64
cell: (x: f32): Cell = Cell { value: x }
some: (x: f64): Number = .Some(x)
finite: theorem (b: Bool) { cell(b ? f32(1.0) | f32(0.0)) == cell(b ? f32(1.0) | -f32(0.0)) }
nan_finite: theorem (b: Bool) {
  x: Cell = cell(f32_bits_u32(u32(2143289344)))
  b || x == x
}
nan32: theorem (u: u32) { cell(f32_bits_u32(u)) == cell(f32_bits_u32(u)) }
zero64: theorem (u: u64) { u != u64(0) || some(f64_bits_u64(u)) == some(-f64(0.0)) }
main: (): i32 = 0
`
	path := filepath.Join(t.TempDir(), "floats.oak")
	if err := os.WriteFile(path, []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--cross", "go", path)
	if code != 1 || strings.Contains(out, "disagrees") {
		t.Fatalf("unexpected exit %d or disagreement:\n%s", code, out)
	}
	for _, want := range []string{"decided   finite:", "refuted   nan_finite:", "refuted   nan32:", "decided   zero64:"} {
		if !strings.Contains(out, want) {
			t.Errorf("missing %q:\n%s", want, out)
		}
	}
}
