package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// Equality must visit the final element, even when many siblings precede it.
func TestProveWideAggregateEquality(t *testing.T) {
	const src = `late: (x: u32): [65]u32 {
  a: [65]u32
  a[64] = x
  a
}
different: theorem (x: u32) { x != u32(1) || late(x) == late(u32(0)) }
identical: theorem (x: u32) { late(x) == late(x) }
main: (): i32 = 0
`
	path := filepath.Join(t.TempDir(), "aggregate.oak")
	if err := os.WriteFile(path, []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--cross", "go", path)
	if code != 1 || strings.Contains(out, "disagrees") {
		t.Fatalf("unexpected exit %d or disagreement:\n%s", code, out)
	}
	for _, want := range []string{"refuted   different: counterexample x=1", "decided   identical:"} {
		if !strings.Contains(out, want) {
			t.Errorf("missing %q:\n%s", want, out)
		}
	}
}

// A trailing child can replace its parent's frame. A chain of one-field
// records therefore needs just one frame, independent of the wrapper count.
func TestProveDeepAggregateEquality(t *testing.T) {
	var src strings.Builder
	src.WriteString("Layer0: type = struct { value: u32 }\n")
	for i := 1; i <= 70; i++ {
		fmt.Fprintf(&src, "Layer%d: type = struct { inner: Layer%d }\n", i, i-1)
	}
	src.WriteString("different: theorem (x: Layer70, y: Layer70) { x == y }\n")
	src.WriteString("identical: theorem (x: Layer70) { x == x }\nmain: (): i32 = 0\n")
	path := filepath.Join(t.TempDir(), "layers.oak")
	if err := os.WriteFile(path, []byte(src.String()), 0600); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--cross", "go", path)
	if code != 1 || !strings.Contains(out, "refuted   different:") || !strings.Contains(out, "decided   identical:") || strings.Contains(out, "disagrees") {
		t.Fatalf("unexpected exit %d or verdict:\n%s", code, out)
	}
}
