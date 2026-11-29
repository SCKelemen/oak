package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestFiniteProofShiftsUseOperandWidth(t *testing.T) {
	path := filepath.Join(t.TempDir(), "shifts.oak")
	var source strings.Builder
	for _, width := range []int{8, 16, 32, 64} {
		typ := fmt.Sprintf("u%d", width)
		for _, op := range []struct{ name, symbol string }{{"left", "<<"}, {"right", ">>"}} {
			fmt.Fprintf(&source, "%s%d: (x: %s, count: %s): %s = x %s count\n", op.name, width, typ, typ, typ, op.symbol)
			fmt.Fprintf(&source, "%s%d_boundary: theorem () = %s%d(%s(1), %s(%d)) == %s(0)\n", op.name, width, op.name, width, typ, typ, width, typ)
		}
		fmt.Fprintf(&source, "safe%d: theorem () = right%d(left%d(%s(1), %s(%d)), %s(%d)) == %s(1)\n", width, width, width, typ, typ, width-1, typ, width-1, typ)
	}
	source.WriteString("main: (): i32 = 0\n")
	if err := os.WriteFile(path, []byte(source.String()), 0600); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--solver", "go", "--cross", "none", path)
	if code != 1 {
		t.Fatalf("status %d: %s", code, out)
	}
	for _, width := range []int{8, 16, 32, 64} {
		for _, op := range []string{"left", "right"} {
			want := fmt.Sprintf("open      %s%d_boundary: evaluation failed at (no parameters): shift count out of range", op, width)
			if !strings.Contains(out, want) {
				t.Errorf("missing %q in %s", want, out)
			}
		}
		want := fmt.Sprintf("decided   safe%d:", width)
		if !strings.Contains(out, want) {
			t.Errorf("missing %q in %s", want, out)
		}
	}
}
