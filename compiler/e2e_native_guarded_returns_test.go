package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A function without a value that returns from inside sixteen
// conditionals of two paths is joined by the lowering (docs/spec/
// 10-syntax.md section 15): each return sets the function's flag. The
// verifier read that flag as a conditional holding the flag before it
// twice, so the terms it decided doubled with each return, and the native
// build of sixteen took a minute and of ninety did not end
// (docs/spec/94-assembler.md §9, "The flag of a joined return"). The unit
// is proven, and the program has the value the returns give it: the
// function writes the number after the first field that holds `x` and
// counts the fields it passed.
func TestE2ENativeGuardedReturnsAreProven(t *testing.T) {
	requireArm64Host(t)
	const fields = 16
	var source strings.Builder
	source.WriteString("store: (has: u32, x: u32, out: [*]u32): () {\n")
	for i := range fields {
		fmt.Fprintf(&source, "  has > u32(%d) ? { x == u32(%d) ? { out[0] = u32(%d); return } }\n", i, i, i+1)
		source.WriteString("  out[1] = out[1] + u32(1)\n")
	}
	source.WriteString("  out[0] = u32(0)\n}\n")
	// The eleventh field holds x: ten are passed. Then no field does and
	// only three are present: all sixteen statements between run.
	fmt.Fprintf(&source, `main: (): i32 {
  cell: [2]u32 = [u32(7), u32(0)]
  store(u32(%d), u32(10), span(&cell))
  found: u32 = cell[0]
  passed: u32 = cell[1]
  store(u32(3), u32(50), span(&cell))
  found == u32(11) && passed == u32(10) && cell[0] == u32(0) && cell[1] == u32(%d) ? 0 | 1
}
`, fields, 10+fields)
	var msgs []string
	comp := New().WithSource("guarded_returns.oak", source.String()).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			msgs = append(msgs, d.Message)
		}
	})
	report := func() string { return strings.Join(msgs, "\n") }
	if _, err := comp.SemanticModel().Get(); err != nil {
		t.Fatalf("the native lane must build the program: %v\n%s", err, report())
	}
	if !strings.Contains(report(), "asm unit store: proven equal to its Oak body") {
		t.Errorf("the unit of the guarded returns is not proven:\n%s", report())
	}
	if failures, abnormal := runNativeLane(t, "guarded_returns", source.String()); abnormal || failures != 0 {
		t.Errorf("the native lane gives %d, want 0 (abnormal %v)\n%s", failures, abnormal, report())
	}
}
