package compiler

import (
	"strings"
	"testing"
)

// A kernel's span access that is not independent across grid positions is
// found by the Metal emitter's checker, which returned an error with the
// access spelled in its text and no node: the diagnostic had no place. It
// is at the access.
func TestAKernelIndependenceErrorIsAtTheAccess(t *testing.T) {
	const source = "acc: (gid: u32, x: []f32, y: [*]f32): () (kernel) = {\n  y[0] = y[0] + x[gid]\n}\n\nmain: (): i32 = 0\n"
	d := diagnosticThatSays(t, checkedDiagnosticsOf(t, New().WithSource("main.oak", source)), CodeKernelIndependence, "span y is accessed at 0")
	line := strings.Split(source, "\n")[1]
	if d.Range.Start.Line != 1 || d.Range.Start.Character < strings.Index(line, "y[0]") || d.Range.Start.Character > strings.Index(line, "y[0]")+len("y[0]") {
		t.Errorf("the error is at %v, want the access y[0] on line 2: %s", d.Range, d.PlainText())
	}
}
