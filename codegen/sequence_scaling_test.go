package codegen

import (
	"fmt"
	"strings"
	"testing"
)

func nestedLiteralPlusProgram(depth int) string {
	var b strings.Builder
	b.WriteString("package main\nmain: (): i32 = ")
	for i := 0; i < depth; i++ {
		if i > 0 {
			b.WriteString(" + ")
		}
		b.WriteString("1")
	}
	b.WriteByte('\n')
	return b.String()
}

func nestedLocalPlusProgram(depth int) string {
	var b strings.Builder
	b.WriteString("package main\nmain: (): i32 {\n  x: i32 = 1\n  ")
	for i := 0; i < depth; i++ {
		if i > 0 {
			b.WriteString(" + ")
		}
		b.WriteString("x")
	}
	b.WriteString("\n}\n")
	return b.String()
}

func nestedEffectfulCallsProgram(depth int) string {
	var b strings.Builder
	b.WriteString("package main\npure_fn: (x: i32): i32 = x + 1\nmain: (): i32 {\n  ")
	for i := 0; i < depth; i++ {
		if i > 0 {
			b.WriteString(" + ")
		}
		fmt.Fprintf(&b, "pure_fn(%d)", i)
	}
	b.WriteString("\n}\n")
	return b.String()
}

func sequenceNodesFor(t *testing.T, src string) uint64 {
	t.Helper()
	before := sequenceEffectNodes.Load()
	_ = generateC(t, src)
	return sequenceEffectNodes.Load() - before
}

// TestSequencingCostIsLinearInExpressionDepth guards against the O(D^2)
// regression where sensitiveMembers re-walked subtrees at every nesting level
// of a deep expression (compiler-pipeline.md finding F7).
func TestSequencingCostIsLinearInExpressionDepth(t *testing.T) {
	for _, shape := range []struct {
		name    string
		program func(int) string
	}{
		{"literal_plus", nestedLiteralPlusProgram},
		{"local_plus", nestedLocalPlusProgram},
		{"effectful_calls", nestedEffectfulCallsProgram},
	} {
		t.Run(shape.name, func(t *testing.T) {
			small := sequenceNodesFor(t, shape.program(250))
			large := sequenceNodesFor(t, shape.program(1000))
			t.Logf("effect nodes summarized: %d for depth 250, %d for depth 1000 (%.2fx)", small, large, float64(large)/float64(small))
			if small == 0 {
				t.Fatal("sequencing summarized no nodes for depth 250: counter is not counting")
			}
			if 10*large > 44*small {
				t.Fatalf("cost(1000) = %d exceeds 4.4 x cost(250) = %d: sequencing is not linear in expression depth", large, small)
			}
		})
	}
}
