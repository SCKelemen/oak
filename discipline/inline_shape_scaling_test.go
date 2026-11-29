package discipline

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

func inlineShapeFlatProgram(n int) string {
	var b strings.Builder
	for i := 0; i < n; i++ {
		fmt.Fprintf(&b, `fx%d: (x: u64): u64 {
  acc: u64 = x
  i: u32 = u32(0)
  while i < u32(4) {
    acc = acc * u64(%d) + u64(i)
    i = i + u32(1)
  }
  acc > u64(%d) ? acc ^ x | acc + u64(%d)
}
`, i, uint64(6364136223846793005)+2*uint64(i), i, i)
	}
	fmt.Fprintf(&b, "main: (): i32 {\n  r: u64 = fx0(u64(7)) + fx%d(u64(9))\n  (r & u64(1)) == u64(0) ? 0 | 1\n}\n", n-1)
	return b.String()
}

func inlineShapeSpanProgram(n int) string {
	var b strings.Builder
	b.WriteString("P: type = struct { a: u64, b: u32 }\n")
	for i := 0; i < n; i++ {
		fmt.Fprintf(&b, `g%d: (src: []u8, p: P): u64 {
  acc: u64 = p.a + u64(%d)
  at: u32 = u32(0)
  while at < len(src) {
    acc = (acc ^ u64(src[at])) * u64(1099511628211)
    at = at + u32(1)
  }
  acc + u64(p.b)
}
`, i, i)
	}
	b.WriteString("main: (): i32 {\n  data: [4]u8 = [u8(1), u8(2), u8(3), u8(4)]\n  src: []u8 = view(&data)\n  p: P = P { a: u64(1), b: u32(2) }\n")
	fmt.Fprintf(&b, "  r: u64 = g0(src, p) + g%d(src, p)\n  (r & u64(1)) == u64(0) ? 0 | 1\n}\n", n-1)
	return b.String()
}

func inlineShapeLeafProgram(n int) string {
	var b strings.Builder
	for i := 0; i < n; i++ {
		fmt.Fprintf(&b, `fx%d: (x: u64): u64 {
  acc: u64 = x * u64(%d) + u64(%d)
  acc > u64(%d) ? acc ^ x | acc + u64(%d)
}
`, i, uint64(6364136223846793005)+2*uint64(i), i, i, i)
	}
	fmt.Fprintf(&b, "main: (): i32 {\n  r: u64 = fx0(u64(7)) + fx%d(u64(9))\n  (r & u64(1)) == u64(0) ? 0 | 1\n}\n", n-1)
	return b.String()
}

func inlineShapeWorkFor(t *testing.T, source string) (work uint64, accepted int) {
	t.Helper()
	p := parser.New(scanner.New(source))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("parse: %d errors, first: %s", len(errs), errs[0])
	}
	functions := make(map[string]*ast.FunctionStatement)
	for _, stmt := range program.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Name != nil && fn.Receiver == nil {
			functions[fn.Name.Value] = fn
		}
	}
	before := inlineShapeWork.Load()
	for _, fn := range functions {
		if InlineHelperShape(fn, functions) {
			accepted++
		}
	}
	return inlineShapeWork.Load() - before, accepted
}

// TestInlineHelperShapeCostIsLinearInDeclarations guards against the O(N^2)
// regression where collectCallEdges iterated over the entire functions map on
// every InlineHelperShape call (performance.md finding F2).
func TestInlineHelperShapeCostIsLinearInDeclarations(t *testing.T) {
	for _, shape := range []struct {
		name         string
		program      func(int) string
		wantAccepted func(int) int
	}{
		{"flat", inlineShapeFlatProgram, func(int) int { return 0 }},
		{"span", inlineShapeSpanProgram, func(int) int { return 0 }},
		{"leaf", inlineShapeLeafProgram, func(n int) int { return n }},
	} {
		t.Run(shape.name, func(t *testing.T) {
			small, smallAcc := inlineShapeWorkFor(t, shape.program(500))
			large, largeAcc := inlineShapeWorkFor(t, shape.program(2000))
			if smallAcc != shape.wantAccepted(500) || largeAcc != shape.wantAccepted(2000) {
				t.Fatalf("accepted counts = (%d, %d), want (%d, %d)", smallAcc, largeAcc, shape.wantAccepted(500), shape.wantAccepted(2000))
			}
			t.Logf("work: %d for 500 functions, %d for 2000 (%.2fx)", small, large, float64(large)/float64(small))
			if small == 0 {
				t.Fatal("InlineHelperShape recorded no work: counter is not counting")
			}
			if 10*large > 44*small {
				t.Fatalf("cost(2000) = %d exceeds 4.4 x cost(500) = %d: InlineHelperShape is not linear in the number of declarations", large, small)
			}
		})
	}
}
