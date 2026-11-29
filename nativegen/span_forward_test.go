package nativegen

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

func TestForwardSpanOnlyAcrossStableOperands(t *testing.T) {
	functions := map[string]*ast.FunctionStatement{"take": {}, "pair": {}, "step": {}}
	for _, tc := range []struct {
		name, bound, next string
		forward           bool
	}{
		{"first argument may have effects", "step()", "take(w)", true},
		{"literal before effectful bound", "step()", "pair(17, w)", true},
		{"identifier before read-only bound", "n", "pair(n, w)", true},
		{"eager arithmetic", "n", "n + take(w) * n", true},
		{"identifier before effectful bound", "step()", "pair(n, w)", false},
		{"call before reading bound", "n", "pair(step(), w)", false},
		{"conditional arm", "n", "flag ? take(w) | 0", false},
		{"short circuit operand", "n", "flag && take(w)", false},
		{"second use", "n", "take(w) + take(w)", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := "f: (s: []u8, n: u32, flag: Bool): u32 {\n w: []u8 = subslice(s, " + tc.bound + ", 1)\n " + tc.next + "\n}"
			p := parser.New(scanner.New(src))
			tree := p.ParseProgram()
			if err := p.Errors(); len(err) != 0 {
				t.Fatal(err)
			}
			_, got := forwardSingleUseSpans(tree.Statements[0].(*ast.FunctionStatement).Body, functions)
			if got != tc.forward {
				t.Errorf("forwarded = %v, want %v", got, tc.forward)
			}
		})
	}
}

// A block declares one span per call. Restore the original argument nodes
// and statement list between iterations so the timed pass sees the same AST.
func BenchmarkForwardSingleUseSpans(b *testing.B) {
	for _, n := range []int{8, 64, 256} {
		b.Run(fmt.Sprint(n), func(b *testing.B) {
			var source strings.Builder
			source.WriteString("f: (buf: []u8): () {\n")
			for i := 0; i < n; i++ {
				fmt.Fprintf(&source, "w%d: []u8 = subslice(buf, 0, 1)\nuse(w%d)\n", i, i)
			}
			source.WriteString("}\n")
			p := parser.New(scanner.New(source.String()))
			fn := p.ParseProgram().Statements[0].(*ast.FunctionStatement)
			if errs := p.Errors(); len(errs) > 0 {
				b.Fatal(errs)
			}
			body := fn.Body.(*ast.BlockExpression)
			original := append([]ast.Statement(nil), body.Block.Statements...)
			stmts := make([]ast.Statement, len(original))
			calls := make([]*ast.InvocationExpression, 0, n)
			arguments := make([]ast.Expression, 0, n)
			for _, s := range original {
				if e, ok := s.(*ast.ExpressionStatement); ok {
					call := e.Expression.(*ast.InvocationExpression)
					calls = append(calls, call)
					arguments = append(arguments, call.Arguments[0])
				}
			}
			functions := map[string]*ast.FunctionStatement{"use": {}}
			b.ReportAllocs()
			for b.Loop() {
				copy(stmts, original)
				body.Block.Statements = stmts
				for i, call := range calls {
					call.Arguments[0] = arguments[i]
				}
				if _, changed := forwardSingleUseSpans(body, functions); !changed || len(body.Block.Statements) != n {
					b.Fatal("lost a direct forwarding opportunity")
				}
			}
		})
	}
}
