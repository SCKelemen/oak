package typechecker

import (
	"fmt"
	"strings"
	"testing"
)

// Check fresh syntax on each iteration, since checking elaborates the AST.
// Measure a clean file alongside an editor buffer with one stale call per declaration.
func BenchmarkCheckProgramDiagnostics(b *testing.B) {
	for _, count := range []int{32, 128, 512} {
		for _, broken := range []bool{false, true} {
			value := "v"
			label := "clean"
			wantErrors := 0
			if broken {
				value = "true"
				label = "errors"
				wantErrors = count
			}
			var src strings.Builder
			src.WriteString("pass: (v: u8): u8 = v\n")
			for i := 0; i < count; i++ {
				fmt.Fprintf(&src, "f%d: (v: u8): u8 = pass(%s)\n", i, value)
			}
			input := src.String()
			b.Run(fmt.Sprintf("%s/%d", label, count), func(b *testing.B) {
				b.ReportAllocs()
				for b.Loop() {
					b.StopTimer()
					program := parseProgram(input)
					tc := setupTypeChecker(input)
					b.StartTimer()
					tc.CheckProgram(program)
					b.StopTimer()
					if got := len(tc.Errors()); got != wantErrors {
						b.Fatalf("got %d errors checking %d declarations (%s), want %d", got, count, label, wantErrors)
					}
					b.StartTimer()
				}
			})
		}
	}
}
