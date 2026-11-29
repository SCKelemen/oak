package typechecker

import (
	"fmt"
	"strings"
	"testing"
)

func TestCaptureSummariesPropagateThroughRecursiveCallers(t *testing.T) {
	const source = `
entry: (): i32 = left()
left: (): i32 = right()
right: (): i32 = left() + leaf()
unrelated: (): i32 = i32(1)
leaf: (): i32 = externalRead()
`
	tc := setupTypeChecker(source)
	tc.env.Set("externalRead", &TypeScheme{
		Type:                   &FunctionType{ReturnType: &PrimitiveType{Name: "i32"}},
		GeneralizationBarriers: GeneralizationRegionBound,
	})
	tc.CheckProgram(parseProgram(source))
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatal(errors)
	}
	for _, name := range []string{"entry", "left", "right", "leaf", "unrelated"} {
		scheme, ok := tc.env.Get(name)
		if !ok {
			t.Fatalf("missing function %s", name)
		}
		want := name != "unrelated"
		full := scheme.GeneralizationBarriers&GeneralizationRegionBound != 0
		template := tc.templateBarriers[name]&GeneralizationRegionBound != 0
		if full != want || template != want {
			t.Errorf("%s: full barrier %v, template barrier %v, want %v", name, full, template, want)
		}
	}
}

// Check the same chain of functions in both declaration orders. The leaf
// reads a package global, whose capture is visible to every caller.
func BenchmarkForwardCaptureChain(b *testing.B) {
	for _, count := range []int{16, 64, 256} {
		for _, order := range []string{"callers-first", "callees-first"} {
			var src strings.Builder
			src.WriteString("seed: i32 = i32(1)\n")
			for i := range count {
				n := i
				if order == "callees-first" {
					n = count - i - 1
				}
				body := "seed"
				if n+1 < count {
					body = fmt.Sprintf("chain%d()", n+1)
				}
				fmt.Fprintf(&src, "chain%d: (): i32 = %s\n", n, body)
			}
			input := src.String()
			b.Run(fmt.Sprintf("%s/%d", order, count), func(b *testing.B) {
				b.ReportAllocs()
				for b.Loop() {
					b.StopTimer()
					program := parseProgram(input)
					tc := setupTypeChecker(input)
					b.StartTimer()
					tc.CheckProgram(program)
					b.StopTimer()
					if errors := tc.Errors(); len(errors) != 0 {
						b.Fatal(errors)
					}
					if scheme, ok := tc.env.Get("chain0"); !ok || scheme.GeneralizationBarriers == 0 {
						b.Fatal("the capture did not reach chain0")
					}
					b.StartTimer()
				}
			})
		}
	}
}
