package compiler

import (
	"fmt"
	"testing"
)

func TestGenericFunctionSpecializationIdentity(t *testing.T) {
	const declarations = `
A: type = First | Last
B: type = Early | Late
weight[P,Q]: (): u8 = u8(11)
weight_A[T]: (): u8 = u8(22)
`
	for _, expression := range []string{
		"weight[A,B]() + weight_A[B]() + weight[A,B]()",
		"weight_A[B]() + weight[A,B]() + weight[A,B]()",
	} {
		t.Run(expression, func(t *testing.T) {
			source := declarations + "\nmain: (): i32 = i32(" + expression + ")"
			model, err := New().WithSource("generic_identity.oak", source).Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			instances := model.TypeChecker.InstantiatedFunctions()
			if len(instances) != 2 || instances[0].Name.Value == instances[1].Name.Value {
				t.Fatalf("expected two distinct specializations, got %d", len(instances))
			}
			if got := interpretChecked(t, source); got != 44 {
				t.Fatalf("interpreted %d, want 44", got)
			}
			if got := buildAndReturn(t, "generic_identity", source); got != 44 {
				t.Fatalf("compiled %d, want 44", got)
			}
		})
	}
}

func TestGenericScalarRefinementIdentity(t *testing.T) {
	const template = `
Even: type = u8 where value %% u8(2) == u8(0)
identity[T]: (v: T): T = v
main: (): i32 {
%s
  i32(u8(x) + y)
}
`
	for i, declarations := range []string{
		"x: Even = identity[Even](Even(u8(4)))\n  y: u8 = identity[u8](u8(3))",
		"y: u8 = identity[u8](u8(3))\n  x: Even = identity(Even(u8(4)))",
	} {
		t.Run(fmt.Sprint(i), func(t *testing.T) {
			source := fmt.Sprintf(template, declarations)
			if got := interpretChecked(t, source); got != 7 {
				t.Fatalf("interpreted %d, want 7", got)
			}
			if got := buildAndReturn(t, "generic_refinement", source); got != 7 {
				t.Fatalf("compiled %d, want 7", got)
			}
		})
	}
}

func BenchmarkGenericFunctionCheck(b *testing.B) {
	for _, calls := range []int{1, 16} {
		source := "identity[T]: (v: T): T = v\nmain: (): u8 {\n"
		for i := 0; i < calls; i++ {
			source += " _ = identity[u8](u8(3))\n"
		}
		source += " u8(7)\n}"
		b.Run(fmt.Sprint(calls), func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if _, err := New().WithSource("specialization.oak", source).Check().Get(); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}
