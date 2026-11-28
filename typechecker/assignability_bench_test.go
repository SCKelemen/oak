package typechecker

import "testing"

func BenchmarkValueAssignability(b *testing.B) {
	u8 := &PrimitiveType{Name: "u8"}
	u32 := &PrimitiveType{Name: "u32"}
	sum := &UnionType{Types: []Type{u8, u32}}
	product := &IntersectionType{}
	for range 10 {
		product.Types = append(product.Types, sum)
	}
	tc := setupTypeChecker("")
	for _, c := range []struct {
		name     string
		from, to Type
		want     bool
	}{
		{"widen", u8, u32, true},
		{"reject_product", product, u32, false},
		{"bottom_to_product", &NeverType{}, product, true},
	} {
		b.Run(c.name, func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if tc.isAssignable(c.from, c.to) != c.want {
					b.Fatal("incorrect assignability decision")
				}
			}
		})
	}
}
