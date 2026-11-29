package typechecker

import (
	"strconv"
	"testing"

	"github.com/SCKelemen/oak/object"
)

// Rotation and one adjacent swap can permute the parameters arbitrarily.
// No permutation stores its borrowed arguments unless a variant names one.
func permutationBorrowType(width int, storesFirst bool) (*TypeEnvironment, Type) {
	tc := New(object.NewEnvironment())
	def := &object.ADTType{Name: "Orbit", TypeParams: make([]string, width)}
	params := make([]Type, width)
	input := make([]Type, width)
	u8 := &PrimitiveType{Name: "u8"}
	view := &ArrayType{IsSlice: true, ElementType: u8}
	for i := range width {
		def.TypeParams[i] = "P" + strconv.Itoa(i)
		params[i] = &ADTType{Name: def.TypeParams[i]}
		input[i] = u8
		if i >= width/2 {
			input[i] = view
		}
	}
	rotate := append(append([]Type{}, params[1:]...), params[0])
	swap := append([]Type{}, params...)
	swap[0], swap[1] = swap[1], swap[0]
	payloads := map[string]Type{
		"Rotate": &GenericType{Name: def.Name, TypeArgs: rotate},
		"Swap":   &GenericType{Name: def.Name, TypeArgs: swap},
	}
	for _, variant := range []string{"Done", "Rotate", "Swap"} {
		def.Variants = append(def.Variants, &object.ADTVariantDef{Name: variant})
	}
	if storesFirst {
		def.Variants = append(def.Variants, &object.ADTVariantDef{Name: "Value"})
		payloads["Value"] = params[0]
	}
	tc.adtTypes[def.Name], tc.adtPayloadTypes[def.Name] = def, payloads
	return tc.Env(), &GenericType{Name: def.Name, TypeArgs: input}
}

func BenchmarkBorrowPresencePermutations(b *testing.B) {
	for _, stored := range []bool{false, true} {
		b.Run("stored="+strconv.FormatBool(stored), func(b *testing.B) {
			for _, width := range []int{4, 8, 12} {
				b.Run(strconv.Itoa(width), func(b *testing.B) {
					env, app := permutationBorrowType(width, stored)
					b.ReportAllocs()
					for b.Loop() {
						if env.ContainsBorrowStorage(app) != stored {
							b.Fatal("wrong borrow classification")
						}
					}
				})
			}
		})
	}
}

func TestBorrowPresencePermutations(t *testing.T) {
	env, app := permutationBorrowType(12, false)
	allocs := testing.AllocsPerRun(3, func() { env.ContainsBorrowStorage(app) })
	if allocs > 500 {
		t.Fatalf("12-parameter phantom orbit allocated %.0f times", allocs)
	}
	for _, stored := range []bool{false, true} {
		env, app := permutationBorrowType(12, stored)
		if got := env.ContainsBorrowStorage(app); got != stored {
			t.Fatalf("storesFirst=%v: got %v", stored, got)
		}
	}
}

func TestBorrowPresenceShadowedParameter(t *testing.T) {
	tc := New(object.NewEnvironment())
	view := &ArrayType{IsSlice: true, ElementType: &PrimitiveType{Name: "u8"}}
	owned := &PrimitiveType{Name: "i32"}
	for _, name := range []string{"T", "Pair"} {
		tc.adtTypes[name] = &object.ADTType{Name: name, Variants: []*object.ADTVariantDef{{Name: "V"}}}
	}
	tc.adtPayloadTypes["T"] = map[string]Type{"V": view}
	tc.adtTypes["Pair"].TypeParams = []string{"T", "U"}
	tc.adtPayloadTypes["Pair"] = map[string]Type{"V": &ADTType{Name: "T"}}
	for _, c := range []struct {
		args []Type
		want bool
	}{
		{[]Type{owned, view}, false},
		{[]Type{view, owned}, true},
		{[]Type{&ADTType{Name: "T"}, owned}, true},
	} {
		if got := tc.Env().ContainsBorrowStorage(&GenericType{Name: "Pair", TypeArgs: c.args}); got != c.want {
			t.Errorf("Pair%v: got %t, want %t", c.args, got, c.want)
		}
	}
}
