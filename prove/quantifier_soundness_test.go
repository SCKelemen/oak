package prove

import "testing"

func TestQuantifierUninterpretedOpNotProven(t *testing.T) {
	src := `
div_quant_false: theorem (y: u32) { exists (c: u16) { forall (x: u8) { u16_trunc_u32((y + u32(x)) / u32(3)) == c } } }

float_quant_false: theorem (y: f32) { exists (c: u16) { forall (x: u8) { u16_saturating_f32(f32_round_u8(x) + y) == c } } }

main: (): i32 = 0
`
	results, err := Theorems(check(t, src), 0)
	if err != nil {
		t.Fatal(err)
	}
	if len(results) != 2 {
		t.Fatalf("got %d results, want 2: %+v", len(results), results)
	}
	for _, r := range results {
		if r.Status == Decided {
			t.Fatalf("%s: false theorem with uninterpreted op over bound variable must not be decided (%s)", r.Name, r.Detail)
		}
	}
}
