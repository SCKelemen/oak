package modules

import (
	"slices"
	"testing"
)

// Specialization and DemangleSpecialization are inverse on every tuple of
// names, underscores at either end of a component included, and
// DemangleSpecialization accepts nothing else.
func TestSpecializationRoundTrip(t *testing.T) {
	components := []string{"A", "A_B", "_A", "B_", "u8", "3", "-1", "p__Value", "λ", "example.com/geo"}
	for _, declaration := range components {
		for _, first := range components {
			for _, second := range components {
				symbol := Specialization(declaration, []string{first, second})
				if !Reserved(symbol) {
					t.Fatalf("%q is a name user code could spell", symbol)
				}
				got, args, ok := DemangleSpecialization(symbol)
				if !ok || got != declaration || !slices.Equal(args, []string{first, second}) {
					t.Fatalf("DemangleSpecialization(%q) = (%q, %q, %v), want (%q, [%q %q])", symbol, got, args, ok, declaration, first, second)
				}
			}
		}
	}
	for _, text := range []string{"", "Idx_Thread", "geo__Idx", SpecializationPrefix, SpecializationPrefix + "Idx", SpecializationPrefix + "Idx__Thread", SpecializationPrefix + "Idx____", SpecializationPrefix + "a_b__"} {
		if declaration, args, ok := DemangleSpecialization(text); ok {
			t.Errorf("DemangleSpecialization(%q) = (%q, %q), want a refusal", text, declaration, args)
		}
	}
}
