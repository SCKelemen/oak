package codegen

import (
	"sort"
	"testing"
)

// EscapeEveryVariable has the emitter write every variable of the program
// as oak_id_<name> until the test ends (escapeEveryVariable). The test
// must not run in parallel with another: the switch is the package's.
func EscapeEveryVariable(t *testing.T) {
	t.Helper()
	escapeEveryVariable = true
	t.Cleanup(func() { escapeEveryVariable = false })
}

// ReservedNameSamples lists, for the external tests, every name the tables
// of identifiers.go hold and one member of each derived family: the names
// a program must be able to declare anyway.
func ReservedNameSamples() []string {
	seen := map[string]bool{}
	for _, table := range []map[string]bool{cKeywords, cUnderscoreKeywords, unitNames, cLibraryNames, cLibraryFunctions, emitterSymbols} {
		for name := range table {
			seen[name] = true
		}
	}
	for _, family := range emitterFamilies {
		seen[family+"u8"] = true
		seen[family+"oak_u8"] = true
	}
	for stem := range arithmeticStems {
		for operand := range integerNames {
			seen[stem+"_"+operand] = true
		}
	}
	for word := range elementWords {
		seen["view_"+word] = true
		seen["span_"+word] = true
		seen["arr_"+word+"_4"] = true
	}
	for name := range scalarNames {
		seen["assert_eq_"+name] = true
		seen["assert_ne_"+name] = true
	}
	for member := range arm64HelperSources {
		seen["arm64_"+member] = true
	}
	for _, name := range []string{
		"conv_u8_trunc_u32", "conv_i32_bits_u32", "arith_u32_saturating_add", "arith_u32_trapping_add",
		"simd_load_u8x16", "simd_load_u8x16_proven", "simd_splat_u8x16", "simd_any_u8x16",
		"la1_grid", "la1_g", "str_lit_0", "id_int", "id_u8", "id_printf", "oak_id_int", "oak_add_u8", "oak_0_store",
		"OAK_INLINE", "OAK_ARITH_U", "_hidden",
	} {
		seen[name] = true
	}
	out := make([]string, 0, len(seen))
	for name := range seen {
		out = append(out, name)
	}
	sort.Strings(out)
	return out
}
