package typechecker

import "testing"

// The names a plain call is typed by (docs/spec/83-modules.md section 3.4):
// every family the checker recognizes by the callee's spelling, and none of
// the names a program's binding already takes or a helper of the C backend.
func TestCallBuiltinNames(t *testing.T) {
	for _, name := range []string{
		"len", "view", "span", "subslice", "view_as", "span_as", "str_bytes", "str_from_utf8",
		"is_valid_utf8", "assert", "assert_eq", "assert_ne", "static_assert", "volatile_zero",
		"address_of", "test_launch", "lane", "barrier", "simd_shuffle_xor",
		"u8_trunc_u32", "u8_checked_u32", "i64_bits_u64", "u32_bits_f32",
		"u32_checked_add", "i64_saturating_mul", "u8_trapping_sub",
		"atomic_load_relaxed", "atomic_store_release", "atomic_compare_exchange_relaxed_relaxed",
	} {
		if !CallBuiltinName(name) {
			t.Errorf("%s is typed as a builtin by its name and CallBuiltinName does not say so", name)
		}
	}
	for _, name := range []string{
		// A float intrinsic steps aside for a binding of the program.
		"min", "max", "abs", "sqrt", "fma",
		// A layout query is written with a type argument.
		"size_of", "align_of", "offset_of",
		// Helpers of the emitted C, not builtins of Oak.
		"add_u32", "index", "store", "assert_eq_u32",
		// Types, not calls; and ordinary names.
		"u8", "string", "main", "helper", "u32_checked", "atomic_load",
	} {
		if CallBuiltinName(name) {
			t.Errorf("CallBuiltinName(%q) is true", name)
		}
	}
	for _, name := range []string{"size_of", "align_of", "offset_of"} {
		if !LayoutQueryName(name) {
			t.Errorf("LayoutQueryName(%q) is false", name)
		}
	}
	for _, name := range []string{"u8", "i64", "u128", "f32", "f16", "int", "uptr", "byte", "rune", "string"} {
		if !ConstructorTypeName(name) {
			t.Errorf("ConstructorTypeName(%q) is false", name)
		}
	}
	for _, name := range []string{"Bool", "len", "u7", "str"} {
		if ConstructorTypeName(name) {
			t.Errorf("ConstructorTypeName(%q) is true", name)
		}
	}
}
