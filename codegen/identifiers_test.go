package codegen

import (
	"math/rand"
	"regexp"
	"slices"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// sampleNames is a set of Oak identifiers chosen to sit on every edge of
// the two mappings: each reserved name, each reserved name behind each
// prefix an escape or a helper family uses, and ordinary names beside them.
func sampleNames() []string {
	seen := map[string]bool{}
	add := func(name string) {
		if name != "" && !strings.Contains(name, "__") {
			seen[name] = true
		}
	}
	var reserved []string
	for _, table := range []map[string]bool{cKeywords, unitNames, cLibraryNames, cLibraryFunctions, emitterSymbols, arithmeticStems, integerNames} {
		for name := range table {
			reserved = append(reserved, name)
		}
	}
	for _, family := range emitterFamilies {
		reserved = append(reserved, family+"u8", family+"oak_Point", strings.TrimSuffix(family, "_"))
	}
	for _, container := range []string{"view", "span", "arr"} {
		for word := range elementWords {
			reserved = append(reserved, container+"_"+word, container+"_"+word+"_4", container+"_"+word+"s")
		}
	}
	for name := range scalarNames {
		reserved = append(reserved, "assert_eq_"+name, "assert_ne_"+name)
	}
	for stem := range arithmeticStems {
		for operand := range integerNames {
			reserved = append(reserved, stem+"_"+operand)
		}
	}
	reserved = append(reserved,
		"conv_u8_trunc_u32", "conv_i32_bits_u32", "conv_op_code", "arith_u32_checked_add", "arith_meter",
		"simd_load_u8x16", "simd_load_u8x16_proven", "simd_valid", "arm64_rev32", "arm64_isb", "arm64_boot",
		"view_sum", "span_fill", "arr_ange", "assert_eq_point", "assert_ok", "cpu_count", "host", "widen",
		"la1_grid", "la12_a0", "lab", "str_lit_0", "str_lit_12", "str_lit_x", "time", "index", "x", "value", "total",
		"max_u32", "Point", "Option_u32", "id", "id_pool_allocate", "user_name", "oak", "OAK", "OAK_INLINE", "π")
	for _, name := range reserved {
		add(name)
		for _, prefix := range []string{"oak_", "oak_id_", "oak_0_", "id_", "_", "0_", "x_"} {
			if prefix == "0_" {
				continue // not an identifier; cSymbol's escaped spelling is checked directly
			}
			add(prefix + name)
		}
	}
	out := make([]string, 0, len(seen))
	for name := range seen {
		out = append(out, name)
	}
	sort.Strings(out)
	return out
}

// A value name maps to itself or to oak_id_<name>, never to a spelling the
// translation unit already uses, and no two names share a spelling.
func TestValueNamesAreInjectiveAndUnreserved(t *testing.T) {
	owner := map[string]string{}
	for _, name := range sampleNames() {
		c := cIdent(name)
		if prior, taken := owner[c]; taken {
			t.Fatalf("%q and %q are both emitted as %q", prior, name, c)
		}
		owner[c] = name
		if c != name && c != valueEscape+name {
			t.Errorf("cIdent(%q) = %q: neither the name nor its escape", name, c)
		}
		if c == name && reservedValue(c) {
			t.Errorf("cIdent(%q) leaves a reserved spelling", name)
		}
		if cKeywords[c] || unitNames[c] || cLibraryNames[c] {
			t.Errorf("cIdent(%q) = %q is a C keyword or a name the unit defines", name, c)
		}
	}
}

// A symbol name maps to oak_<name> or oak_0_<name>: never to a name the
// emitter may define, never to the escaped spelling of a value, and no two
// names share a spelling.
func TestSymbolNamesAreInjectiveAndUnreserved(t *testing.T) {
	values := map[string]string{}
	for _, name := range sampleNames() {
		values[cIdent(name)] = name
		if cLibraryFunctions[name] {
			// A variable spelled like a C library declaration is escaped
			// as a reserved value is, in a unit with such a top-level
			// binding (cVariable).
			values[valueEscape+name] = name
		}
	}
	owner := map[string]string{}
	for _, name := range sampleNames() {
		c := cSymbol("main", name)
		if prior, taken := owner[c]; taken {
			t.Fatalf("%q and %q are both emitted as %q", prior, name, c)
		}
		owner[c] = name
		switch {
		case c == "oak_"+name:
			if reservedSymbol(name) {
				t.Errorf("cSymbol(%q) = %q, which the emitter may define", name, c)
			}
		case c == symbolEscape+name:
			if !reservedSymbol(name) {
				t.Errorf("cSymbol(%q) escapes a free name", name)
			}
		default:
			t.Errorf("cSymbol(%q) = %q: neither oak_<name> nor its escape", name, c)
		}
		if value, clash := values[c]; clash {
			t.Errorf("cSymbol(%q) = %q is also the value spelling of %q", name, c, value)
		}
	}
	// The escaped spelling is no method's, no lifted literal's and no
	// addressed global's: those put a nonzero length, `lit` or `g` after the
	// digit where the escape has an underscore.
	for _, name := range []string{"6Handle_merge", "0lit_3", "0g_total", "10Collection_len"} {
		if got := cSymbol("main", name); got != "oak_"+name || strings.HasPrefix(got, symbolEscape) {
			t.Errorf("cSymbol(%q) = %q: a compiler name must pass through", name, got)
		}
	}
}

// The spellings existing programs rely on are unchanged, and the ones the
// review found colliding are not.
func TestSymbolAndValueSpellings(t *testing.T) {
	symbols := []struct{ pkg, name, want string }{
		{"main", "main", "oak_main"},
		{"", "max_u32", "oak_max_u32"},
		{"main", "add", "oak_add"},
		{"main", "id_pool_allocate", "oak_id_pool_allocate"},
		{"main", "eq_point", "oak_eq_point"},
		{"main", "record_field", "oak_record_field"},
		{"main", "conv_op_code", "oak_conv_op_code"},
		{"main", "total_order_reflexive", "oak_total_order_reflexive"},
		{"main", "Option_u32", "oak_Option_u32"},
		// A helper family is held to its grammar, so the names beside it
		// stay the program's: none of these is a name the emitter can write.
		{"main", "simd_valid", "oak_simd_valid"},
		{"main", "arm64_boot", "oak_arm64_boot"},
		{"main", "view_sum", "oak_view_sum"},
		{"main", "span_owner_of", "oak_span_owner_of"},
		{"main", "assert_eq_point", "oak_assert_eq_point"},
		{"main", "assert_ok", "oak_assert_ok"},
		{"main", "cpu_count", "oak_cpu_count"},
		{"main", "add_one", "oak_add_one"},
		{"main", "field_offset", "oak_field_offset"},
		{"main", "layout_for", "oak_layout_for"},
		{"main", "layout_models", "oak_layout_models"},
		{"main", "volatile_zero", "oak_volatile_zero"},
		{"main", "volatile_zero_all", "oak_volatile_zero_all"},
		{"main", "volatile_read", "oak_volatile_read"},
		{"main", "std__option_uor", "oak_std__option_uor"},
		{"main", "__oak_spec__add__u8__", "oak___oak_spec__add__u8__"},
		{"main", "0lit_0", "oak_0lit_0"},
		{"main", "6Handle_merge", "oak_6Handle_merge"},
		{"geometry", "area", "oak_geometry_area"},
		// compiler-pipeline F4 and c-backend finding 11.
		{"main", "add_u8", "oak_0_add_u8"},
		{"main", "neg_i64", "oak_0_neg_i64"},
		{"main", "shl_u32", "oak_0_shl_u32"},
		{"main", "store", "oak_0_store"},
		// The checked index helper is oak_0index, whose digit keeps oak_index
		// for a function named index (docs/spec/90-backend.md section 8).
		{"main", "index", "oak_index"},
		{"main", "report", "oak_0_report"},
		{"main", "assert", "oak_0_assert"},
		{"main", "assert_eq_u32", "oak_0_assert_eq_u32"},
		{"main", "lv_idx", "oak_0_lv_idx"},
		{"main", "cstr_len", "oak_0_cstr_len"},
		{"main", "eq_string", "oak_0_eq_string"},
		{"main", "is_valid_utf8", "oak_0_is_valid_utf8"},
		{"main", "pun_i32", "oak_0_pun_i32"},
		{"main", "view_index_u8", "oak_0_view_index_u8"},
		{"main", "view_u8", "oak_0_view_u8"},
		{"main", "arr_u8_2", "oak_0_arr_u8_2"},
		{"main", "Bool_True", "oak_0_Bool_True"},
		{"main", "Comparison", "oak_0_Comparison"},
		{"main", "conv_u8_trunc_u32", "oak_0_conv_u8_trunc_u32"},
		{"main", "arith_u32_saturating_add", "oak_0_arith_u32_saturating_add"},
		{"main", "simd_load_u8x16", "oak_0_simd_load_u8x16"},
		{"main", "simd_load_u8x16_proven", "oak_0_simd_load_u8x16_proven"},
		{"main", "arm64_rev32", "oak_0_arm64_rev32"},
		{"main", "span_oak_Point", "oak_0_span_oak_Point"},
		{"main", "span_store_u8", "oak_0_span_store_u8"},
		{"main", "view_void_ptr", "oak_0_view_void_ptr"},
		{"main", "view_Atomic_u32", "oak_0_view_Atomic_u32"},
		{"main", "arr_oak_arr_u8_2_2", "oak_0_arr_oak_arr_u8_2_2"},
		{"main", "arr_slice_low", "oak_0_arr_slice_low"},
		{"main", "assert_ne_Bool", "oak_0_assert_ne_Bool"},
		{"main", "cpu_init", "oak_0_cpu_init"},
		{"main", "host_write", "oak_0_host_write"},
		{"main", "layout_off_Point_x", "oak_0_layout_off_Point_x"},
		{"main", "layout_models_disagree_size_of_Ring", "oak_0_layout_models_disagree_size_of_Ring"},
		{"main", "volatile_zero_bytes", "oak_0_volatile_zero_bytes"},
		{"main", "volatile_zero_u8", "oak_0_volatile_zero_u8"},
		{"main", "volatile_zero_0oak_Cell", "oak_0_volatile_zero_0oak_Cell"},
		{"main", "view_at_oak_Point", "oak_0_view_at_oak_Point"},
		{"main", "span_suffix_u8", "oak_0_span_suffix_u8"},
		{"main", "view_0oak_slab_SlabSlot", "oak_0_view_0oak_slab_SlabSlot"},
		{"main", "tramp_ping_pong", "oak_0_tramp_ping_pong"},
		{"main", "const_CLOCK_MONOTONIC", "oak_0_const_CLOCK_MONOTONIC"},
		{"main", "u8x16", "oak_0_u8x16"},
		// oak__seq_0 is a sequencing temporary: a leading underscore after
		// the prefix is the compiler's `__`.
		{"main", "_seq_0", "oak_0__seq_0"},
		{"main", "_hidden", "oak_0__hidden"},
		{"geometry", "_hidden", "oak_0_geometry__hidden"},
		{"main", "id_int", "oak_0_id_int"},
		{"main", "id_printf", "oak_0_id_printf"},
		{"view", "u8", "oak_0_view_u8"},
	}
	for _, c := range symbols {
		if got := cSymbol(c.pkg, c.name); got != c.want {
			t.Errorf("cSymbol(%q, %q) = %q, want %q", c.pkg, c.name, got, c.want)
		}
	}
	values := []struct{ name, want string }{
		{"x", "x"}, {"value", "value"}, {"time", "time"}, {"index", "index"}, {"printf", "printf"},
		{"state", "state"}, {"len", "len"}, {"base", "base"}, {"tag", "tag"},
		{"oak__seq_0", "oak__seq_0"}, {"__oak_tail_1", "__oak_tail_1"}, {"std__limit", "std__limit"},
		{"int", "oak_id_int"}, {"register", "oak_id_register"}, {"double", "oak_id_double"},
		{"errno", "oak_id_errno"}, {"stdout", "oak_id_stdout"}, {"NULL", "oak_id_NULL"},
		{"EOF", "oak_id_EOF"}, {"INT8_MIN", "oak_id_INT8_MIN"}, {"u8", "oak_id_u8"},
		{"string", "oak_id_string"}, {"Bool", "oak_id_Bool"}, {"size_t", "oak_id_size_t"},
		{"core_slice", "oak_id_core_slice"}, {"str_lit_0", "oak_id_str_lit_0"},
		{"_hidden", "oak_id__hidden"}, {"oak_assert", "oak_id_oak_assert"},
		{"oak_id_int", "oak_id_oak_id_int"}, {"OAK_INLINE", "oak_id_OAK_INLINE"},
		{"typeof", "oak_id_typeof"}, {"asm", "oak_id_asm"}, {"fabs", "oak_id_fabs"},
	}
	for _, c := range values {
		if got := cIdent(c.name); got != c.want {
			t.Errorf("cIdent(%q) = %q, want %q", c.name, got, c.want)
		}
	}
}

// An FFI symbol keeps its spelling, so one the generated C already uses is
// refused rather than renamed (docs/spec/92-ffi.md sections 2.3 and 2.9).
func TestFFISymbolClaim(t *testing.T) {
	cases := []struct {
		symbol  string
		extern  bool
		claimed bool
	}{
		{"oak_ml_add", false, false},
		{"mylib_scale", false, false},
		{"SysTick_Handler", false, false},
		{"oak_answer", false, false},
		{"memcpy", false, false}, // a freestanding program may provide the C library's
		{"sqrt", false, false},
		{"int", false, true},
		{"register", true, true},
		{"_Bool", true, true},
		{"u8", false, true},
		{"string", true, true},
		{"core_slice", true, true},
		{"str_lit_0", false, true},
		{"main", false, true},
		{"OAK_INLINE", false, true},
		{"oak_add_u8", false, true},
		{"oak_add_u8", true, true},
		{"oak_assert", true, true},
		{"oak_view_u8", false, true},
		{"oak_id_x", false, true},
		{"oak_0_store", true, true},
		{"oak__seq_0", false, true},
		{"oak_host_write_call", false, true},
		// An extern binding names the C library, the emitter's shims, and
		// whatever a runtime calls its own entry points.
		{"main", true, false},
		{"printf", true, false},
		{"puts", true, false},
		{"malloc", true, false},
		{"sqrtf", true, false},
		{"oak_host_write_call", true, false},
		{"oak_host_read", true, false},
		{"oak_test_host_discard", true, false},
		{"oak_time_native_realtime_nanos", true, false},
		{"oak_net_port", true, false},
		{"oak_e2_hello", true, false},
	}
	for _, c := range cases {
		claim := FFISymbolClaim(c.symbol, c.extern)
		if (claim != "") != c.claimed {
			t.Errorf("FFISymbolClaim(%q, extern=%v) = %q, want claimed=%v", c.symbol, c.extern, claim, c.claimed)
		}
	}
}

// DeclaredSymbols names what the C stage holds an FFI symbol against: the
// functions and the top-level bindings, under the spellings the generated
// C gives them.
func TestDeclaredSymbols(t *testing.T) {
	source := `
counter: u32 = 0
printf: u32 = 40
int: u32 = 1
answer: (): i32 = 42
store: (x: u32): u32 = x
puts: (s: c.String): c.Int = c.extern("puts")
`
	p := parser.New(scanner.New(source))
	program := p.ParseProgram()
	if len(p.Errors()) > 0 {
		t.Fatalf("parser errors: %v", p.Errors())
	}
	declared := DeclaredSymbols(program, "main")
	want := map[string]string{
		"counter":       "the top-level binding counter",
		"oak_id_printf": "the top-level binding printf",
		"oak_id_int":    "the top-level binding int",
		"oak_answer":    "the function answer",
		"oak_0_store":   "the function store",
	}
	for symbol, owner := range want {
		if declared[symbol] != owner {
			t.Errorf("DeclaredSymbols[%q] = %q, want %q", symbol, declared[symbol], owner)
		}
	}
	if len(declared) != len(want) {
		t.Errorf("DeclaredSymbols = %v, want exactly %v", declared, want)
	}
}

// A variable is spelled by its name and by the unit: in a unit with a
// top-level binding spelled like a function of the C library, the binding
// and every other variable of that name are escaped, so that a binder
// which hides the binding in Oak hides it in C. Fields are not variables.
func TestVariablesShareTheBindingsSpelling(t *testing.T) {
	source := `
time: u32 = 40
count: u32 = 1
main: (): i32 = 42
`
	p := parser.New(scanner.New(source))
	program := p.ParseProgram()
	if len(p.Errors()) > 0 {
		t.Fatalf("parser errors: %v", p.Errors())
	}
	cg := New("main", nil)
	cg.prepareNames(program, nil)
	for name, want := range map[string]string{
		"time":   "oak_id_time", // the binding, and a binder that hides it
		"count":  "count",
		"printf": "printf", // no binding of that name in this unit
		"int":    "oak_id_int",
	} {
		if got := cg.cVariable(name); got != want {
			t.Errorf("cVariable(%q) = %q, want %q", name, got, want)
		}
	}
	if got := cIdent("time"); got != "time" {
		t.Errorf("a field named time is %q, want time", got)
	}
	if got := New("main", nil).cVariable("time"); got != "time" {
		t.Errorf("cVariable(time) = %q in a unit without the binding, want time", got)
	}
}

// Two element types of one unit never share a fragment in the names of
// their containers, whatever their spellings and whichever is asked for
// first (codegen/arrays.go, elementIdent). The first to ask keeps the
// mangled spelling, so a unit without such a pair is named as it always
// was; TestArrayWrapperNameMangling holds those names.
func TestElementFragmentsAreInjective(t *testing.T) {
	// Each group mangles to one fragment. The first two are the pairs the
	// review of the slice helpers reported: a record of package slab
	// beside a root record slab_SlabSlot, and a name that ends in an
	// underscore beside the one that does not.
	groups := [][]string{
		{"oak_slab__SlabSlot", "oak_slab_SlabSlot", "oak_slab_SlabSlot_", "oak_slab___SlabSlot"},
		{"oak_Cell", "oak_Cell_"},
		{"Bool", "_Bool"},
		{"u8", "_u8", "u8_", "(u8)"},
		{"void *", "void_ptr", "void  *", "void*"},
		{"_Atomic(u32)", "_Atomic u32", "Atomic_u32"},
		{"const char *", "const_char_ptr"},
	}
	wellFormed := regexp.MustCompile(`^[A-Za-z0-9]+(_[A-Za-z0-9]+)*$`)
	for _, reversed := range []bool{false, true} {
		cg := New("main", nil)
		owner := map[string]string{}
		for _, group := range groups {
			group = slices.Clone(group)
			if reversed {
				slices.Reverse(group)
			}
			for i, element := range group {
				got := cg.elementIdent(element)
				mangled := mangledElement(element)
				if !wellFormed.MatchString(got) {
					t.Errorf("elementIdent(%q) = %q is not an identifier fragment", element, got)
				}
				if other, taken := owner[got]; taken {
					t.Errorf("%q and %q share the fragment %q", other, element, got)
				}
				owner[got] = element
				if again := cg.elementIdent(element); again != got {
					t.Errorf("elementIdent(%q) = %q, then %q", element, got, again)
				}
				if strings.TrimLeft(got, "0") != mangled {
					t.Errorf("elementIdent(%q) = %q is not the mangled spelling %q behind zeros", element, got, mangled)
				}
				// The first to ask keeps the mangled spelling, unless that
				// is the name of a type the unit defines for another.
				gaveWay := mangled != element && unitNames[mangled]
				if i == 0 && !gaveWay && got != mangled {
					t.Errorf("elementIdent(%q) = %q, the first of its group, want %q", element, got, mangled)
				}
				// No function or type of a program is emitted under the
				// name of a container or of one of its helpers.
				for _, name := range []string{"view_" + got, "span_" + got, "arr_" + got + "_3", "view_index_" + got, "span_store_" + got, "span_subslice_" + got, "view_slice_" + got, "view_suffix_" + got, "span_at_" + got, "arr_slice_" + got, "volatile_zero_" + got} {
					if !reservedSymbol(name) {
						t.Errorf("a function %s would be emitted as oak_%s, which names a container of %q", name, name, element)
					}
				}
			}
		}
		// The unit's own type names stay with their types in either order.
		for element, want := range map[string]string{"Bool": "Bool", "_Bool": "0Bool", "u8": "u8"} {
			if got := cg.elementIdent(element); got != want {
				t.Errorf("elementIdent(%q) = %q, want %q (reversed=%v)", element, got, want, reversed)
			}
		}
	}

	cg := New("main", nil)
	for element, want := range map[string]string{"oak_slab__SlabSlot": "oak_slab_SlabSlot"} {
		if got := cg.elementIdent(element); got != want {
			t.Errorf("elementIdent(%q) = %q alone, want %q", element, got, want)
		}
	}
	if got, want := cg.arrayWrapperName("oak_slab_SlabSlot", 3), "oak_arr_0oak_slab_SlabSlot_3"; got != want {
		t.Errorf("the array of the second element is %q, want %q", got, want)
	}
	if got, want := cg.arrayWrapperName("oak_slab_SlabSlot_", 3), "oak_arr_00oak_slab_SlabSlot_3"; got != want {
		t.Errorf("the array of the third element is %q, want %q", got, want)
	}

	// Any spellings at all: distinct in, distinct out.
	random := rand.New(rand.NewSource(1))
	alphabet := []byte("ab_ *(0")
	cg = New("main", nil)
	owner := map[string]string{}
	for n := 0; n < 20000; n++ {
		spelling := make([]byte, 1+random.Intn(6))
		for i := range spelling {
			spelling[i] = alphabet[random.Intn(len(alphabet))]
		}
		element := string(spelling)
		got := cg.elementIdent(element)
		if other, taken := owner[got]; taken && other != element {
			t.Fatalf("%q and %q share the fragment %q", other, element, got)
		}
		owner[got] = element
	}
}
