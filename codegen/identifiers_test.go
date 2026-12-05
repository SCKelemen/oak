package codegen

import (
	"math/rand"
	"regexp"
	"slices"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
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
	// Names the spelling changes (cSpelling), and ASCII names that read
	// like the spelling of one.
	reserved = append(reserved, spellingSamples...)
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
		spelled := cSpelling(name)
		if c != spelled && c != valueEscape+spelled {
			t.Errorf("cIdent(%q) = %q: neither the name's spelling nor its escape", name, c)
		}
		if c == spelled && reservedValue(c) {
			t.Errorf("cIdent(%q) leaves a reserved spelling", name)
		}
		if !c99Identifier.MatchString(c) {
			t.Errorf("cIdent(%q) = %q is not an identifier of C99", name, c)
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
		spelled := cSpelling(name)
		switch {
		case c == "oak_"+spelled:
			if reservedSymbol(spelled) {
				t.Errorf("cSymbol(%q) = %q, which the emitter may define", name, c)
			}
		case c == symbolEscape+spelled:
			if !reservedSymbol(spelled) {
				t.Errorf("cSymbol(%q) escapes a free name", name)
			}
		default:
			t.Errorf("cSymbol(%q) = %q: neither oak_<name> nor its escape", name, c)
		}
		if !c99Identifier.MatchString(c) {
			t.Errorf("cSymbol(%q) = %q is not an identifier of C99", name, c)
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
		// A name outside ASCII is spelled before it is placed (cSpelling):
		// the spelling of one that begins outside ASCII begins with an
		// underscore and is escaped like `_hidden`.
		{"main", "café", "oak_caf_U0000e9"},
		{"main", "cafe\u0301", "oak_cafe_U000301"},
		{"main", "caf_U0000e9", "oak_caf_U00005fU0000e9"},
		{"main", "λ", "oak_0__U0003bb"},
		{"geometry", "λ", "oak_0_geometry__U0003bb"},
		{"geometry", "größe", "oak_geometry_gr_U0000f6_U0000dfe"},
		{"main", "add_é", "oak_add__U0000e9"},
		{"main", "eq_oak_T_é", "oak_0_eq_oak_T__U0000e9"},
		{"main", "view_é", "oak_view__U0000e9"},
		{"main", "6Händel_merge", "oak_6H_U0000e4ndel_merge"},
		{"main", "Option_Größe", "oak_Option_Gr_U0000f6_U0000dfe"},
		{"main", "std__é", "oak_std___U0000e9"},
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
		{"café", "caf_U0000e9"}, {"cafe\u0301", "cafe_U000301"}, {"caf_U0000e9", "caf_U00005fU0000e9"},
		{"a\u200db", "a_U00200db"}, {"a\u200cb", "a_U00200cb"}, {"\uff41", "oak_id__U00ff41"},
		{"λ", "oak_id__U0003bb"}, {"а", "oak_id__U000430"}, {"x_é", "x__U0000e9"},
		{"é__then", "oak_id__U0000e9__then"}, {"oak_é", "oak_id_oak__U0000e9"},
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

// A binder the compiler declares (ast.CompilerBinder: a parameter or a
// local of generated text, a name of the host form of a kernel, a
// session's binding) is written under a C spelling of its own. No name a
// program can write has it, as a variable or as a member, and it begins
// like none of the emitter's own names that start with a digit after
// `oak_`.
func TestACompilerBinderHasACSpellingOfItsOwn(t *testing.T) {
	cg := New("main", nil)
	spelled := map[string]string{}
	for internal, want := range map[string]string{
		ast.CompilerBinder(ast.BinderOfGeneratedText, "src"):      "oak_0gen_src",
		ast.CompilerBinder(ast.BinderOfGeneratedText, "oak_done"): "oak_0gen_oak_done",
		ast.CompilerBinder(ast.BinderOfGeneratedText, "int"):      "oak_0gen_int",
		ast.CompilerBinder(ast.BinderOfGeneratedText, "i_größe"):  "oak_0gen_i_gr_U0000f6_U0000dfe",
		ast.CompilerBinder(ast.BinderOfTheHostForm, "lane"):       "oak_0host_lane",
		ast.CompilerBinder(ast.BinderOfTheHostForm, "priv_v"):     "oak_0host_priv_v",
		ast.CompilerBinder(ast.BinderOfTheHostForm, "sh1"):        "oak_0host_sh1",
		ast.CompilerBinder(ast.BinderOfASession, "value"):         "oak_0repl_value",
	} {
		got := cg.cVariable(internal)
		if got != want {
			t.Errorf("cVariable(%q) = %q, want %q", internal, got, want)
		}
		spelled[got] = internal
	}
	names := append(sampleNames(),
		"src", "oak_done", "lane", "oak_lane", "oak_priv_v", "oak_sh1", "oak_repl_value",
		"oak_0gen_src", "oak_0host_lane", "oak_0repl_value", "oak_0gen_oak_done", "gen_src", "_0gen_src", "oak_gen_src", "oak_id_0gen_src", "oak_id_oak_0gen_src")
	for _, name := range names {
		for _, got := range []string{cg.cVariable(name), cIdent(name)} {
			if internal, taken := spelled[got]; taken {
				t.Errorf("the name %q of a program is written %q, the spelling of the compiler's binder %q", name, got, internal)
			}
		}
	}
	for got := range spelled {
		for _, own := range []string{symbolEscape, "oak_0lit_", "oak_0g_", "oak_0fn_", "oak_0fnptr", "oak_0local_", "oak_0index", "oak_0view_as_", "oak_0span_as_"} {
			if strings.HasPrefix(got, own) {
				t.Errorf("%q begins like the emitter's own %s", got, own)
			}
		}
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

// c99Identifier is an identifier C99 6.4.2.1 allows without a universal
// character name: a letter of ASCII or an underscore, then letters, digits
// and underscores.
var c99Identifier = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*$`)

// spellingSamples are names the spelling changes, and ASCII names that
// read like the spelling of one: the word `café` with the precomposed
// letter and with a combining accent, a zero width joiner and non-joiner,
// a fullwidth letter, Cyrillic and Greek, a character beyond the basic
// plane, an underscore before a character outside ASCII, and the escapes
// of some of them written out in ASCII.
var spellingSamples = []string{
	"café", "café", "a‍b", "a‌b", "ａ", "а", "λ", "größe_max", "x_é", "\U0001d4b3",
	"Café", "Café", "Größe", "Λ",
	"caf_U0000e9", "cafe_U000301", "a_U00200db", "U0000e9", "U0003bb", "x_U00005fU0000e9", "x__U0000e9",
	"caf_U00005fU0000e9", "U00005f", "x_U0000E9", "x_U0000e", "x_u0000e9",
}

// unspell reads a spelling back: each `_U` with six lowercase hexadecimal
// digits is the character it numbers, a byte above the last code point,
// and every other character is itself. It is written here from the rule
// of docs/spec/90-backend.md, not from cSpelling.
func unspell(spelled string) string {
	var name []byte
	for i := 0; i < len(spelled); {
		if spelled[i] == '_' && i+8 <= len(spelled) && spelled[i+1] == 'U' {
			number, digits := rune(0), true
			for _, c := range []byte(spelled[i+2 : i+8]) {
				switch {
				case c >= '0' && c <= '9':
					number = number*16 + rune(c-'0')
				case c >= 'a' && c <= 'f':
					number = number*16 + rune(c-'a') + 10
				default:
					digits = false
				}
			}
			if digits {
				if number > 0x10ffff {
					name = append(name, byte(number-0x110000))
				} else {
					name = append(name, string(number)...)
				}
				i += 8
				continue
			}
		}
		name = append(name, spelled[i])
		i++
	}
	return string(name)
}

// The spelling of a name is the name while it is ASCII and holds nothing
// that reads like an escape: the names every program in the tree is
// written with, the compiler's own and the elaborator's included.
func TestSpellingKeepsASCIINames(t *testing.T) {
	names := []string{
		"", "_", "__", "x", "main", "a_b", "a__b", "_U", "x_U", "x_U12345", "x_U12345g", "x_UABCDEF", "U123456",
		"std__option_uor", "__oak_spec__add__u8__", "0lit_0", "6Handle_merge", "0fn_len",
		"pair_x000040u8_x00002c3__make", "oak_name__na_x0000efve", "x_x0000e9", "Opt_arr_u8_4",
		"void *", "_Atomic(u32)", "fnptr(u8) to u8",
	}
	for _, name := range sampleNames() {
		ascii := true
		for i := 0; i < len(name); i++ {
			ascii = ascii && name[i] < 0x80
		}
		if ascii && !strings.Contains(name, "_U") {
			names = append(names, name)
		}
	}
	if len(names) < 1000 {
		t.Fatalf("only %d ASCII names were sampled", len(names))
	}
	for _, name := range names {
		if got := cSpelling(name); got != name {
			t.Errorf("cSpelling(%q) = %q, want the name", name, got)
		}
	}
}

// Each character outside ASCII is written as `_U` and six hexadecimal
// digits, and so is an underscore that stands before text reading like
// that: the cases of the finding (language-types inventory, A13 / X3) and
// the ones beside them.
func TestSpellingEscapes(t *testing.T) {
	for name, want := range map[string]string{
		"a‍b":                "a_U00200db",   // zero width joiner
		"a‌b":                "a_U00200cb",   // zero width non-joiner
		"café":              "cafe_U000301", // e and a combining acute accent
		"café":               "caf_U0000e9",  // the precomposed letter
		"ａ":                  "_U00ff41",     // fullwidth a
		"а":                  "_U000430",     // Cyrillic a
		"λ":                  "_U0003bb",
		"größe_max":          "gr_U0000f6_U0000dfe_max",
		"x_é":                "x__U0000e9",
		"é_x":                "_U0000e9_x",
		"\U0001d4b3":         "_U01d4b3",
		"\U0010ffff":         "_U10ffff",
		"caf_U0000e9":        "caf_U00005fU0000e9",
		"_U0000e9":           "_U00005fU0000e9",
		"x__U0000e9":         "x__U00005fU0000e9",
		"caf_U00005fU0000e9": "caf_U00005fU00005fU0000e9",
		"x_U0000e9é":         "x_U00005fU0000e9_U0000e9",
		"a\xffb":             "a_U1100ffb", // a byte that encodes no code point
		"\xc3":               "_U1100c3",   // the first byte of é alone
		"�":                  "_U00fffd",   // the replacement character itself
		"x_U0000E9":          "x_U0000E9",  // not an escape: the digits are lowercase
		"x_U0000e":           "x_U0000e",   // not an escape: five digits
		"x_u0000e9":          "x_u0000e9",
		"U0000e9":            "U0000e9",
	} {
		if got := cSpelling(name); got != want {
			t.Errorf("cSpelling(%q) = %q, want %q", name, got, want)
		}
	}
}

// Two names never share a spelling, and a spelling is made of the
// characters of its name that are ASCII and of escapes: every string read
// back from its spelling is the string, over the samples, over every
// sequence of up to four pieces of an escape and of what surrounds one,
// and over random byte strings.
func TestSpellingIsInjective(t *testing.T) {
	owner := map[string]string{}
	check := func(name string) {
		t.Helper()
		spelled := cSpelling(name)
		if prior, taken := owner[spelled]; taken && prior != name {
			t.Fatalf("%q and %q are both spelled %q", prior, name, spelled)
		}
		owner[spelled] = name
		if back := unspell(spelled); back != name {
			t.Fatalf("cSpelling(%q) = %q, which reads back as %q", name, spelled, back)
		}
		for i := 0; i < len(spelled); i++ {
			if spelled[i] >= 0x80 {
				t.Fatalf("cSpelling(%q) = %q holds a byte outside ASCII", name, spelled)
			}
		}
		if again := cSpelling(spelled); unspell(again) != spelled {
			t.Fatalf("the spelling %q of %q, spelled again as %q, does not read back", spelled, name, again)
		}
	}
	for _, name := range sampleNames() {
		check(name)
	}
	pieces := []string{"_", "U", "_U", "0", "e9", "0000e9", "00005f", "_U0000e9", "_U00005f", "é", "é", "a", "\xff", "__", "\U0001d4b3"}
	var sequences func(prefix string, depth int)
	sequences = func(prefix string, depth int) {
		check(prefix)
		if depth == 0 {
			return
		}
		for _, piece := range pieces {
			sequences(prefix+piece, depth-1)
		}
	}
	sequences("", 4)
	random := rand.New(rand.NewSource(1))
	alphabet := []byte("_U0e9f5a\xc3\xa9\xff")
	for n := 0; n < 200000; n++ {
		name := make([]byte, random.Intn(20))
		for i := range name {
			name[i] = alphabet[random.Intn(len(alphabet))]
		}
		check(string(name))
	}
}
