package codegen

// C spellings of Oak identifiers (docs/spec/90-backend.md, "C identifier
// mangling"). An Oak identifier reaches the generated C in one of two
// roles, and each role has one mapping, defined here and nowhere else:
//
//   - a value name: a local, a parameter, a match or quantifier binder, a
//     record field, a payload member, a top-level binding. cIdent emits it
//     as written, or as oak_id_<name> when the spelling as written already
//     means something to the C compiler in this translation unit;
//   - a symbol name: a function, a type, or a specialization of either.
//     cSymbol emits it as oak_<name>, or as oak_0_<name> when oak_<name> is
//     a name the emitter itself may define.
//
// "As written" is in the characters C has: both mappings first spell the
// name with cSpelling, which leaves a name of ASCII as it is and writes
// every other character as an escape, so that no name of the program
// holds a character the C compiler refuses.
//
// Three spellings also depend on the translation unit and are settled per
// unit: a variable that shares its name with a top-level binding spelled
// like a C library function (cVariable), the name of a type, which owns
// the names of its constructors and tags with it (prepareNames), and the
// fragment an element type has in the names of its containers
// (elementIdent, codegen/arrays.go).
//
// Both mappings are injective, their images are disjoint, and neither image
// contains a C keyword, a name the generated C defines, or a name of the C
// library the unit includes. The tables below say what "already means
// something" covers. Each was read off the C the backend writes, and
// TestReservedNamesBuildAndRun (reserved_names_e2e_test.go) reads the
// names again from the emitted text, declares each one in every position,
// and builds and runs the result: a helper the emitter grows joins the
// test by being emitted, and fails it until a table covers it.
//
// Names the compiler makes up are not Oak identifiers and pass through
// both mappings unchanged: they contain `__`, which no Oak identifier may
// (docs/spec/83-modules.md section 7), or begin with a digit, which no
// identifier can: a lifted literal, a method, the pointer type of a
// function-typed element (codegen/function_types.go). Names the FFI binds
// (docs/spec/92-ffi.md sections 2.3 and 2.9) are C's own spellings and are
// never mapped; FFISymbolClaim lets the C stage refuse one the generated C
// already uses.

import (
	"fmt"
	"sort"
	"strings"
	"unicode"
	"unicode/utf8"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// names builds a set from a whitespace-separated list.
func names(lists ...string) map[string]bool {
	set := make(map[string]bool)
	for _, list := range lists {
		for _, name := range strings.Fields(list) {
			set[name] = true
		}
	}
	return set
}

// cKeywords are the keywords of C99 (6.4.1) and C11, the ones C23 added,
// and the two GNU spellings compilers accept outside strict modes. The
// underscore-led keywords (_Bool, _Atomic, _Alignof, ...) fall under the
// leading-underscore rule of cIdent.
var cKeywords = names(`
	auto break case char const continue default do double else enum extern
	float for goto if inline int long register restrict return short signed
	sizeof static struct switch typedef union unsigned void volatile while
	alignas alignof bool constexpr false nullptr static_assert thread_local
	true typeof typeof_unqual
	asm`)

// unitNames are the names the generated C defines at file scope without
// the oak_ prefix: the primitive typedefs and the built-in sum types of
// emitHeader, the vector typedefs of emitSimdSupport (added in init), the
// slice-initializer macro, and the C entry point. String literal statics
// (str_lit_<n>) are matched by shape in reservedValue.
var unitNames = names(`
	u8 u16 u32 u64 u128 i8 i16 i32 i64 byte rune
	f32 f64 f16 bf16 f8e4m3 f8e5m2
	string Bool Comparison
	core_slice main`)

// cLibraryNames are the identifiers of the C library that no Oak value may
// be spelled as, in any scope, in a unit that includes their header: the
// macros (a macro is replaced wherever it appears), the typedef names and
// enumeration constants (the emitter writes them inside function bodies, as
// casts and as memory orders, where a local of the same name would hide
// them), and the functions the emitter calls from inside a function body.
// The headers are the ISO C ones the backend includes (<stdint.h>,
// <stddef.h>, <stdio.h>, <stdlib.h>, <string.h>, <math.h>, <float.h>,
// <errno.h>, <time.h>, <stdatomic.h>); the lists are those of C11 clause 7.
// A macro or a declaration a particular C library adds beyond ISO C is not
// known here (docs/spec/90-backend.md, "C identifier mangling", lists what
// that leaves open).
var cLibraryNames = names(
	// <stddef.h>, <stdint.h>
	`NULL offsetof ptrdiff_t size_t max_align_t wchar_t
	int8_t int16_t int32_t int64_t uint8_t uint16_t uint32_t uint64_t
	int_least8_t int_least16_t int_least32_t int_least64_t
	uint_least8_t uint_least16_t uint_least32_t uint_least64_t
	int_fast8_t int_fast16_t int_fast32_t int_fast64_t
	uint_fast8_t uint_fast16_t uint_fast32_t uint_fast64_t
	intptr_t uintptr_t intmax_t uintmax_t
	INT8_MIN INT16_MIN INT32_MIN INT64_MIN INT8_MAX INT16_MAX INT32_MAX INT64_MAX
	UINT8_MAX UINT16_MAX UINT32_MAX UINT64_MAX
	INT_LEAST8_MIN INT_LEAST16_MIN INT_LEAST32_MIN INT_LEAST64_MIN
	INT_LEAST8_MAX INT_LEAST16_MAX INT_LEAST32_MAX INT_LEAST64_MAX
	UINT_LEAST8_MAX UINT_LEAST16_MAX UINT_LEAST32_MAX UINT_LEAST64_MAX
	INT_FAST8_MIN INT_FAST16_MIN INT_FAST32_MIN INT_FAST64_MIN
	INT_FAST8_MAX INT_FAST16_MAX INT_FAST32_MAX INT_FAST64_MAX
	UINT_FAST8_MAX UINT_FAST16_MAX UINT_FAST32_MAX UINT_FAST64_MAX
	INTPTR_MIN INTPTR_MAX UINTPTR_MAX INTMAX_MIN INTMAX_MAX UINTMAX_MAX
	PTRDIFF_MIN PTRDIFF_MAX SIG_ATOMIC_MIN SIG_ATOMIC_MAX SIZE_MAX
	WCHAR_MIN WCHAR_MAX WINT_MIN WINT_MAX
	INT8_C INT16_C INT32_C INT64_C UINT8_C UINT16_C UINT32_C UINT64_C
	INTMAX_C UINTMAX_C`,
	// <stdio.h>, <stdlib.h>, <errno.h>, <time.h>
	`FILE fpos_t BUFSIZ EOF FOPEN_MAX FILENAME_MAX L_tmpnam SEEK_CUR SEEK_END
	SEEK_SET TMP_MAX stderr stdin stdout
	div_t ldiv_t lldiv_t EXIT_FAILURE EXIT_SUCCESS RAND_MAX MB_CUR_MAX
	errno EDOM EILSEQ ERANGE
	clock_t time_t CLOCKS_PER_SEC TIME_UTC`,
	// <math.h>, <float.h>
	`float_t double_t HUGE_VAL HUGE_VALF HUGE_VALL INFINITY NAN
	FP_INFINITE FP_NAN FP_NORMAL FP_SUBNORMAL FP_ZERO
	FP_FAST_FMA FP_FAST_FMAF FP_FAST_FMAL FP_ILOGB0 FP_ILOGBNAN
	MATH_ERRNO MATH_ERREXCEPT math_errhandling
	fpclassify isfinite isinf isnan isnormal signbit
	isgreater isgreaterequal isless islessequal islessgreater isunordered
	FLT_ROUNDS FLT_EVAL_METHOD FLT_RADIX DECIMAL_DIG
	FLT_HAS_SUBNORM DBL_HAS_SUBNORM LDBL_HAS_SUBNORM
	FLT_MANT_DIG DBL_MANT_DIG LDBL_MANT_DIG
	FLT_DECIMAL_DIG DBL_DECIMAL_DIG LDBL_DECIMAL_DIG
	FLT_DIG DBL_DIG LDBL_DIG FLT_MIN_EXP DBL_MIN_EXP LDBL_MIN_EXP
	FLT_MIN_10_EXP DBL_MIN_10_EXP LDBL_MIN_10_EXP
	FLT_MAX_EXP DBL_MAX_EXP LDBL_MAX_EXP
	FLT_MAX_10_EXP DBL_MAX_10_EXP LDBL_MAX_10_EXP
	FLT_MAX DBL_MAX LDBL_MAX FLT_EPSILON DBL_EPSILON LDBL_EPSILON
	FLT_MIN DBL_MIN LDBL_MIN FLT_TRUE_MIN DBL_TRUE_MIN LDBL_TRUE_MIN`,
	// The correctly rounded <math.h> functions float intrinsics lower to
	// inside function bodies (floatIntrinsicSpelling), in both widths.
	`fma fmaf sqrt sqrtf floor floorf ceil ceilf trunc truncf round roundf
	copysign copysignf fabs fabsf rint rintf fmin fminf fmax fmaxf`,
	// <stdatomic.h>: clang and gcc define the generic functions as macros,
	// and emitAtomicInvocation writes them and the orders inside bodies.
	`ATOMIC_BOOL_LOCK_FREE ATOMIC_CHAR_LOCK_FREE ATOMIC_CHAR16_T_LOCK_FREE
	ATOMIC_CHAR32_T_LOCK_FREE ATOMIC_WCHAR_T_LOCK_FREE ATOMIC_SHORT_LOCK_FREE
	ATOMIC_INT_LOCK_FREE ATOMIC_LONG_LOCK_FREE ATOMIC_LLONG_LOCK_FREE
	ATOMIC_POINTER_LOCK_FREE ATOMIC_FLAG_INIT ATOMIC_VAR_INIT kill_dependency
	memory_order memory_order_relaxed memory_order_consume memory_order_acquire
	memory_order_release memory_order_acq_rel memory_order_seq_cst
	atomic_flag atomic_bool atomic_char atomic_schar atomic_uchar atomic_short
	atomic_ushort atomic_int atomic_uint atomic_long atomic_ulong atomic_llong
	atomic_ullong atomic_char16_t atomic_char32_t atomic_wchar_t
	atomic_intptr_t atomic_uintptr_t atomic_size_t atomic_ptrdiff_t
	atomic_intmax_t atomic_uintmax_t
	atomic_init atomic_thread_fence atomic_signal_fence atomic_is_lock_free
	atomic_store atomic_store_explicit atomic_load atomic_load_explicit
	atomic_exchange atomic_exchange_explicit
	atomic_compare_exchange_strong atomic_compare_exchange_strong_explicit
	atomic_compare_exchange_weak atomic_compare_exchange_weak_explicit
	atomic_fetch_add atomic_fetch_add_explicit atomic_fetch_sub atomic_fetch_sub_explicit
	atomic_fetch_or atomic_fetch_or_explicit atomic_fetch_xor atomic_fetch_xor_explicit
	atomic_fetch_and atomic_fetch_and_explicit
	atomic_flag_test_and_set atomic_flag_test_and_set_explicit
	atomic_flag_clear atomic_flag_clear_explicit`,
	// The Objective-C entry point a message send casts inside a body
	// (emitMessageSendCallee, docs/spec/92-ffi.md section 2.12).
	`objc_msgSend`)

// cLibraryFunctions are the functions the same headers declare at file
// scope, and the few POSIX and platform ones the host shims call. A local
// or a field of that name is ordinary C: a block scope hides the function,
// and the emitter never names it inside a function body. A top-level
// binding of that name is a second file-scope declaration of the
// identifier, so a binding spelled like one of these is escaped, and the
// variables of its unit that share the name with it (cVariable).
var cLibraryFunctions = names(
	// <stdio.h>
	`remove rename tmpfile tmpnam fclose fflush fopen freopen setbuf setvbuf
	fprintf fscanf printf scanf snprintf sprintf sscanf vfprintf vfscanf
	vprintf vscanf vsnprintf vsprintf vsscanf fgetc fgets fputc fputs getc
	getchar gets putc putchar puts ungetc fread fwrite fgetpos fseek fsetpos
	ftell rewind clearerr feof ferror perror`,
	// <stdlib.h>
	`atof atoi atol atoll strtod strtof strtold strtol strtoll strtoul strtoull
	rand srand aligned_alloc calloc free malloc realloc abort atexit
	at_quick_exit exit getenv quick_exit system bsearch qsort abs labs llabs
	div ldiv lldiv mblen mbtowc wctomb mbstowcs wcstombs`,
	// <string.h>
	`memcpy memmove strcpy strncpy strcat strncat memcmp strcmp strcoll strncmp
	strxfrm memchr strchr strcspn strpbrk strrchr strspn strstr strtok memset
	strerror strlen`,
	// <time.h>
	`clock difftime mktime time timespec_get asctime ctime gmtime localtime
	strftime`,
	// POSIX and platform functions the host shims call (emitHostReads,
	// emitNativeClocks, emitPages, the processor probe).
	`read write clock_gettime getentropy mmap munmap posix_memalign
	sysctlbyname getauxval`)

// mathFunctions are the <math.h> functions of C11 7.12; each also exists
// with the f and l suffixes, which init adds to cLibraryFunctions.
var mathFunctions = strings.Fields(`
	acos asin atan atan2 cos sin tan acosh asinh atanh cosh sinh tanh
	exp exp2 expm1 frexp ilogb ldexp log log10 log1p log2 logb modf scalbn
	scalbln cbrt fabs hypot pow sqrt erf erfc lgamma tgamma ceil floor
	nearbyint rint lrint llrint round lround llround trunc fmod remainder
	remquo copysign nan nextafter nexttoward fdim fmax fmin fma`)

// emitterSymbols are the names the emitter defines under the oak_ prefix
// with a fixed spelling, written without the prefix: the prelude's helpers
// and built-in types, the helpers of the float, vector, processor and
// measured-constant preludes, and the two temporaries of a dispatch
// wrapper.
var emitterSymbols = names(`
	active argv_u8 assert borrow_string bounds_trap claimed dispatch_divergence
	eq_string fn_at is_valid_utf8 lv_idx meant never overflow_trap report
	riscv_hwprobe store str_bytes str_from_utf8 string
	Bool Bool_False Bool_True
	Comparison Comparison_Less Comparison_Equal Comparison_Greater
	cstr_len cstr_u8
	fmax_f32 fmax_f64 fmin_f32 fmin_f64
	total_key_f32 total_key_f64 total_order_f32 total_order_f64
	f16_round_f32 bf16_round_f32 f8e4m3_round_f32 f8e5m2_round_f32
	f8e4m3_saturating_f32 f8e5m2_saturating_f32
	widen_f16 widen_bf16 widen_f8e4m3 widen_f8e5m2
	scalable_u8 scalable_u32
	cpu_features cpu_init cpu_init_constructor cpu_probe
	measured_init measured_out_of_range measured_value`)

// emitterFamilies are the prefixes under oak_ whose every name is the
// emitter's: names it derives from a declaration (oak_layout_off_Point_x,
// oak_tramp_ping_pong, oak_const_CLOCK_MONOTONIC, oak_extern_puts), from
// the symbol of an export (oak_export_oak_ml_add, emitExportWrappers),
// from a value name it writes as the program spelled it
// (oak_name_is_free_total, codegen/name_stops.go), from
// a C type name, which itself starts with oak_ (oak_eq_oak_Point,
// oak_refine_oak_Small), or for the host boundary (oak_host_write).
// A family is as narrow as its generator allows, so that a name the
// emitter cannot produce (`eq_point`, `host` alone) stays the program's.
var emitterFamilies = strings.Fields(`
	atomic_lock_free_ byte_pack_le_ const_ eq_oak_ export_ extern_ field_oak_
	host_ layout_align_ layout_dense_ layout_models_disagree_ layout_off_
	layout_size_ name_is_free_ record_oak_ refine_oak_ static_assert_
	test_host_ time_native_ tramp_ union_layout_`)

// arithmeticStems are the total-arithmetic helper families of the prelude
// (oak_add_u8, oak_shl_u32, oak_pun_i16): a stem, an underscore, an
// integer type name.
var arithmeticStems = names(`add sub mul div rem neg shl shr pun`)

// integerNames are the integer type names an arithmetic helper is spelled
// with: the fixed widths, and the machine-sized names the checker records
// for an operand of that type.
var integerNames = names(`u8 u16 u32 u64 u128 i8 i16 i32 i64 int uint uptr ptr byte rune`)

// scalarNames are the type names a value-printing assertion helper is
// spelled with (oak_assert_eq_u32, oak_assert_ne_Bool): the integers, the
// floating-point formats, Bool and string. init adds integerNames.
var scalarNames = names(`f32 f64 f16 bf16 f8e4m3 f8e5m2 Bool string`)

// elementWords are the words the spelling of an element type can begin
// with in the name of a container type or of one of its helpers:
// oak_view_u8, oak_span_oak_Point, oak_arr_void_ptr_3, oak_view_Atomic_u32,
// oak_span_index_u8, oak_view_at_oak_Point, oak_view_suffix_u8,
// oak_arr_slice_u8. An element is a scalar, a C type of the FFI
// (mangledElement turns `const char *` into const_char_ptr), an atomic
// carrier, or a type the emitter named, which starts with oak_; the six
// helper words come before the element. init adds scalarNames and the
// vector types. `view_sum` and `span_fill` begin with none of them.
var elementWords = names(`
	char short long signed unsigned float double void const size
	int8 int16 int32 int64 uint8 uint16 uint32 uint64
	Atomic oak
	index subslice slice suffix store at`)

// bindableFamilies are the emitter families an extern binding may name:
// the host boundary's shims and the test host's recorder exist to be bound
// with c.extern (stdlib/host.oak, stdlib/testing.oak).
var bindableFamilies = []string{"host_", "test_host_", "time_native_"}

func init() {
	for name := range integerNames {
		scalarNames[name] = true
	}
	for name := range scalarNames {
		elementWords[name] = true
	}
	for _, shape := range typechecker.SimdShapes {
		// typedef struct oak_u8x16 { ... } u8x16;
		unitNames[shape.Suffix] = true
		emitterSymbols[shape.Suffix] = true
		elementWords[shape.Suffix] = true
	}
	for _, function := range mathFunctions {
		for _, suffix := range []string{"", "f", "l"} {
			cLibraryFunctions[function+suffix] = true
		}
	}
}

// compilerName reports a name the compiler made up rather than one the
// program spells: it contains the reserved `__`, or starts with a digit
// (a lifted literal 0lit_<n>, a method's length prefix), or is empty.
func compilerName(name string) bool {
	return name == "" || strings.Contains(name, "__") || (name[0] >= '0' && name[0] <= '9')
}

// reservedValue reports whether an Oak value name, written into C as it
// is spelled, would already mean something in the translation unit.
func reservedValue(name string) bool {
	if strings.HasPrefix(name, "_") || strings.HasPrefix(name, "oak_") || strings.HasPrefix(name, "OAK_") {
		// C reserves the leading underscore to the implementation; oak_ and
		// OAK_ are the emitter's own (helpers, escaped names, macros,
		// fail-closed markers).
		return true
	}
	if cKeywords[name] || unitNames[name] || cLibraryNames[name] {
		return true
	}
	if index, isLiteral := strings.CutPrefix(name, "str_lit_"); isLiteral && decimal(index) {
		return true // the static of a string literal (emitStringLiterals)
	}
	return false
}

func decimal(text string) bool {
	if text == "" {
		return false
	}
	for i := 0; i < len(text); i++ {
		if text[i] < '0' || text[i] > '9' {
			return false
		}
	}
	return true
}

// cSpelling writes a name in the characters every C compiler takes in an
// identifier: the letters and digits of ASCII and the underscore, which is
// what C99 6.4.2.1 allows without a universal character name. It is the
// one place this backend respells a character of a name, and every name
// it writes passes through it (docs/spec/90-backend.md, "C identifier
// mangling"): the two mappings below call it first, and a name that is
// made a part of a longer one (a variant in the constructor and the tag of
// its type, a field in the name of a layout assertion, a function in the
// name of a trampoline) is spelled by it where the parts are joined.
//
// A character of ASCII is written as it is. Any other code point is
// written as `_U` and its number in six lowercase hexadecimal digits:
// `café` is caf_U0000e9, and the same word written with `e` and the
// combining acute accent U+0301 is cafe_U000301. An underscore that stands
// in a name before `U` and six such digits is written `_U00005f`, so that
// a name which reads like a spelling is not one: caf_U0000e9, the ASCII
// name, is caf_U00005fU0000e9. A name of ASCII characters that holds no
// such text is therefore spelled as it is written, which is every name of
// a program that keeps to ASCII.
//
// The spelling is injective on all strings. Reading a spelling from the
// left and taking each `_U` with six digits for the character it numbers
// gives the name back: an underscore the spelling left as it was is never
// followed by `U` and six digits, because in the name it was not, and what
// follows it in the spelling is the name's own characters until the next
// escape, which begins with an underscore. A byte that is no encoding of a
// code point is numbered above the last code point, so it is no
// character's spelling either.
//
// The escape is not the elaborator's (modules.Escape, `_x` and six
// digits), on purpose. A package-qualified name reaches this function
// already written with that one, for the `@` and the `,` of a generic
// package's arguments if for nothing else, and must stay as it is; with
// one shape for both, this function would have to respell such a name or
// to know where it came from. No name the compiler makes holds `_U` and
// six digits.
//
// Which names a program may write is the language's question
// (docs/spec/10-syntax.md); this function answers only how a name the
// front end accepted is written in C.
func cSpelling(name string) string {
	plain := true
	for i := 0; i < len(name); i++ {
		if name[i] >= utf8.RuneSelf || (name[i] == '_' && readsAsEscape(name[i+1:])) {
			plain = false
			break
		}
	}
	if plain {
		return name
	}
	var spelled strings.Builder
	for i := 0; i < len(name); {
		switch b := name[i]; {
		case b == '_' && readsAsEscape(name[i+1:]):
			writeEscape(&spelled, '_')
			i++
		case b < utf8.RuneSelf:
			spelled.WriteByte(b)
			i++
		default:
			r, size := utf8.DecodeRuneInString(name[i:])
			if r == utf8.RuneError && size == 1 {
				r = unicode.MaxRune + 1 + rune(b)
			}
			writeEscape(&spelled, r)
			i += size
		}
	}
	return spelled.String()
}

// CSpelling is cSpelling for the other emitters that write a name of the
// program into a language with C's identifiers: the Metal lane
// (codegen/metal), whose compiler refuses the same characters.
func CSpelling(name string) string {
	return cSpelling(name)
}

// writeEscape writes the escape of one character: `_U` and six lowercase
// hexadecimal digits, which hold every code point and the 256 numbers
// above them that cSpelling gives stray bytes.
func writeEscape(spelled *strings.Builder, r rune) {
	fmt.Fprintf(spelled, "_U%06x", r)
}

// readsAsEscape reports whether text begins with what follows the
// underscore of an escape: `U` and six lowercase hexadecimal digits.
func readsAsEscape(text string) bool {
	if len(text) < 7 || text[0] != 'U' {
		return false
	}
	for i := 1; i <= 6; i++ {
		if c := text[i]; (c < '0' || c > '9') && (c < 'a' || c > 'f') {
			return false
		}
	}
	return true
}

// cIdent maps an Oak value name to its C spelling: the name itself, or
// oak_id_<name> when the name is reserved. The mapping is injective: two
// escaped names differ where the Oak names do, two unescaped names are
// the Oak names, and an escaped spelling starts with oak_, which no
// unescaped one does because reservedValue takes every oak_ name.
//
// It spells fields and payload members. A variable (a top-level binding,
// a local, a parameter, a receiver, a binder) is spelled by cVariable,
// where it is declared as where it is used: a declaration written with
// cIdent is not the variable its uses name in a unit that escapes the
// name, and they would read the top-level binding instead.
func cIdent(name string) string {
	spelled, _ := valueSpelling(name)
	return spelled
}

// valueSpelling is cIdent's mapping, and says whether the spelling it
// gives is a name of the program written as the program spelled it: not
// escaped, and not one of the compiler's own, which no program can write.
// Such a spelling means in the C what the headers of the unit make of it,
// which is what the lines of nameStops ask about.
func valueSpelling(name string) (spelled string, asWritten bool) {
	// A binding of function type declared under a builtin's name is
	// compiled under an internal spelling (ast.BuiltinShadowName); in C it
	// is the value the program named.
	if user, shadowed := ast.BuiltinShadowed(name); shadowed {
		name = user
	}
	// An instance of a generic function is the value its spelling names
	// (ast.InstanceName).
	if spelling, isInstance := ast.InstanceNamed(name); isInstance {
		name = spelling
	}
	// A name the spelling changed is held to the reserved spellings like
	// any other, whoever made it up: the spelling of a name that begins
	// with a character outside ASCII begins with an underscore.
	spelled = cSpelling(name)
	if spelled == name && compilerName(name) {
		return spelled, false
	}
	if !reservedValue(spelled) {
		return spelled, true
	}
	return valueEscape + spelled, false
}

// valueEscape and symbolEscape are the two escape prefixes. The symbol
// escape puts a digit where an Oak name would start, like the lifted
// literals (oak_0lit_<n>), the labels of addressed globals (oak_0g_<name>),
// the pointer types of function-typed elements (oak_0fnptr_<signature>)
// and the method length prefix (oak_6Handle_merge): no Oak name, escaped
// or not, can produce it, so nothing else has to be reserved for it, and
// the underscore after the zeros keeps it apart from those four.
const (
	valueEscape  = "oak_id_"
	symbolEscape = "oak_0_"
)

// reservedSymbol reports whether oak_<name> is a name the emitter may
// define itself, or the escaped spelling of a value. Where a helper family
// has a grammar, the name is held against the grammar and not against the
// family's prefix: the fewer names are escaped, the fewer symbols of a
// program differ from oak_<name>.
func reservedSymbol(name string) bool {
	if strings.HasPrefix(name, "_") {
		// oak__seq_0, oak__scrutinee_0: after the prefix, a leading
		// underscore is the `__` the compiler's temporaries are spelled with.
		return true
	}
	if emitterSymbols[name] {
		return true
	}
	for _, family := range emitterFamilies {
		if strings.HasPrefix(name, family) {
			return true
		}
	}
	stem, rest, split := strings.Cut(name, "_")
	if !split {
		return false
	}
	if arithmeticStems[stem] {
		return integerNames[rest] // oak_add_u8: the prelude's total arithmetic
	}
	switch stem {
	case "view", "span", "arr":
		// oak_view_u8, oak_span_index_oak_Point, oak_arr_u8_16, and
		// oak_view_0oak_slab_SlabSlot, where the element gave way to
		// another with the same fragment (elementIdent).
		word, _, _ := strings.Cut(rest, "_")
		return elementWords[strings.TrimLeft(word, "0")]
	case "volatile":
		// oak_volatile_zero_bytes, and the eraser of a span, which is
		// named after its element as a container is:
		// oak_volatile_zero_u8, oak_volatile_zero_0oak_Cell.
		tail, isEraser := strings.CutPrefix(rest, "zero_")
		if !isEraser {
			return false
		}
		word, _, _ := strings.Cut(tail, "_")
		return tail == "bytes" || elementWords[strings.TrimLeft(word, "0")]
	case "assert":
		// oak_assert_eq_u32, oak_assert_ne_Bool.
		if operand, isEqual := strings.CutPrefix(rest, "eq_"); isEqual {
			return scalarNames[operand]
		}
		if operand, isUnequal := strings.CutPrefix(rest, "ne_"); isUnequal {
			return scalarNames[operand]
		}
	case "conv":
		// oak_conv_u8_trunc_u32: the conversion family's own grammar.
		_, _, _, isConversion := typechecker.ConversionParts(rest)
		return isConversion
	case "arith":
		_, _, _, isArithmetic := typechecker.ArithmeticParts(rest)
		return isArithmetic
	case "simd":
		// oak_simd_load_u8x16, and its _proven variant: a member of the
		// simd library.
		return typechecker.KnownLibraryMember("simd", rest) || typechecker.KnownLibraryMember("simd", strings.TrimSuffix(rest, "_proven"))
	case "arm64":
		// oak_arm64_rev32: an instruction function of the arm64 library.
		_, scalar := arm64HelperSources[rest]
		_, vector := arm64VectorIntrinsicSources[rest]
		return scalar || vector || typechecker.KnownLibraryMember("arm64", rest)
	case "id":
		// oak_id_<value> is the escaped spelling of a value name.
		return reservedValue(rest) || cLibraryFunctions[rest]
	}
	if counter, isLaunch := strings.CutPrefix(stem, "la"); isLaunch && decimal(counter) {
		return true // oak_la<n>_grid, the temporaries of a recorded test launch
	}
	return false
}

// cSymbol is the C name of a function, a type, or a specialization
// compiled as part of packageName: oak_<name> for the main package and
// oak_<package>_<name> otherwise, or the same after oak_0_ when that
// spelling is reserved. It is a function of its arguments alone, so every
// generator, the native lanes and the test runner agree on a symbol
// without having emitted anything. Injective for one package: escaped and
// unescaped spellings differ in the digit, and each is the name after a
// fixed prefix.
func cSymbol(packageName, name string) string {
	return cSymbolAt(packageName, name, 0)
}

// programName is the name the emitter writes a function's C names from: the
// program's spelling of a function declared under a builtin's name
// (ast.BuiltinShadowName) and the spelling of an instance of a generic
// function (ast.InstanceName), each of which is compiled under a name no
// program can write, and any other name as it is. cSymbolAt names the
// function's own symbol from it, and the engine of a tail cycle its
// states (emitTrampolineGroup).
func programName(name string) string {
	if user, shadowed := ast.BuiltinShadowed(name); shadowed {
		return user
	}
	if spelling, isInstance := ast.InstanceNamed(name); isInstance {
		return spelling
	}
	return name
}

// inProgramOrder returns the members of a tail cycle in the order of the
// names the program gave them (programName), which are the names its
// engine and its states are made from. The analysis lists them by the
// names the compiler has (discipline.TrampolineGroups), and a member
// under a name no program can write would come before every other: the
// text of a cycle is a function of the program's names, and a function
// does not move in it when the compiler renames it. Two members the
// program spells alike keep the order of the compiler's names.
func inProgramOrder(members []string) []string {
	ordered := append([]string(nil), members...)
	sort.SliceStable(ordered, func(i, j int) bool {
		left, right := programName(ordered[i]), programName(ordered[j])
		if left != right {
			return left < right
		}
		return ordered[i] < ordered[j]
	})
	return ordered
}

// cSymbolAt is cSymbol's spelling moved `further` steps along the escape:
// oak_<name>, oak_0_<name>, oak_00_<name>, ... A function always takes
// step zero. A type takes the first step at which neither its name nor a
// name derived from it is in use (prepareNames).
func cSymbolAt(packageName, name string, further int) string {
	// A root function declared under a builtin's name is compiled under an
	// internal spelling (ast.BuiltinShadowName); its C name is the one the
	// program's spelling gives.
	if user, shadowed := ast.BuiltinShadowed(name); shadowed {
		name = user
	}
	// An instance of a generic function is compiled under a name no
	// program can write (ast.InstanceName); its C name is the one its
	// spelling gives, `oak_same_u32` for `same` at `u32`.
	if spelling, isInstance := ast.InstanceNamed(name); isInstance {
		name = spelling
	}
	// What is reserved is judged on the spelling (cSpelling). A name the
	// spelling changed is held to it whoever made the name up, as in
	// cIdent; whether an unchanged name is the compiler's is judged on the
	// name, as it always was.
	spelled := cSpelling(name)
	changed := spelled != name
	// Judged before the package joins it: `_f` in package p would read
	// p__f, the spelling of a package-qualified name.
	reserved := (changed || !compilerName(name)) && strings.HasPrefix(spelled, "_")
	if packageName != "" && packageName != "main" {
		name = packageName + "_" + name
		spelled = cSpelling(packageName) + "_" + spelled
	}
	if reserved || ((changed || !compilerName(name)) && reservedSymbol(spelled)) {
		further++
	}
	if further == 0 {
		return "oak_" + spelled
	}
	return "oak_" + strings.Repeat("0", further) + "_" + spelled
}

// FFISymbolClaim says what the generated C already means by a symbol the
// FFI binds as written (an export marker's symbol, an extern binding's),
// or "" when the symbol is free: a C keyword, a name the unit defines
// without the oak_ prefix, a name of its OAK_ macro namespace, or a name it
// keeps for itself under oak_ (a helper, an escaped spelling, a
// temporary). An extern binding (extern true) may name one of the
// emitter's shims, which exist to be bound, and `main`. The C library's
// own names are not claims: binding one is what an extern is for, and a
// freestanding program may export its own `memcpy`.
func FFISymbolClaim(symbol string, extern bool) string {
	if IsCKeyword(symbol) {
		return "a C keyword"
	}
	if unitNames[symbol] && !(extern && symbol == "main") {
		return "a name the generated C defines"
	}
	if index, isLiteral := strings.CutPrefix(symbol, "str_lit_"); isLiteral && decimal(index) {
		return "a name the generated C defines"
	}
	if strings.HasPrefix(symbol, "OAK_") {
		return "in the macro namespace of the generated C"
	}
	name, prefixed := strings.CutPrefix(symbol, "oak_")
	if !prefixed {
		return ""
	}
	if strings.HasPrefix(name, "id_") || strings.HasPrefix(name, "0") || strings.HasPrefix(name, "_") {
		return "a spelling the generated C keeps for escaped names and temporaries"
	}
	if !reservedSymbol(name) {
		return ""
	}
	if extern {
		for _, family := range bindableFamilies {
			if strings.HasPrefix(name, family) {
				return ""
			}
		}
	}
	return "a helper of the generated C"
}

// IsCKeyword reports whether C reserves the spelling as a keyword, with or
// without a leading underscore. The C stage reports such an export symbol
// as invalid rather than as a conflict (docs/spec/92-ffi.md section 2.9.3,
// OAK-F0109).
func IsCKeyword(symbol string) bool {
	return cKeywords[symbol] || cUnderscoreKeywords[symbol]
}

// cUnderscoreKeywords are the keywords C spells with a leading underscore.
var cUnderscoreKeywords = names(`
	_Alignas _Alignof _Atomic _BitInt _Bool _Complex _Decimal128 _Decimal32
	_Decimal64 _Generic _Imaginary _Noreturn _Static_assert _Thread_local`)

// DeclaredSymbols maps every file-scope C name the generated C gives a
// function or a top-level binding of the program to a description of its
// owner ("the function answer"), for the C stage's check of FFI symbols
// (compiler/export_names.go). Types are absent: a type gives way to an
// FFI symbol (prepareNames), a function or a binding cannot.
func DeclaredSymbols(program *ast.Program, packageName string) map[string]string {
	declared := map[string]string{}
	if program == nil {
		return declared
	}
	library := libraryGlobals(program)
	for _, statement := range program.Statements {
		switch declaration := statement.(type) {
		case *ast.FunctionStatement:
			if declaration.Name == nil || declaration.Receiver != nil || len(declaration.TypeParams) != 0 || declaration.ExternSymbol != "" {
				continue
			}
			declared[CFunctionName(packageName, declaration.Name.Value)] = "the function " + declaration.Name.Value
		case *ast.VariableDeclaration:
			if declaration.Name == nil {
				continue
			}
			name := declaration.Name.Value
			spelling := cIdent(name)
			if library[name] {
				spelling = valueEscape + name
			}
			declared[spelling] = "the top-level binding " + name
		}
	}
	return declared
}

// libraryGlobals finds the top-level bindings of the root package that are
// spelled like a file-scope declaration of the C library
// (cLibraryFunctions): `printf: u32 = 40` beside <stdio.h>.
func libraryGlobals(program *ast.Program) map[string]bool {
	var found map[string]bool
	for _, statement := range program.Statements {
		declaration, isDeclaration := statement.(*ast.VariableDeclaration)
		if !isDeclaration || declaration.Name == nil {
			continue
		}
		if name := declaration.Name.Value; cLibraryFunctions[name] && cIdent(name) == name {
			if found == nil {
				found = make(map[string]bool)
			}
			found[name] = true
		}
	}
	return found
}

// escapeEveryVariable has cVariable write every variable of the program
// under the emitter's form, oak_id_<name>. Only a test sets it
// (codegen.EscapeEveryVariable, export_test.go), and no command does: a
// place of the emitter that writes a variable's name by hand, beside a
// declaration that asks cVariable, then names a variable the unit does not
// declare, and the C compiler says so. The refinement guard wrote its
// parameter `value` that way, and the lowered step function of a protocol
// its `state` and `step` (TestAUnitBuildsAndRunsWhateverItsVariablesAreSpelled).
var escapeEveryVariable bool

// cVariable is the C spelling of a variable: a top-level binding, a local,
// a parameter, a receiver, a match or quantifier binder, where it is
// declared and where an expression names it. It is cIdent's, except that
// in a unit with a top-level binding spelled like a file-scope declaration
// of the C library (libraryGlobals) every variable of that name is
// escaped, the binding and the others alike.
//
// The others matter because they may hide the binding. A match binder, a
// quantifier binder and a parameter of a function literal may be spelled
// like a top-level binding of their package, and a function of another
// package may name any variable so. With one spelling for the name, the C
// scope of such a variable hides the global exactly where its Oak scope
// does, which is how every other name is resolved; telling a use of the
// global from a use of a local here would repeat the checker's scoping.
// Fields and payload members are not variables and keep cIdent's
// spelling.
//
// A variable written as the program spelled it is remembered for the stop
// lines of the unit (codegen/name_stops.go). In the prototypes of a
// generated header no parameter is written so.
func (cg *CodeGenerator) cVariable(name string) string {
	if cg.libraryGlobals[name] {
		return valueEscape + name
	}
	spelled, asWritten := valueSpelling(name)
	if asWritten {
		if cg.headerPrototypes || escapeEveryVariable {
			// The parameter of a prototype in a generated header: a
			// name nothing else of the header refers to, which a macro
			// of the file that includes the header must not reach
			// (docs/spec/92-ffi.md section 2.6).
			return valueEscape + spelled
		}
		cg.nameWritten(spelled)
	}
	return spelled
}

// cMember is the C spelling of a record field or of a payload member
// where it stands as an identifier of its own: in the declaration of the
// member, after a `.`, in a designated initializer, as the operand of
// `offsetof`. It is cIdent's, and the unit remembers a spelling that is
// not escaped (nameStops). A member that is a part of a longer name (the
// field in oak_layout_off_<T>_<field>) is spelled by cIdent and is not
// remembered: no macro reaches a part of an identifier.
//
// A member is remembered where a variable of the compiler's own is not,
// because the front end does not hold the name of a variant to the rule
// that keeps `__` out of an identifier (docs/spec/83-modules.md section
// 7): a variant `__APPLE__` is a name of the program, and its payload
// member is written as it is spelled.
func (cg *CodeGenerator) cMember(name string) string {
	spelled := cIdent(name)
	if spelled != "" && !strings.HasPrefix(spelled, valueEscape) && (spelled[0] < '0' || spelled[0] > '9') {
		cg.nameWritten(spelled)
	}
	return spelled
}

// prepareNames settles, before anything is emitted, the two spellings that
// depend on the whole translation unit: which top-level bindings are
// spelled like a declaration of the C library, and the C name of every
// type.
//
// A sum type owns more names than its own: oak_<T>_tag, a constructor
// oak_<T>_<Variant> and a tag oak_<T>_tag_<Variant> for each variant. A
// function `Color_Red` beside `Color: type = Red | Green`, or a type
// `Color_tag`, would meet one of them. Functions cannot give way, since
// their symbols must not depend on the unit, so the type does: it takes
// the first spelling of cSymbolAt at which its name and every name derived
// from it are free. Types are placed in declaration order, declared ones
// before instantiations, so the result is a function of the program.
func (cg *CodeGenerator) prepareNames(program *ast.Program, tc *typechecker.TypeChecker) {
	cg.libraryGlobals = libraryGlobals(program)
	cg.typeNames = nil
	cg.elementFragments, cg.fragmentOwners = nil, nil

	taken := map[string]bool{}
	declared := map[string]*ast.ADTType{}
	for _, statement := range program.Statements {
		switch declaration := statement.(type) {
		case *ast.FunctionStatement:
			if declaration.Name == nil {
				continue
			}
			if declaration.ExportSymbol != "" {
				taken[declaration.ExportSymbol] = true
			}
			switch {
			case declaration.ExternSymbol != "":
				taken[declaration.ExternSymbol] = true
			case declaration.Receiver != nil:
				if identity, isMethod := methodIdentity(declaration); isMethod {
					typeName, method, _ := strings.Cut(identity, "::")
					taken[cg.cMethodName(typeName, method)] = true
				}
			default:
				taken[cg.cFunctionName(declaration.Name.Value)] = true
			}
		case *ast.ADTType:
			if declaration.Name != nil {
				declared[declaration.Name.Value] = declaration
			}
		}
	}

	place := func(name string, shape *ast.ADTType) {
		if _, placed := cg.typeNames[name]; placed {
			return
		}
		for further := 0; ; further++ {
			candidate := cSymbolAt(cg.packageName, name, further)
			symbols := typeSymbols(candidate, shape)
			free := true
			for _, symbol := range symbols {
				if taken[symbol] {
					free = false
					break
				}
			}
			if !free {
				continue
			}
			for _, symbol := range symbols {
				taken[symbol] = true
			}
			if cg.typeNames == nil {
				cg.typeNames = make(map[string]string)
			}
			cg.typeNames[name] = candidate
			return
		}
	}
	for _, statement := range program.Statements {
		if adt, isType := statement.(*ast.ADTType); isType && adt.Name != nil && len(adt.TypeParams) == 0 {
			place(adt.Name.Value, adt)
		}
	}
	if tc != nil {
		for _, instantiation := range tc.ADTInstantiations() {
			if template := declared[instantiation.ADT]; template != nil && len(template.TypeParams) != 0 {
				place(instantiation.MangledName(), template)
			}
		}
	}
}

// typeSymbols are the file-scope names a type emitted as cName defines
// with it: for a sum type, the tag enumeration and each variant's
// constructor and tag (emitADTType); a record or a refinement defines
// only names of the emitter's own families beside its typedef.
func typeSymbols(cName string, shape *ast.ADTType) []string {
	symbols := []string{cName}
	if shape == nil || shape.Refinement != nil {
		return symbols
	}
	if _, isRecord := recordDefinitionShape(shape); isRecord {
		return symbols
	}
	symbols = append(symbols, cName+"_tag")
	for _, variant := range shape.Variants {
		if variant == nil || variant.Name == nil {
			continue
		}
		symbols = append(symbols, variantConstructor(cName, variant.Name.Value), variantTag(cName, variant.Name.Value))
	}
	return symbols
}

// variantConstructor and variantTag are the two names a sum type emitted
// as cName defines for one of its variants: the constructor and the member
// of the tag enumeration. The variant is a part of both names and is
// spelled as one (cSpelling); every site that writes either name asks
// here, so the definition and its uses agree.
func variantConstructor(cName, variant string) string {
	return cName + "_" + cSpelling(variant)
}

func variantTag(cName, variant string) string {
	return cName + "_tag_" + cSpelling(variant)
}
