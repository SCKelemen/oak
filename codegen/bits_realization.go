package codegen

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/modules"
)

// C realizations of the standard library `bits` package
// (docs/spec/74-bits.md section 3).
//
// The Oak body of every `bits` operation is its definition: what the
// interpreter runs, what the Lean extraction contains, what `oak prove`
// sees. Whether a C compiler turns the shift-and-mask body into the
// processor's instruction is the optimizer's decision (not made at -O1, not
// made for the 64-bit product on every release), so for the operations
// below the C backend emits the compiler builtin beside the body and
// selects it where the target has the instruction:
//
//	u32 oak_bits__count_uones_uu32( u32 x ) {
//	#if defined(OAK_BITS_COUNT_ONES)
//	    return (u32)__builtin_popcount( x );
//	#else
//	    ...the Oak body...
//	#endif
//	}
//
// Each realization is transliterated in
// spec/lean/Oak/Stdlib/BitsRealization.lean over the builtins' documented
// contract and proved equal, for every operand, to the extracted definition
// (BitsExtracted.lean) — including that no builtin is evaluated where it is
// undefined (`__builtin_clz(0)`, `__builtin_ctz(0)`).
// codegen/bits_realization_test.go pins the text below to that
// transliteration, so a change to either side has to visit the other.
//
// A realization is keyed to the embedded standard library source, not to a
// name: bitsRealizationContext is the context compiler/modules.go stamps on
// the tokens of `<stdlib>/bits.oak` loaded as package `bits`, which no user
// file can carry. A user package that happens to be called `bits`, the
// library source compiled under another path, or a `replace` alias keeps
// its Oak bodies.

// bitsRealizationContext is the semantic context of the embedded `bits`
// package (compiler/modules.go, finishPackage: `<path>#<file>`).
const bitsRealizationContext = "bits#<stdlib>/bits.oak"

// bitsRealizationPrefix precedes the escaped declared name in the internal
// name of each of the package's declarations in the linked program
// (docs/spec/83-modules.md section 7, modules.Escape).
const bitsRealizationPrefix = "bits" + modules.Separator

// bitsRealizationGates is emitted once, before the first realized
// function. Each macro names a family whose builtin is an instruction of
// the target — never a call into the compiler's runtime library, which a
// freestanding link does not have:
//
//   - the overflow builtins are inline arithmetic on every target;
//   - population count: AArch64 with NEON (`cnt`, `addv`), x86 with POPCNT,
//     RV64 with Zbb (`cpop`);
//   - zero counts: AArch64 (`clz`, `rbit`), x86-64 (`bsr`/`bsf`, or
//     `lzcnt`/`tzcnt`), RV64 with Zbb, and 32-bit Arm with CLZ under clang
//     (Cortex-M0+ has no CLZ and gets the body);
//   - the 64-bit product: a 64-bit target with a high-multiply instruction
//     (`umulh`, `mul`, `mulhu`). `__SIZEOF_INT128__` alone is not enough:
//     wasm32 defines it and multiplies through `__multi3`.
//
// The width test states the builtins' operand types (`unsigned int` is the
// 32-bit operand and `unsigned long long` the 64-bit one), which the
// transliteration assumes. OAK_PORTABLE_INTRINSICS selects the Oak body
// everywhere, which is how the differential test runs both.
const bitsRealizationGates = `/* bits realizations: compiler builtins where the target has the
   instruction (docs/spec/74-bits.md section 3), each proved equal to the
   Oak body in spec/lean/Oak/Stdlib/BitsRealization.lean */
#if !defined(OAK_PORTABLE_INTRINSICS) && (defined(__GNUC__) || defined(__clang__)) && __SIZEOF_INT__ == 4 && __SIZEOF_LONG_LONG__ == 8
#define OAK_BITS_CARRY 1
#if (defined(__aarch64__) && defined(__ARM_NEON) && !defined(OAK_SCALAR_SIMD)) || defined(__POPCNT__) || (defined(__riscv_zbb) && __riscv_xlen == 64)
#define OAK_BITS_COUNT_ONES 1
#endif
#if defined(__aarch64__) || defined(__x86_64__) || (defined(__riscv_zbb) && __riscv_xlen == 64) || (defined(__clang__) && defined(__ARM_FEATURE_CLZ))
#define OAK_BITS_COUNT_ZEROS 1
#endif
#if defined(__SIZEOF_INT128__) && (defined(__aarch64__) || defined(__x86_64__) || (defined(__riscv) && __riscv_xlen == 64 && defined(__riscv_mul)))
#define OAK_BITS_MUL_WIDE 1
#endif
#endif

`

// bitsRealization is one operation's builtin form: the gate macro and the C
// statements, in which RESULT stands for the C spelling of the function's
// return type.
type bitsRealization struct {
	gate string
	body string
}

// bitsRealizations maps the package's declared names to their builtin
// forms. The parameter names are the Oak declaration's (`x`; `a`, `b`,
// `carry` or `borrow`).
var bitsRealizations = map[string]bitsRealization{
	"count_ones_u8":  {"OAK_BITS_COUNT_ONES", "    return (u32)__builtin_popcount( (u32)x );\n"},
	"count_ones_u16": {"OAK_BITS_COUNT_ONES", "    return (u32)__builtin_popcount( (u32)x );\n"},
	"count_ones_u32": {"OAK_BITS_COUNT_ONES", "    return (u32)__builtin_popcount( x );\n"},
	"count_ones_u64": {"OAK_BITS_COUNT_ONES", "    return (u32)__builtin_popcountll( x );\n"},

	"leading_zeros_u8":  {"OAK_BITS_COUNT_ZEROS", "    return x == 0u ? 8u : (u32)__builtin_clz( (u32)x ) - 24u;\n"},
	"leading_zeros_u16": {"OAK_BITS_COUNT_ZEROS", "    return x == 0u ? 16u : (u32)__builtin_clz( (u32)x ) - 16u;\n"},
	"leading_zeros_u32": {"OAK_BITS_COUNT_ZEROS", "    return x == 0u ? 32u : (u32)__builtin_clz( x );\n"},
	"leading_zeros_u64": {"OAK_BITS_COUNT_ZEROS", "    return x == 0u ? 64u : (u32)__builtin_clzll( x );\n"},

	"trailing_zeros_u8":  {"OAK_BITS_COUNT_ZEROS", "    return (u32)__builtin_ctz( (u32)x | 0x100u );\n"},
	"trailing_zeros_u16": {"OAK_BITS_COUNT_ZEROS", "    return (u32)__builtin_ctz( (u32)x | 0x10000u );\n"},
	"trailing_zeros_u32": {"OAK_BITS_COUNT_ZEROS", "    return x == 0u ? 32u : (u32)__builtin_ctz( x );\n"},
	"trailing_zeros_u64": {"OAK_BITS_COUNT_ZEROS", "    return x == 0u ? 64u : (u32)__builtin_ctzll( x );\n"},

	"bit_len_u8":  {"OAK_BITS_COUNT_ZEROS", "    return x == 0u ? 0u : 32u - (u32)__builtin_clz( (u32)x );\n"},
	"bit_len_u16": {"OAK_BITS_COUNT_ZEROS", "    return x == 0u ? 0u : 32u - (u32)__builtin_clz( (u32)x );\n"},
	"bit_len_u32": {"OAK_BITS_COUNT_ZEROS", "    return x == 0u ? 0u : 32u - (u32)__builtin_clz( x );\n"},
	"bit_len_u64": {"OAK_BITS_COUNT_ZEROS", "    return x == 0u ? 0u : 64u - (u32)__builtin_clzll( x );\n"},

	"add_carry_u32":  {"OAK_BITS_CARRY", bitsCarryBody("u32", "add", "carry", "sum", "carry")},
	"add_carry_u64":  {"OAK_BITS_CARRY", bitsCarryBody("u64", "add", "carry", "sum", "carry")},
	"sub_borrow_u32": {"OAK_BITS_CARRY", bitsCarryBody("u32", "sub", "borrow", "difference", "borrow")},
	"sub_borrow_u64": {"OAK_BITS_CARRY", bitsCarryBody("u64", "sub", "borrow", "difference", "borrow")},

	"mul_wide_u64": {"OAK_BITS_MUL_WIDE", "    unsigned __int128 product = (unsigned __int128)a * (unsigned __int128)b;\n" +
		"    return ((RESULT){ .high = (u64)( product >> 64 ), .low = (u64)product });\n"},
}

// bitsCarryBody is the two-step carry (or borrow) chain over the overflow
// builtins: the operands, then the incoming bit. At most one step reports,
// so the outgoing bit is their disjunction.
func bitsCarryBody(word, op, incoming, low, outgoing string) string {
	return fmt.Sprintf("    %[1]s partial, result;\n"+
		"    int first = __builtin_%[2]s_overflow( a, b, &partial );\n"+
		"    int second = __builtin_%[2]s_overflow( partial, (%[1]s)( %[3]s != 0 ), &result );\n"+
		"    return ((RESULT){ .%[4]s = result, .%[5]s = (Bool)( first | second ) });\n",
		word, op, incoming, low, outgoing)
}

// bitsRealizationFor returns the builtin form of fn when fn is an operation
// of the embedded `bits` package that has one.
func bitsRealizationFor(fn *ast.FunctionStatement) (bitsRealization, bool) {
	if fn == nil || fn.Name == nil || fn.Receiver != nil || fn.Token.SemanticContext != bitsRealizationContext {
		return bitsRealization{}, false
	}
	escaped, qualified := strings.CutPrefix(fn.Name.Value, bitsRealizationPrefix)
	if !qualified {
		return bitsRealization{}, false
	}
	name, wellFormed := modules.Unescape(escaped)
	if !wellFormed {
		return bitsRealization{}, false
	}
	realization, known := bitsRealizations[name]
	return realization, known
}

// emitBitsRealizationOpen writes the builtin branch of a realized function
// and leaves the preprocessor in the branch that holds the Oak body; the
// caller closes it with emitBitsRealizationClose after emitting that body.
func (cg *CodeGenerator) emitBitsRealizationOpen(realization bitsRealization, resultType string) {
	cg.writeRaw("#if defined(" + realization.gate + ")\n")
	cg.writeRaw(strings.ReplaceAll(realization.body, "RESULT", resultType))
	cg.writeRaw("#else\n")
}

func (cg *CodeGenerator) emitBitsRealizationClose() {
	cg.writeRaw("#endif\n")
}
