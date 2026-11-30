package codegen

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"regexp"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/stdlib"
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
// A realization is keyed to the body the theorem is about, not to a name.
// A function gets its builtin form only when all of these hold; otherwise
// it is emitted as its Oak body alone (bitsRealizationFor):
//
//  1. its tokens carry bitsRealizationContext, the context
//     compiler/modules.go stamps on `<stdlib>/bits.oak` loaded as package
//     `bits`, which no user file can carry;
//  2. the bytes of the embedded source at the function's own token range
//     are that function's declaration (they open with its declared name);
//  3. the SHA-256 of those bytes (comments dropped, whitespace collapsed)
//     and of the function's syntax tree as the compiler prints it, taken
//     together with the same for every `bits` function it calls,
//     transitively, equals the value pinned in bitsRealizationPins.
//
// The pins were taken from the source `BitsExtracted.lean` is generated
// from, so they name the bodies the `_eq` theorems describe. Editing a
// realized function, or any `bits` function it is defined through, changes
// its fingerprint: that function and its dependents fall back to their Oak
// bodies, and stdlib/bits_realization_key_test.go fails until the proof is
// re-established and the pin regenerated from the test's output. A user
// package that happens to be called `bits`, the library source compiled
// under another path, or a `replace` alias keeps its Oak bodies.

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

// bitsRealizationPins holds, for each realized operation, the fingerprint
// (bitsFingerprint) of the body its theorem in
// spec/lean/Oak/Stdlib/BitsRealization.lean describes. Regenerate a pin only
// together with the proof: after `stdlib/bits.oak` changes, regenerate
// BitsExtracted.lean, rebuild Oak.Stdlib.BitsRealization, and copy the
// values stdlib/bits_realization_key_test.go prints.
var bitsRealizationPins = map[string]string{
	"add_carry_u32":      "5b12cdae09a957aec5ab78a1f319fa005594cffa7d568855863a57fcc4dedbbe",
	"add_carry_u64":      "c6ae8ffc2c70d933b36d4d9226da7d7055e54b2c86f968d8eb37caf310981962",
	"bit_len_u16":        "060869bef8bab9753bbe684a2c3770266f85f407be1a418bdbb5694315ca5ccd",
	"bit_len_u32":        "ea89e456ce2bd3fc9cda7b8e752515971989980fe71b6e0e466801669f1d899a",
	"bit_len_u64":        "1a5a138e28242eaf951a46466be7ee73434f6d0204677f155c3e3e7c756ec565",
	"bit_len_u8":         "dad294c451f750a1f3545a9e0fc1bc0eb00c70faf46a5750a865df68c4da9441",
	"count_ones_u16":     "68b82ae73432868b2157cc064a0b5627ec5cbc02a860b7a7f6e235e12ed6b6ba",
	"count_ones_u32":     "62a354ca681a498a3cccbd96144bbf74155eb02e66cb7d05ed419830acf3b3e5",
	"count_ones_u64":     "320d9c3b98b846e83213c5a5403fab5a1f576db4beed574377a062556bdd9e13",
	"count_ones_u8":      "166eac8e2c6d70249a2710e6aafefc7d11fb4f27071485fdcc46c7bd63e52a16",
	"leading_zeros_u16":  "a75c03b3e1d5584efc9a3484909377b57d8897f3bbf538a2ad6797e1e27cb89a",
	"leading_zeros_u32":  "4ae67f2a3a19c8e23984a574451e39306ca036e8891d3de9fc98aa9b49a3d80e",
	"leading_zeros_u64":  "9bc7804b52800dd264ecca1b35dbf561247587496849368fb2339d6bcd875be9",
	"leading_zeros_u8":   "9d263ea28dc0a57f7f06c26c67a98863ab24841612e21acb3c40554fb76d7829",
	"mul_wide_u64":       "d2c2fde6e7f2caa064db1acf9b15f634c6b30935b31a2d187e50f96dad782b1f",
	"sub_borrow_u32":     "c07fef86ccd3bf37edeaf96974e40487d95600ef207c408878b96ad3f323ad4f",
	"sub_borrow_u64":     "cefcdbe5258ec90a8376604c28f8d6b00dffa9917598875c933e39b845c86c8c",
	"trailing_zeros_u16": "d9c94a11bdddedba4169b9604e6e3f9f2e5e05eeac5935c2a3718d62e2d9ad69",
	"trailing_zeros_u32": "af4d58c92840b07d9899d5e8ee7a114bd01bce8883bbb70752ad5ac147095c5a",
	"trailing_zeros_u64": "25bd778c89f315452248d149aff66fdbe81297f1ce459d6267bdbe71c3e10441",
	"trailing_zeros_u8":  "a3c4644c22b8c0f4ec0e58799b1343853e93a530395d3e68fef908722ac54880",
}

// bitsDeclaredName is the declared name of a function of the embedded
// `bits` package, read back from its internal name.
func bitsDeclaredName(fn *ast.FunctionStatement) (string, bool) {
	if fn == nil || fn.Name == nil || fn.Receiver != nil || fn.Token.SemanticContext != bitsRealizationContext {
		return "", false
	}
	escaped, qualified := strings.CutPrefix(fn.Name.Value, bitsRealizationPrefix)
	if !qualified {
		return "", false
	}
	return modules.Unescape(escaped)
}

var (
	stdlibLineComment = regexp.MustCompile(`//[^\n]*`)
	stdlibWhitespace  = regexp.MustCompile(`\s+`)
	bitsInternal      = regexp.MustCompile(regexp.QuoteMeta(bitsRealizationPrefix) + `[A-Za-z0-9_]+`)
)

// stdlibDeclarationText is the embedded source of fn's declaration: the bytes
// of source at fn's token range, with comments dropped and whitespace
// collapsed. It fails when the range does not hold the declaration of that
// name, which is the case for any tree not parsed from this source.
func stdlibDeclarationText(source string, fn *ast.FunctionStatement, declared string) (string, bool) {
	start, end := fn.Name.Token.ByteStart, fn.EndToken.ByteEnd
	if start < 0 || end > len(source) || start >= end {
		return "", false
	}
	text := source[start:end]
	if !strings.HasPrefix(text, declared+":") {
		return "", false
	}
	text = stdlibLineComment.ReplaceAllString(text, "")
	return strings.TrimSpace(stdlibWhitespace.ReplaceAllString(text, " ")), true
}

// bitsFingerprint is the SHA-256 of fn's declaration text and printed
// syntax tree and of those of every `bits` function fn calls, transitively,
// in a fixed order. lookup resolves an internal name to its function.
func bitsFingerprint(source string, fn *ast.FunctionStatement, lookup func(string) *ast.FunctionStatement) (string, bool) {
	hash := sha256.New()
	seen := map[string]bool{}
	var visit func(fn *ast.FunctionStatement) bool
	visit = func(fn *ast.FunctionStatement) bool {
		declared, ok := bitsDeclaredName(fn)
		if !ok {
			return false
		}
		if seen[declared] {
			return true
		}
		seen[declared] = true
		text, ok := stdlibDeclarationText(source, fn, declared)
		if !ok {
			return false
		}
		tree := fn.String()
		fmt.Fprintf(hash, "%s\x00%s\x00%s\x00", declared, text, tree)
		callees := bitsInternal.FindAllString(tree, -1)
		sort.Strings(callees)
		for _, callee := range callees {
			target := lookup(callee)
			if target == nil {
				continue // a record type of the package, not a function
			}
			if !visit(target) {
				return false
			}
		}
		return true
	}
	if !visit(fn) {
		return "", false
	}
	return hex.EncodeToString(hash.Sum(nil)), true
}

// bitsRealizationFor returns the builtin form of fn when fn is an operation
// of the embedded `bits` package that has one and whose body is the pinned
// one. lookup resolves the program's internal function names.
func bitsRealizationFor(fn *ast.FunctionStatement, lookup func(string) *ast.FunctionStatement) (bitsRealization, bool) {
	name, ok := bitsDeclaredName(fn)
	if !ok {
		return bitsRealization{}, false
	}
	realization, known := bitsRealizations[name]
	if !known {
		return bitsRealization{}, false
	}
	fingerprint, ok := bitsFingerprint(stdlib.Packages["bits"], fn, lookup)
	if !ok || fingerprint != bitsRealizationPins[name] {
		return bitsRealization{}, false
	}
	return realization, true
}

// BitsRealizationPinMismatches reports, for a linked program that contains
// the embedded `bits` package, every realized operation whose body does not
// have its pinned fingerprint, as `"name": "computed fingerprint",` lines
// ready for bitsRealizationPins. A missing operation is reported too.
func BitsRealizationPinMismatches(program *ast.Program) []string {
	functions := map[string]*ast.FunctionStatement{}
	for _, stmt := range program.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Name != nil && fn.Receiver == nil {
			functions[fn.Name.Value] = fn
		}
	}
	lookup := func(name string) *ast.FunctionStatement { return functions[name] }
	names := make([]string, 0, len(bitsRealizations))
	for name := range bitsRealizations {
		names = append(names, name)
	}
	sort.Strings(names)
	var mismatches []string
	for _, name := range names {
		fn := functions[bitsRealizationPrefix+modules.Escape(name)]
		fingerprint, ok := bitsFingerprint(stdlib.Packages["bits"], fn, lookup)
		if !ok {
			mismatches = append(mismatches, fmt.Sprintf("\t%q: no fingerprint (the program has no such function of the embedded package),", name))
		} else if fingerprint != bitsRealizationPins[name] {
			mismatches = append(mismatches, fmt.Sprintf("\t%q: %q,", name, fingerprint))
		}
	}
	return mismatches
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
