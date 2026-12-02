package arm64

import (
	"encoding/binary"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
)

// ---- Layer 1: Real darwin/arm64 hardware silicon differential for UDIV/SDIV -

func TestISAArm64DivisionEdgeCasesOnHardware(t *testing.T) {
	if runtime.GOARCH != "arm64" {
		t.Skip("hardware differential requires an arm64 host")
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}

	type divPair struct {
		label string
		a, b  uint64
	}
	const (
		int64Min = uint64(0x8000000000000000)
		int64Max = uint64(0x7FFFFFFFFFFFFFFF)
		neg1_64  = uint64(0xFFFFFFFFFFFFFFFF)
		int32Min = uint64(0x0000000080000000)
		int32Max = uint64(0x000000007FFFFFFF)
		neg1_32  = uint64(0x00000000FFFFFFFF)
	)

	// Explicitly exercise every ARMv8-A UDIV/SDIV edge case for both 64-bit & 32-bit
	// (including nonzero upper 32 bits on 32-bit inputs to verify zero-extension of Wd -> Xd).
	pairs := []divPair{
		// Divisor == 0 across all required dividends: 0, 1, -1, INT_MIN, INT_MAX, random
		{"zero_0", 0, 0},
		{"zero_1", 1, 0},
		{"zero_neg1_64", neg1_64, 0},
		{"zero_int64_min", int64Min, 0},
		{"zero_int64_max", int64Max, 0},
		{"zero_int32_min", int32Min, 0},
		{"zero_int32_max", int32Max, 0},
		{"zero_neg1_32", neg1_32, 0},
		{"zero_upper_garbage", 0xDEADBEEF80000000, 0xCAFEBABE00000000},
		{"zero_rand1", 0x123456789ABCDEF0, 0},
		{"zero_rand2", 0xFEDCBA9876543210, 0},
		// Signed overflow & boundary divisors (64-bit)
		{"sdiv64_intmin_neg1", int64Min, neg1_64},
		{"sdiv64_intmin_1", int64Min, 1},
		{"sdiv64_intmin_2", int64Min, 2},
		{"sdiv64_intmin_neg2", int64Min, neg1_64 - 1},
		{"sdiv64_intmax_neg1", int64Max, neg1_64},
		{"sdiv64_intmax_1", int64Max, 1},
		{"sdiv64_neg1_neg1", neg1_64, neg1_64},
		{"sdiv64_0_neg1", 0, neg1_64},
		{"sdiv64_neg7_2", uint64(0xFFFFFFFFFFFFFFF9), 2},
		{"sdiv64_7_neg2", 7, uint64(0xFFFFFFFFFFFFFFFE)},
		{"sdiv64_neg7_neg2", uint64(0xFFFFFFFFFFFFFFF9), uint64(0xFFFFFFFFFFFFFFFE)},
		// Signed overflow & boundary divisors (32-bit, with and without upper-32 garbage)
		{"sdiv32_intmin_neg1", int32Min, neg1_32},
		{"sdiv32_intmin_neg1_hi", 0xAAAAAAAA80000000, 0x55555555FFFFFFFF},
		{"sdiv32_intmin_1", int32Min, 1},
		{"sdiv32_intmin_2", int32Min, 2},
		{"sdiv32_intmin_neg2", int32Min, 0xFFFFFFFE},
		{"sdiv32_intmax_neg1", int32Max, neg1_32},
		{"sdiv32_neg1_neg1", neg1_32, neg1_32},
		{"sdiv32_0_neg1", 0, neg1_32},
		{"sdiv32_neg7_2", 0xFFFFFFF9, 2},
		{"sdiv32_7_neg2", 7, 0xFFFFFFFE},
	}
	// Deterministic PRNG pairs (including explicit zero-divisor randoms)
	seed := uint64(0xD1B54A32D192ED03)
	next := func() uint64 {
		seed = seed*6364136223846793005 + 1442695040888963407
		return seed
	}
	for i := 0; i < 8; i++ {
		pairs = append(pairs, divPair{fmt.Sprintf("zero_prng_%d", i), next(), 0})
		pairs = append(pairs, divPair{fmt.Sprintf("prng_%d", i), next(), next()})
	}

	insns := []struct {
		name    string
		asmLine string
	}{
		{"udiv_x", "udiv x0, x0, x1"},
		{"sdiv_x", "sdiv x0, x0, x1"},
		{"udiv_w", "udiv w0, w0, w1"},
		{"sdiv_w", "sdiv w0, w0, w1"},
	}
	words := make([]uint32, len(insns))
	for i, ins := range insns {
		words[i] = assembleWord(t, ins.asmLine, 0, nil)
	}

	// 1. Run compiled Oak isa/arm64 (both step_word AND eval_{u,s}div{64,32}!)
	var oakSrc strings.Builder
	oakSrc.WriteString(`package main
isa := import("github.com/sckelemen/oak/isa/arm64")

putchar: (ch: c.Int): c.Int = c.extern("putchar")

put_hex4: (n: u64): () {
  ch: u64 = n < u64(10) ? (u64(48) + n) | (u64(87) + n)
  _ = putchar(c.Int(i32_bits_u32(u32_trunc_u64(ch))))
}

put_hex64: (v: u64): () {
  k: u64 = u64(60)
  i: u32 = u32(0)
  while i < u32(16) {
    put_hex4((v >> k) & u64(15))
    k = k - u64(4)
    i = i + u32(1)
  }
}

run_one: (w: u32, a: u64, b: u64, want_eval: u64): () {
  s0: isa.State = isa.write_x(isa.write_x(isa.zero_state(), u8(0), a), u8(1), b)
  s1: isa.State = isa.step_word(s0, w) ?
  | .Ok(next) => next
  | .Unknown => {
      assert(false)
      s0
    }
  got: u64 = isa.read_x(s1, u8(0))
  assert(got == want_eval)
  assert(isa.flags_to_nzcv(s1.flags) == u8(0))
  put_hex64(got)
  _ = putchar(c.Int(32))
  put_hex4(u64(isa.flags_to_nzcv(s1.flags)))
  _ = putchar(c.Int(10))
}

main: (): i32 {
`)
	fmt.Fprintf(&oakSrc, "  in_a: [%d]u64 = [%d]u64{", len(pairs), len(pairs))
	for i, p := range pairs {
		if i > 0 {
			oakSrc.WriteString(", ")
		}
		fmt.Fprintf(&oakSrc, "u64(0x%x)", p.a)
	}
	oakSrc.WriteString("}\n")
	fmt.Fprintf(&oakSrc, "  in_b: [%d]u64 = [%d]u64{", len(pairs), len(pairs))
	for i, p := range pairs {
		if i > 0 {
			oakSrc.WriteString(", ")
		}
		fmt.Fprintf(&oakSrc, "u64(0x%x)", p.b)
	}
	oakSrc.WriteString("}\n")

	evalExprs := []string{
		"isa.eval_udiv64(in_a[j], in_b[j])",
		"isa.eval_sdiv64(in_a[j], in_b[j])",
		"u64(isa.eval_udiv32(u32_trunc_u64(in_a[j]), u32_trunc_u64(in_b[j])))",
		"u64(isa.eval_sdiv32(u32_trunc_u64(in_a[j]), u32_trunc_u64(in_b[j])))",
	}
	oakSrc.WriteString("  j: u32 = u32(0)\n")
	for i, w := range words {
		fmt.Fprintf(&oakSrc, "  j = u32(0)\n  while j < u32(%d) {\n    run_one(u32(0x%08X), in_a[j], in_b[j], %s)\n    j = j + u32(1)\n  }\n",
			len(pairs), w, evalExprs[i])
	}
	oakSrc.WriteString("  0\n}\n")
	oakOut := runOakWithISA(t, oakSrc.String())

	// 2. Execute the EXACT same UDIV/SDIV instructions on real darwin/arm64 silicon!
	var cSrc strings.Builder
	cSrc.WriteString("#include <stdio.h>\n#include <stdint.h>\n")
	cSrc.WriteString("typedef struct { uint64_t x0, nzcv; } out_t;\n")
	for i, ins := range insns {
		fmt.Fprintf(&cSrc, "static out_t hw_%d(uint64_t a, uint64_t b) {\n", i)
		cSrc.WriteString("  register uint64_t r0 __asm__(\"x0\") = a;\n")
		cSrc.WriteString("  register uint64_t r1 __asm__(\"x1\") = b;\n")
		cSrc.WriteString("  uint64_t fl = 0;\n")
		cSrc.WriteString("  __asm__ volatile(\n")
		cSrc.WriteString("    \"msr nzcv, xzr\\n\\t\"\n")
		fmt.Fprintf(&cSrc, "    %q\n", ins.asmLine+"\n\t")
		cSrc.WriteString("    \"mrs %[fl], nzcv\\n\\t\"\n")
		cSrc.WriteString("    : \"+r\"(r0), \"+r\"(r1), [fl] \"=r\"(fl)\n")
		cSrc.WriteString("    : : \"cc\");\n")
		cSrc.WriteString("  out_t o = { r0, (fl >> 28) & 0xF };\n  return o;\n}\n")
	}
	cSrc.WriteString("int main(void) {\n  static const uint64_t ins[][2] = {\n")
	for _, p := range pairs {
		fmt.Fprintf(&cSrc, "    {0x%xULL, 0x%xULL},\n", p.a, p.b)
	}
	cSrc.WriteString("  };\n  int n = (int)(sizeof(ins) / sizeof(ins[0]));\n")
	for i := range insns {
		fmt.Fprintf(&cSrc, "  for (int j = 0; j < n; j++) { out_t o = hw_%d(ins[j][0], ins[j][1]); printf(\"%%016llx %%llx\\n\", (unsigned long long)o.x0, (unsigned long long)o.nzcv); }\n", i)
	}
	cSrc.WriteString("  return 0;\n}\n")

	hwDir := t.TempDir()
	hwC := filepath.Join(hwDir, "div_hw.c")
	hwBin := filepath.Join(hwDir, "div_hw")
	if err := os.WriteFile(hwC, []byte(cSrc.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(cc, "-std=c11", "-O1", "-o", hwBin, hwC).CombinedOutput(); err != nil {
		t.Fatalf("cc failed: %v\n%s", err, out)
	}
	hwOutBytes, err := exec.Command(hwBin).CombinedOutput()
	if err != nil {
		t.Fatalf("div_hw binary failed: %v\n%s", err, hwOutBytes)
	}

	oakLines := strings.Split(strings.TrimSpace(oakOut), "\n")
	hwLines := strings.Split(strings.TrimSpace(string(hwOutBytes)), "\n")
	wantLines := len(insns) * len(pairs)
	if len(oakLines) != wantLines || len(hwLines) != wantLines {
		t.Fatalf("line counts oak=%d hw=%d want=%d", len(oakLines), len(hwLines), wantLines)
	}
	for idx := 0; idx < wantLines; idx++ {
		if oakLines[idx] != hwLines[idx] {
			ii := idx / len(pairs)
			pi := idx % len(pairs)
			t.Errorf("%s on %s (%#x, %#x):\n  isa/arm64: %s\n  silicon  : %s",
				insns[ii].name, pairs[pi].label, pairs[pi].a, pairs[pi].b, oakLines[idx], hwLines[idx])
		}
	}
	// Spot-check key ARMv8-A edge outputs explicitly in the silicon trace.
	idxOf := func(insIdx int, label string) int {
		for pi, p := range pairs {
			if p.label == label {
				return insIdx*len(pairs) + pi
			}
		}
		t.Fatalf("missing pair %q", label)
		return 0
	}
	if got := hwLines[idxOf(0, "zero_int64_min")]; got != "0000000000000000 0" {
		t.Fatalf("udiv64(INT64_MIN, 0) = %q, want 0", got)
	}
	if got := hwLines[idxOf(1, "sdiv64_intmin_neg1")]; got != "8000000000000000 0" {
		t.Fatalf("sdiv64(INT64_MIN, -1) = %q, want 0x8000000000000000", got)
	}
	if got := hwLines[idxOf(3, "sdiv32_intmin_neg1_hi")]; got != "0000000080000000 0" {
		t.Fatalf("sdiv32(INT32_MIN, -1) with high garbage = %q, want 0x0000000080000000", got)
	}
	t.Logf("division hardware differential (%s/%s): 100%% agreement on 4 instructions (udiv/sdiv 64/32) × %d edge & random pairs = %d executions (div-by-0 -> 0, INT_MIN/-1 -> INT_MIN, 32-bit zero-ext verified)",
		runtime.GOOS, runtime.GOARCH, len(pairs), wantLines)
}

// ---- Layer 2 & 3: Production verifier (E4a) + Encoded-Words verifier (E4b/E5)
// ---- + Universal oak prove theorems on UDIV/SDIV edge cases (#1317) ---------

func encodeAsmSnippet(t *testing.T, asmUnit string) (*asm.Function, []uint32) {
	t.Helper()
	unit, errs := asm.ParseUnit("div_edge.arm64.oakasm", asmUnit)
	if len(errs) != 0 {
		t.Fatalf("ParseUnit: %v\n%s", errs, asmUnit)
	}
	fn := unit.Functions[0]
	raw, relocs, err := asm.EncodeFunction(fn)
	if err != nil {
		t.Fatalf("EncodeFunction(%s): %v", fn.Name, err)
	}
	if len(relocs) != 0 {
		t.Fatalf("EncodeFunction(%s): unexpected relocs %v", fn.Name, relocs)
	}
	words := make([]uint32, len(raw)/4)
	for i := range words {
		words[i] = binary.LittleEndian.Uint32(raw[i*4:])
	}
	return fn, words
}

func TestISAArm64DivisionEdgeCasesAgainstVerifier(t *testing.T) {
	spec, err := Model()
	if err != nil {
		t.Fatalf("Model(): %v", err)
	}

	// ---- Subtest A: E4b/E5 VerifyEncodedWords over UNRESTRICTED full 64/32-bit
	// domains (NO cbz, NO overflow branch!) directly on raw machine words! ----
	t.Run("EncodedWordsUnrestrictedFullDomain", func(t *testing.T) {
		cases := []struct {
			fnName string
			asm    string
		}{
			{"eval_udiv64", "eval_udiv64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  udiv x0, x0, x1\n  ret\n}\n"},
			{"eval_sdiv64", "eval_sdiv64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  sdiv x0, x0, x1\n  ret\n}\n"},
			{"eval_udiv32", "eval_udiv32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  udiv w0, w0, w1\n  ret\n}\n"},
			{"eval_sdiv32", "eval_sdiv32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  sdiv w0, w0, w1\n  ret\n}\n"},
		}
		for _, tc := range cases {
			_, words := encodeAsmSnippet(t, tc.asm)
			sig := spec.Funcs[tc.fnName]
			if sig == nil {
				t.Fatalf("spec missing %s", tc.fnName)
			}
			v, err := VerifyEncodedWords(tc.fnName, words, sig, sig.Body)
			if err != nil {
				t.Fatalf("VerifyEncodedWords(%s): err=%v", tc.fnName, err)
			}
			if v.Kind != asm.VerdictProven {
				t.Fatalf("VerifyEncodedWords(%s) over unrestricted full domain: got %s (%s), want VerdictProven",
					tc.fnName, v.Kind, v.Message)
			}
			// Flip bit 10 (UDIV <-> SDIV): MUST be rejected as VerdictMismatch!
			flipped := append([]uint32(nil), words...)
			flipped[0] ^= 1 << 10
			vFlip, err := VerifyEncodedWords(tc.fnName+"_flip_op", flipped, sig, sig.Body)
			if err != nil {
				t.Fatalf("VerifyEncodedWords(%s flip): unexpected decode err=%v", tc.fnName, err)
			}
			if vFlip.Kind != asm.VerdictMismatch {
				t.Fatalf("VerifyEncodedWords(%s udiv<->sdiv flip): got %s (%s), want VerdictMismatch",
					tc.fnName, vFlip.Kind, vFlip.Message)
			}
		}

		// Negative mutations specifically at b == 0 AND INT_MIN / -1 MUST be rejected as VerdictMismatch!
		muts := []struct {
			name   string
			fnName string
			asm    string
			old    string
			mut    string
		}{
			{
				name:   "udiv64_div0_wrong",
				fnName: "eval_udiv64",
				asm:    "eval_udiv64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  udiv x0, x0, x1\n  ret\n}\n",
				old:    "pub eval_udiv64: (a: u64, b: u64): u64 = b == u64(0) ? u64(0) | a / b",
				mut:    "pub eval_udiv64: (a: u64, b: u64): u64 = b == u64(0) ? u64(1) | a / b",
			},
			{
				name:   "udiv32_div0_wrong",
				fnName: "eval_udiv32",
				asm:    "eval_udiv32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  udiv w0, w0, w1\n  ret\n}\n",
				old:    "pub eval_udiv32: (a: u32, b: u32): u32 = b == u32(0) ? u32(0) | a / b",
				mut:    "pub eval_udiv32: (a: u32, b: u32): u32 = b == u32(0) ? u32(0xFFFFFFFF) | a / b",
			},
			{
				name:   "sdiv64_div0_wrong",
				fnName: "eval_sdiv64",
				asm:    "eval_sdiv64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  sdiv x0, x0, x1\n  ret\n}\n",
				old:    "b == u64(0) ? u64(0) | (a == min64 && b == neg1 ? min64 | u64_bits_i64(i64_bits_u64(a) / i64_bits_u64(b)))",
				mut:    "b == u64(0) ? u64(1) | (a == min64 && b == neg1 ? min64 | u64_bits_i64(i64_bits_u64(a) / i64_bits_u64(b)))",
			},
			{
				name:   "sdiv64_intmin_neg1_wrong",
				fnName: "eval_sdiv64",
				asm:    "eval_sdiv64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  sdiv x0, x0, x1\n  ret\n}\n",
				old:    "b == u64(0) ? u64(0) | (a == min64 && b == neg1 ? min64 | u64_bits_i64(i64_bits_u64(a) / i64_bits_u64(b)))",
				mut:    "b == u64(0) ? u64(0) | (a == min64 && b == neg1 ? u64(0) | u64_bits_i64(i64_bits_u64(a) / i64_bits_u64(b)))",
			},
			{
				name:   "sdiv32_div0_wrong",
				fnName: "eval_sdiv32",
				asm:    "eval_sdiv32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  sdiv w0, w0, w1\n  ret\n}\n",
				old:    "b == u32(0) ? u32(0) | (a == min32 && b == neg1 ? min32 | u32_bits_i32(i32_bits_u32(a) / i32_bits_u32(b)))",
				mut:    "b == u32(0) ? u32(1) | (a == min32 && b == neg1 ? min32 | u32_bits_i32(i32_bits_u32(a) / i32_bits_u32(b)))",
			},
			{
				name:   "sdiv32_intmin_neg1_wrong",
				fnName: "eval_sdiv32",
				asm:    "eval_sdiv32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  sdiv w0, w0, w1\n  ret\n}\n",
				old:    "b == u32(0) ? u32(0) | (a == min32 && b == neg1 ? min32 | u32_bits_i32(i32_bits_u32(a) / i32_bits_u32(b)))",
				mut:    "b == u32(0) ? u32(0) | (a == min32 && b == neg1 ? u32(0x7FFFFFFF) | u32_bits_i32(i32_bits_u32(a) / i32_bits_u32(b)))",
			},
		}
		for _, m := range muts {
			sources := EmbeddedSources()
			if !strings.Contains(sources["step.oak"], m.old) {
				t.Fatalf("mutation %s: could not locate %q in step.oak", m.name, m.old)
			}
			mutSources := EmbeddedSources()
			mutSources["step.oak"] = strings.Replace(sources["step.oak"], m.old, m.mut, 1)
			mutSpec, err := ParseSpec(mutSources)
			if err != nil {
				t.Fatalf("ParseSpec(%s): %v", m.name, err)
			}
			_, words := encodeAsmSnippet(t, m.asm)
			sig := spec.Funcs[m.fnName]
			mutBody := mutSpec.Funcs[m.fnName].Body
			// VerifyEncodedWords compares decoded machine words (using unmutated ISA)
			// against the mutated Oak specification body -> MUST be VerdictMismatch!
			v, err := VerifyEncodedWords(m.name, words, sig, mutBody)
			if err != nil {
				t.Fatalf("VerifyEncodedWords(%s): unexpected err=%v", m.name, err)
			}
			if v.Kind != asm.VerdictMismatch {
				t.Fatalf("negative mutation %s: got %s (%s), want VerdictMismatch", m.name, v.Kind, v.Message)
			}
		}
		t.Logf("VerifyEncodedWords unrestricted full-domain UDIV/SDIV: 4/4 VerdictProven + 4/4 opcode-flip VerdictMismatch + 6/6 div-by-0 & INT_MIN/-1 mutations rejected as VerdictMismatch")
	})

	// ---- Subtest B: E4a production verifier (`asm.Verify`) directly executing
	// unguarded `udiv`/`sdiv` (NO cbz, NO overflow branch!) at EVERY edge case! ----
	t.Run("ProductionAsmVerifyDirectUnguardedEdgeCases", func(t *testing.T) {
		// Wrapper Oak functions that invoke step.oak's actual eval_udiv64 /
		// eval_sdiv64 / eval_udiv32 / eval_sdiv32 directly at each edge input,
		// paired with BARE unguarded `udiv`/`sdiv` asm units (NO cbz, NO ovf branch!).
		type edgeUnit struct {
			name    string
			oakDecl string
			asmUnit string
		}
		edgeUnits := []edgeUnit{
			// UDIV 64-bit at divisor == 0
			{"udiv64_zero_0", "udiv64_zero_0: (): u64 = eval_udiv64(u64(0), u64(0))",
				"udiv64_zero_0: () -> u64 = {\n  clobber x1\n  mov x0, #0\n  mov x1, #0\n  udiv x0, x0, x1\n  ret\n}\n"},
			{"udiv64_zero_1", "udiv64_zero_1: (): u64 = eval_udiv64(u64(1), u64(0))",
				"udiv64_zero_1: () -> u64 = {\n  clobber x1\n  mov x0, #1\n  mov x1, #0\n  udiv x0, x0, x1\n  ret\n}\n"},
			{"udiv64_zero_neg1", "udiv64_zero_neg1: (): u64 = eval_udiv64(u64(0xFFFFFFFFFFFFFFFF), u64(0))",
				"udiv64_zero_neg1: () -> u64 = {\n  clobber x1\n  mov x0, #-1\n  mov x1, #0\n  udiv x0, x0, x1\n  ret\n}\n"},
			{"udiv64_zero_intmin", "udiv64_zero_intmin: (): u64 = eval_udiv64(u64(0x8000000000000000), u64(0))",
				"udiv64_zero_intmin: () -> u64 = {\n  clobber x1\n  mov x0, #-9223372036854775808\n  mov x1, #0\n  udiv x0, x0, x1\n  ret\n}\n"},
			{"udiv64_zero_intmax", "udiv64_zero_intmax: (): u64 = eval_udiv64(u64(0x7FFFFFFFFFFFFFFF), u64(0))",
				"udiv64_zero_intmax: () -> u64 = {\n  clobber x1\n  mov x0, #9223372036854775807\n  mov x1, #0\n  udiv x0, x0, x1\n  ret\n}\n"},
			// UDIV 32-bit at divisor == 0
			{"udiv32_zero_0", "udiv32_zero_0: (): u32 = eval_udiv32(u32(0), u32(0))",
				"udiv32_zero_0: () -> u32 = {\n  clobber x1\n  mov w0, #0\n  mov w1, #0\n  udiv w0, w0, w1\n  ret\n}\n"},
			{"udiv32_zero_intmin", "udiv32_zero_intmin: (): u32 = eval_udiv32(u32(0x80000000), u32(0))",
				"udiv32_zero_intmin: () -> u32 = {\n  clobber x1\n  mov w0, #0x80000000\n  mov w1, #0\n  udiv w0, w0, w1\n  ret\n}\n"},
			{"udiv32_zero_neg1", "udiv32_zero_neg1: (): u32 = eval_udiv32(u32(0xFFFFFFFF), u32(0))",
				"udiv32_zero_neg1: () -> u32 = {\n  clobber x1\n  mov w0, #0xFFFFFFFF\n  mov w1, #0\n  udiv w0, w0, w1\n  ret\n}\n"},
			// SDIV 64-bit at divisor == 0, INT64_MIN / -1, and signed boundaries
			{"sdiv64_zero_intmin", "sdiv64_zero_intmin: (): u64 = eval_sdiv64(u64(0x8000000000000000), u64(0))",
				"sdiv64_zero_intmin: () -> u64 = {\n  clobber x1\n  mov x0, #-9223372036854775808\n  mov x1, #0\n  sdiv x0, x0, x1\n  ret\n}\n"},
			{"sdiv64_zero_neg1", "sdiv64_zero_neg1: (): u64 = eval_sdiv64(u64(0xFFFFFFFFFFFFFFFF), u64(0))",
				"sdiv64_zero_neg1: () -> u64 = {\n  clobber x1\n  mov x0, #-1\n  mov x1, #0\n  sdiv x0, x0, x1\n  ret\n}\n"},
			{"sdiv64_intmin_neg1", "sdiv64_intmin_neg1: (): u64 = eval_sdiv64(u64(0x8000000000000000), u64(0xFFFFFFFFFFFFFFFF))",
				"sdiv64_intmin_neg1: () -> u64 = {\n  clobber x1\n  mov x0, #-9223372036854775808\n  mov x1, #-1\n  sdiv x0, x0, x1\n  ret\n}\n"},
			{"sdiv64_intmin_1", "sdiv64_intmin_1: (): u64 = eval_sdiv64(u64(0x8000000000000000), u64(1))",
				"sdiv64_intmin_1: () -> u64 = {\n  clobber x1\n  mov x0, #-9223372036854775808\n  mov x1, #1\n  sdiv x0, x0, x1\n  ret\n}\n"},
			{"sdiv64_intmin_2", "sdiv64_intmin_2: (): u64 = eval_sdiv64(u64(0x8000000000000000), u64(2))",
				"sdiv64_intmin_2: () -> u64 = {\n  clobber x1\n  mov x0, #-9223372036854775808\n  mov x1, #2\n  sdiv x0, x0, x1\n  ret\n}\n"},
			{"sdiv64_intmax_neg1", "sdiv64_intmax_neg1: (): u64 = eval_sdiv64(u64(0x7FFFFFFFFFFFFFFF), u64(0xFFFFFFFFFFFFFFFF))",
				"sdiv64_intmax_neg1: () -> u64 = {\n  clobber x1\n  mov x0, #9223372036854775807\n  mov x1, #-1\n  sdiv x0, x0, x1\n  ret\n}\n"},
			{"sdiv64_neg1_neg1", "sdiv64_neg1_neg1: (): u64 = eval_sdiv64(u64(0xFFFFFFFFFFFFFFFF), u64(0xFFFFFFFFFFFFFFFF))",
				"sdiv64_neg1_neg1: () -> u64 = {\n  clobber x1\n  mov x0, #-1\n  mov x1, #-1\n  sdiv x0, x0, x1\n  ret\n}\n"},
			{"sdiv64_0_neg1", "sdiv64_0_neg1: (): u64 = eval_sdiv64(u64(0), u64(0xFFFFFFFFFFFFFFFF))",
				"sdiv64_0_neg1: () -> u64 = {\n  clobber x1\n  mov x0, #0\n  mov x1, #-1\n  sdiv x0, x0, x1\n  ret\n}\n"},
			// SDIV 32-bit at divisor == 0, INT32_MIN / -1, and signed boundaries
			{"sdiv32_zero_intmin", "sdiv32_zero_intmin: (): u32 = eval_sdiv32(u32(0x80000000), u32(0))",
				"sdiv32_zero_intmin: () -> u32 = {\n  clobber x1\n  mov w0, #0x80000000\n  mov w1, #0\n  sdiv w0, w0, w1\n  ret\n}\n"},
			{"sdiv32_intmin_neg1", "sdiv32_intmin_neg1: (): u32 = eval_sdiv32(u32(0x80000000), u32(0xFFFFFFFF))",
				"sdiv32_intmin_neg1: () -> u32 = {\n  clobber x1\n  mov w0, #0x80000000\n  mov w1, #0xFFFFFFFF\n  sdiv w0, w0, w1\n  ret\n}\n"},
			{"sdiv32_intmin_1", "sdiv32_intmin_1: (): u32 = eval_sdiv32(u32(0x80000000), u32(1))",
				"sdiv32_intmin_1: () -> u32 = {\n  clobber x1\n  mov w0, #0x80000000\n  mov w1, #1\n  sdiv w0, w0, w1\n  ret\n}\n"},
			{"sdiv32_intmin_2", "sdiv32_intmin_2: (): u32 = eval_sdiv32(u32(0x80000000), u32(2))",
				"sdiv32_intmin_2: () -> u32 = {\n  clobber x1\n  mov w0, #0x80000000\n  mov w1, #2\n  sdiv w0, w0, w1\n  ret\n}\n"},
			{"sdiv32_intmax_neg1", "sdiv32_intmax_neg1: (): u32 = eval_sdiv32(u32(0x7FFFFFFF), u32(0xFFFFFFFF))",
				"sdiv32_intmax_neg1: () -> u32 = {\n  clobber x1\n  mov w0, #0x7FFFFFFF\n  mov w1, #0xFFFFFFFF\n  sdiv w0, w0, w1\n  ret\n}\n"},
			{"sdiv32_neg1_neg1", "sdiv32_neg1_neg1: (): u32 = eval_sdiv32(u32(0xFFFFFFFF), u32(0xFFFFFFFF))",
				"sdiv32_neg1_neg1: () -> u32 = {\n  clobber x1\n  mov w0, #0xFFFFFFFF\n  mov w1, #0xFFFFFFFF\n  sdiv w0, w0, w1\n  ret\n}\n"},
			{"sdiv32_0_neg1", "sdiv32_0_neg1: (): u32 = eval_sdiv32(u32(0), u32(0xFFFFFFFF))",
				"sdiv32_0_neg1: () -> u32 = {\n  clobber x1\n  mov w0, #0\n  mov w1, #0xFFFFFFFF\n  sdiv w0, w0, w1\n  ret\n}\n"},
		}

		parseOakFn := func(decl string) *ast.FunctionStatement {
			tree, err := compiler.New().WithSource("edge.oak", decl+"\n").Parse().Get()
			if err != nil {
				t.Fatalf("parse %q: %v", decl, err)
			}
			return tree.Root.Statements[0].(*ast.FunctionStatement)
		}

		for _, eu := range edgeUnits {
			fn, _ := encodeAsmSnippet(t, eu.asmUnit)
			fn.Callees = spec.Funcs
			sig := parseOakFn(eu.oakDecl)
			v := asm.Verify(fn, sig, sig.Body)
			if v.Kind != asm.VerdictProven {
				t.Errorf("%s: got verdict=%s (%s), want VerdictProven", eu.name, v.Kind, v.Message)
			}
		}

		// Negative mutations to step.oak at b == 0 and INT_MIN / -1 MUST fail
		// as VerdictMismatch in Oak's production verifier!
		origStep := EmbeddedSources()["step.oak"]
		negCases := []struct {
			name string
			old  string
			mut  string
			eu   edgeUnit
		}{
			{
				name: "udiv64_div0_mut",
				old:  "pub eval_udiv64: (a: u64, b: u64): u64 = b == u64(0) ? u64(0) | a / b",
				mut:  "pub eval_udiv64: (a: u64, b: u64): u64 = b == u64(0) ? u64(1) | a / b",
				eu:   edgeUnits[3], // udiv64_zero_intmin
			},
			{
				name: "udiv32_div0_mut",
				old:  "pub eval_udiv32: (a: u32, b: u32): u32 = b == u32(0) ? u32(0) | a / b",
				mut:  "pub eval_udiv32: (a: u32, b: u32): u32 = b == u32(0) ? u32(1) | a / b",
				eu:   edgeUnits[6], // udiv32_zero_intmin
			},
			{
				name: "sdiv64_div0_mut",
				old:  "b == u64(0) ? u64(0) | (a == min64 && b == neg1 ? min64 | u64_bits_i64(i64_bits_u64(a) / i64_bits_u64(b)))",
				mut:  "b == u64(0) ? u64(1) | (a == min64 && b == neg1 ? min64 | u64_bits_i64(i64_bits_u64(a) / i64_bits_u64(b)))",
				eu:   edgeUnits[8], // sdiv64_zero_intmin
			},
			{
				name: "sdiv64_intmin_neg1_mut",
				old:  "b == u64(0) ? u64(0) | (a == min64 && b == neg1 ? min64 | u64_bits_i64(i64_bits_u64(a) / i64_bits_u64(b)))",
				mut:  "b == u64(0) ? u64(0) | (a == min64 && b == neg1 ? u64(0) | u64_bits_i64(i64_bits_u64(a) / i64_bits_u64(b)))",
				eu:   edgeUnits[10], // sdiv64_intmin_neg1
			},
			{
				name: "sdiv32_div0_mut",
				old:  "b == u32(0) ? u32(0) | (a == min32 && b == neg1 ? min32 | u32_bits_i32(i32_bits_u32(a) / i32_bits_u32(b)))",
				mut:  "b == u32(0) ? u32(1) | (a == min32 && b == neg1 ? min32 | u32_bits_i32(i32_bits_u32(a) / i32_bits_u32(b)))",
				eu:   edgeUnits[16], // sdiv32_zero_intmin
			},
			{
				name: "sdiv32_intmin_neg1_mut",
				old:  "b == u32(0) ? u32(0) | (a == min32 && b == neg1 ? min32 | u32_bits_i32(i32_bits_u32(a) / i32_bits_u32(b)))",
				mut:  "b == u32(0) ? u32(0) | (a == min32 && b == neg1 ? u32(0) | u32_bits_i32(i32_bits_u32(a) / i32_bits_u32(b)))",
				eu:   edgeUnits[17], // sdiv32_intmin_neg1
			},
		}
		for _, nc := range negCases {
			mutSources := EmbeddedSources()
			mutSources["step.oak"] = strings.Replace(origStep, nc.old, nc.mut, 1)
			if mutSources["step.oak"] == origStep {
				t.Fatalf("negCase %s: pattern not found", nc.name)
			}
			mutSpec, err := ParseSpec(mutSources)
			if err != nil {
				t.Fatalf("ParseSpec(%s): %v", nc.name, err)
			}
			fn, _ := encodeAsmSnippet(t, nc.eu.asmUnit)
			fn.Callees = mutSpec.Funcs
			sig := parseOakFn(nc.eu.oakDecl)
			v := asm.Verify(fn, sig, sig.Body)
			if v.Kind != asm.VerdictMismatch {
				t.Errorf("production verifier negative mutation %s: got %s (%s), want VerdictMismatch", nc.name, v.Kind, v.Message)
			}
		}

		// Also directly invoke asm.Verify on BARE unguarded symbolic udiv/sdiv
		// against eval_{u,s}div{64,32} to verify the witness pass exercises BOTH
		// b == 0 and INT_MIN / -1 directly on unrestricted (a, b), and catches
		// mutations to either edge arm as VerdictMismatch!
		bareCases := []struct {
			fnName string
			asm    string
			old    string
			mut    string
		}{
			{
				"eval_udiv64",
				"eval_udiv64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  udiv x0, x0, x1\n  ret\n}\n",
				"pub eval_udiv64: (a: u64, b: u64): u64 = b == u64(0) ? u64(0) | a / b",
				"pub eval_udiv64: (a: u64, b: u64): u64 = b == u64(0) ? u64(1) | a / b",
			},
			{
				"eval_sdiv64",
				"eval_sdiv64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  sdiv x0, x0, x1\n  ret\n}\n",
				"b == u64(0) ? u64(0) | (a == min64 && b == neg1 ? min64 | u64_bits_i64(i64_bits_u64(a) / i64_bits_u64(b)))",
				"b == u64(0) ? u64(0) | (a == min64 && b == neg1 ? u64(0) | u64_bits_i64(i64_bits_u64(a) / i64_bits_u64(b)))",
			},
			{
				"eval_udiv32",
				"eval_udiv32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  udiv w0, w0, w1\n  ret\n}\n",
				"pub eval_udiv32: (a: u32, b: u32): u32 = b == u32(0) ? u32(0) | a / b",
				"pub eval_udiv32: (a: u32, b: u32): u32 = b == u32(0) ? u32(1) | a / b",
			},
			{
				"eval_sdiv32",
				"eval_sdiv32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  sdiv w0, w0, w1\n  ret\n}\n",
				"b == u32(0) ? u32(0) | (a == min32 && b == neg1 ? min32 | u32_bits_i32(i32_bits_u32(a) / i32_bits_u32(b)))",
				"b == u32(0) ? u32(0) | (a == min32 && b == neg1 ? u32(0) | u32_bits_i32(i32_bits_u32(a) / i32_bits_u32(b)))",
			},
		}
		for _, bc := range bareCases {
			fn, _ := encodeAsmSnippet(t, bc.asm)
			sig := spec.Funcs[bc.fnName]
			v := asm.Verify(fn, sig, sig.Body)
			if v.Kind != asm.VerdictProven && v.Kind != asm.VerdictWitnessed {
				t.Errorf("bare asm.Verify(%s): got %s (%s), want proven or witnessed", bc.fnName, v.Kind, v.Message)
			}
			// Mutated edge arm MUST produce VerdictMismatch on bare unrestricted asm.Verify!
			mutSources := EmbeddedSources()
			mutSources["step.oak"] = strings.Replace(mutSources["step.oak"], bc.old, bc.mut, 1)
			mutSpec, err := ParseSpec(mutSources)
			if err != nil {
				t.Fatalf("ParseSpec(%s): %v", bc.fnName, err)
			}
			vBad := asm.Verify(fn, sig, mutSpec.Funcs[bc.fnName].Body)
			if vBad.Kind != asm.VerdictMismatch {
				t.Errorf("bare asm.Verify(%s mutated): got %s (%s), want VerdictMismatch", bc.fnName, vBad.Kind, vBad.Message)
			}
		}

		t.Logf("E4a production asm.Verify direct unguarded UDIV/SDIV edge cases: %d/%d VerdictProven + 6/6 edge-case mutations rejected as VerdictMismatch + 4/4 bare unrestricted domain witness & mutation checks passed",
			len(edgeUnits), len(edgeUnits))
	})

	// ---- Subtest C: Universal oak prove theorems on encoded UDIV/SDIV step_word
	// (run in an isolated temp package so isa/arm64/*laws.oak theorem counts stay untouched!) ----
	t.Run("UniversalOakProveStepWordDivisionEdgeCases", func(t *testing.T) {
		isaDir, err := filepath.Abs(".")
		if err != nil {
			t.Fatal(err)
		}
		dir := t.TempDir()
		oakMod := fmt.Sprintf("module test.local/div_laws\noak 0.1.0\nrequire github.com/sckelemen/oak/isa/arm64 v0.1.0\nreplace github.com/sckelemen/oak/isa/arm64 => %s\n", isaDir)
		if err := os.WriteFile(filepath.Join(dir, "oak.mod"), []byte(oakMod), 0o644); err != nil {
			t.Fatal(err)
		}
		// Exact A64 encodings:
		//   udiv x0, x0, x1 = 0x9AC10800
		//   sdiv x0, x0, x1 = 0x9AC10C00
		//   udiv w0, w0, w1 = 0x1AC10800
		//   sdiv w0, w0, w1 = 0x1AC10C00
		wUdiv64 := assembleWord(t, "udiv x0, x0, x1", 0, nil)
		wSdiv64 := assembleWord(t, "sdiv x0, x0, x1", 0, nil)
		wUdiv32 := assembleWord(t, "udiv w0, w0, w1", 0, nil)
		wSdiv32 := assembleWord(t, "sdiv w0, w0, w1", 0, nil)

		src := fmt.Sprintf(`package main
isa := import("github.com/sckelemen/oak/isa/arm64")

div_udiv64_by_zero_universal: theorem (a: u64) {
  s0: isa.State = isa.write_x(isa.write_x(isa.zero_state(), u8(0), a), u8(1), u64(0))
  s1: isa.State = isa.step_word_or_keep(s0, u32(0x%08X))
  isa.eval_udiv64(a, u64(0)) == u64(0) && isa.read_x(s1, u8(0)) == u64(0) && s1.pc == u64(4)
}

div_sdiv64_by_zero_universal: theorem (a: u64) {
  s0: isa.State = isa.write_x(isa.write_x(isa.zero_state(), u8(0), a), u8(1), u64(0))
  s1: isa.State = isa.step_word_or_keep(s0, u32(0x%08X))
  isa.eval_sdiv64(a, u64(0)) == u64(0) && isa.read_x(s1, u8(0)) == u64(0) && s1.pc == u64(4)
}

div_udiv32_by_zero_universal: theorem (a: u64) {
  s0: isa.State = isa.write_x(isa.write_x(isa.zero_state(), u8(0), a), u8(1), u64(0xDEADBEEF00000000))
  s1: isa.State = isa.step_word_or_keep(s0, u32(0x%08X))
  isa.eval_udiv32(u32_trunc_u64(a), u32(0)) == u32(0) && isa.read_x(s1, u8(0)) == u64(0) && s1.pc == u64(4)
}

div_sdiv32_by_zero_universal: theorem (a: u64) {
  s0: isa.State = isa.write_x(isa.write_x(isa.zero_state(), u8(0), a), u8(1), u64(0xCAFEBABE00000000))
  s1: isa.State = isa.step_word_or_keep(s0, u32(0x%08X))
  isa.eval_sdiv32(u32_trunc_u64(a), u32(0)) == u32(0) && isa.read_x(s1, u8(0)) == u64(0) && s1.pc == u64(4)
}

div_sdiv64_intmin_neg1_exact: theorem (hi_pad: u64) {
  min64: u64 = u64(0x8000000000000000)
  neg1: u64 = u64(0xFFFFFFFFFFFFFFFF)
  s0: isa.State = isa.write_x(isa.write_x(isa.zero_state(), u8(0), min64), u8(1), neg1)
  s1: isa.State = isa.step_word_or_keep(s0, u32(0x%08X))
  hi_pad == hi_pad && isa.eval_sdiv64(min64, neg1) == min64 && isa.read_x(s1, u8(0)) == min64 && s1.pc == u64(4)
}

div_sdiv32_intmin_neg1_zero_extends: theorem (hi_a: u32, hi_b: u32) {
  x0: u64 = (u64(hi_a) << u64(32)) | u64(0x80000000)
  x1: u64 = (u64(hi_b) << u64(32)) | u64(0xFFFFFFFF)
  s0: isa.State = isa.write_x(isa.write_x(isa.zero_state(), u8(0), x0), u8(1), x1)
  s1: isa.State = isa.step_word_or_keep(s0, u32(0x%08X))
  isa.eval_sdiv32(u32(0x80000000), u32(0xFFFFFFFF)) == u32(0x80000000)
    && isa.read_x(s1, u8(0)) == u64(0x0000000080000000)
    && s1.pc == u64(4)
}

main: (): i32 = 0
`, wUdiv64, wSdiv64, wUdiv32, wSdiv32, wSdiv64, wSdiv32)

		if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
		model, err := compiler.New().
			WithPackageDir(dir).
			WithReplace("github.com/sckelemen/oak/isa/arm64", isaDir).
			WithSyntaxRewrite(prove.Obligations).
			Check().
			Get()
		if err != nil {
			t.Fatalf("div_laws package check failed: %v", err)
		}
		results, err := prove.Theorems(model, 0)
		if err != nil {
			t.Fatalf("prove.Theorems failed: %v", err)
		}
		decided := 0
		for _, r := range results {
			if !strings.HasPrefix(r.Name, "div_") {
				continue
			}
			if r.Status != prove.Decided {
				t.Errorf("theorem %s: status=%s (%s), want decided", r.Name, r.Status, r.Detail)
			} else {
				decided++
			}
		}
		if decided != 6 {
			t.Fatalf("expected 6 universal division edge-case theorems decided, got %d", decided)
		}
		t.Logf("oak prove universal step_word division edge-case laws: 6/6 decided (all 2^64 / 2^32 dividends at divisor=0 + INT_MIN/-1 with arbitrary upper-32 bits)")
	})
}

// Keep ast import referenced cleanly if needed by tests.
var _ *ast.FunctionStatement
