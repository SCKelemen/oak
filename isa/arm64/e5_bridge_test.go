package arm64

import (
	"encoding/binary"
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/asm/census"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/target"
)

// E4b/E5 Production Encoded-Bytes Verifier & Decoder-Driven Bridge Tests:
//
// Exercises the reusable production `isa/arm64` API (`Model`, `ParseSpec`,
// `DecodeWord`, `EncodeInsn`, `ExtractSemantics`, `VerifyEncodedWords`,
// `VerifyEncodedWordsWith`) across:
//   1. Bit-for-bit agreement between Go `DecodeWord`/`EncodeInsn` and Oak's
//      compiled `decode.oak`/`encode.oak` across all 43 classes + census + PRNG.
//   2. Single-instruction & multi-instruction E5 bridge against `asm.Verify`
//      (including UDIV/SDIV at b == 0 and INT_MIN / -1, #1317).
//   3. Single-source AST mutation refutation (`VerdictMismatch`).
//   4. Real Oak compiler native-lowered machine words from `stdlib/bits`,
//      `stdlib/endian` helpers, and scalar/branchless/FP functions + exhaustive
//      single-bit flip rejection!

func parseE5OakSig(t *testing.T, decl string) *ast.FunctionStatement {
	t.Helper()
	tree, err := compiler.New().WithSource("sig.oak", decl+" = 0\n").Parse().Get()
	if err != nil {
		t.Fatalf("parse signature %q: %v", decl, err)
	}
	fn, ok := tree.Root.Statements[0].(*ast.FunctionStatement)
	if !ok {
		t.Fatalf("expected FunctionStatement for %q, got %T", decl, tree.Root.Statements[0])
	}
	return fn
}

func e5ExtractAndVerify(t *testing.T, spec *Spec, sigDecl, asmUnit string) asm.Verdict {
	t.Helper()
	unit, errs := asm.ParseUnit("e5_proto.arm64.oakasm", asmUnit)
	if len(errs) != 0 {
		t.Fatalf("ParseUnit(%q): %v", sigDecl, errs)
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
	sig := parseE5OakSig(t, sigDecl)
	bindings := make([]RegisterBinding, len(fn.Bindings))
	for i, b := range fn.Bindings {
		bindings[i] = RegisterBinding{Param: b.Param, Class: b.Register.Class, Num: b.Register.Num}
	}
	extractedBody, err := ExtractSemantics(spec, words, sig, bindings...)
	if err != nil {
		t.Fatalf("ExtractSemantics(%s): %v", fn.Name, err)
	}
	return asm.Verify(fn, sig, extractedBody)
}

// ---- 1. DecodeWord / EncodeInsn agreement with compiled Oak decode.oak ------

func TestDecodeWordMatchesCompiledOakDecoder(t *testing.T) {
	var allWords []uint32

	// 1. All 365+ encodeTestCases across all 43 classes
	for _, tc := range encodeTestCases() {
		allWords = append(allWords, assembleWord(t, tc.asmLine, tc.pc, tc.labels))
	}
	// 2. All darwin/arm64 + linux/arm64 census forms
	labels := map[string]int64{"L": 16}
	for _, fname := range []string{"darwin-arm64.txt", "linux-arm64.txt"} {
		path := filepath.Join("..", "..", "asm", "census", fname)
		raw, err := os.ReadFile(path)
		if err != nil {
			t.Fatalf("read %s: %v", path, err)
		}
		lines, err := census.Parse(path, raw)
		if err != nil {
			t.Fatalf("parse %s: %v", path, err)
		}
		for _, l := range lines {
			for _, al := range instantiateCensusForm(l.Form) {
				allWords = append(allWords, assembleWord(t, al, 0, labels))
			}
		}
	}
	// 3. Deterministic PRNG words (mostly Unknown, plus occasional valid hits)
	// plus explicit edge words (0, 0xFFFFFFFF, RET, NOP, UDIV/SDIV).
	allWords = append(allWords, 0x00000000, 0xFFFFFFFF, 0xD65F03C0, 0xD503201F, 0x9AC10800, 0x9AC10C00, 0x1AC10800, 0x1AC10C00)
	s := uint64(0x517CC1B727220A95)
	for i := 0; i < 256; i++ {
		s = s*6364136223846793005 + 1442695040888963407
		allWords = append(allWords, uint32(s>>32))
	}

	// Query compiled Oak decode.oak + encode.oak for (ok, reencoded_word).
	var src strings.Builder
	src.WriteString(`package main
isa := import("github.com/sckelemen/oak/isa/arm64")

putchar: (ch: c.Int): c.Int = c.extern("putchar")

put_hex4: (n: u32): () {
  ch: u32 = n < u32(10) ? (u32(48) + n) | (u32(87) + n)
  _ = putchar(c.Int(i32_bits_u32(ch)))
}

put_hex32: (w: u32): () {
  put_hex4((w >> u32(28)) & u32(15))
  put_hex4((w >> u32(24)) & u32(15))
  put_hex4((w >> u32(20)) & u32(15))
  put_hex4((w >> u32(16)) & u32(15))
  put_hex4((w >> u32(12)) & u32(15))
  put_hex4((w >> u32(8)) & u32(15))
  put_hex4((w >> u32(4)) & u32(15))
  put_hex4(w & u32(15))
}

probe: (w: u32): () {
  isa.decode(w) ?
  | .Ok(ins) => {
      _ = putchar(c.Int(49))
      _ = putchar(c.Int(32))
      put_hex32(isa.encode(ins))
      _ = putchar(c.Int(10))
    }
  | .Unknown => {
      _ = putchar(c.Int(48))
      _ = putchar(c.Int(32))
      put_hex32(u32(0))
      _ = putchar(c.Int(10))
    }
}

main: (): i32 {
`)
	for _, w := range allWords {
		fmt.Fprintf(&src, "  probe(u32(0x%08X))\n", w)
	}
	src.WriteString("  0\n}\n")

	out := runOakWithISA(t, src.String())
	lines := strings.Split(strings.TrimSpace(out), "\n")
	if len(lines) != len(allWords) {
		t.Fatalf("got %d lines from Oak decoder, want %d", len(lines), len(allWords))
	}

	decodedCount, unknownCount := 0, 0
	for i, line := range lines {
		parts := strings.Fields(line)
		if len(parts) != 2 {
			t.Fatalf("line %d malformed: %q", i, line)
		}
		oakOK := parts[0] == "1"
		oakEnc64, err := strconv.ParseUint(parts[1], 16, 32)
		if err != nil {
			t.Fatalf("line %d parse hex %q: %v", i, parts[1], err)
		}
		oakEnc := uint32(oakEnc64)

		goDec, goOK := DecodeWord(allWords[i])
		if goOK != oakOK {
			t.Fatalf("word[%d]=%#08x: Go DecodeWord ok=%v (%s), Oak decode.oak ok=%v",
				i, allWords[i], goOK, goDec.Class, oakOK)
		}
		if goOK {
			decodedCount++
			goEnc, encOK := EncodeInsn(goDec)
			if !encOK || goEnc != oakEnc || goEnc != allWords[i] {
				t.Fatalf("word[%d]=%#08x (%s): Go EncodeInsn=%#08x (ok=%v), Oak encode=%#08x",
					i, allWords[i], goDec.Class, goEnc, encOK, oakEnc)
			}
		} else {
			unknownCount++
		}
	}
	t.Logf("DecodeWord/EncodeInsn matches compiled Oak decode.oak/encode.oak 100%% on %d words (%d decoded across all 43 classes + census, %d unknown)",
		len(allWords), decodedCount, unknownCount)
}

// ---- 2. E5 Decoder-Driven Single-Instruction Bridge (+ UDIV/SDIV #1317) -----

func TestE5DecoderDrivenSingleInstructionBridge(t *testing.T) {
	spec, err := Model()
	if err != nil {
		t.Fatalf("Model(): %v", err)
	}
	cases := []struct {
		name string
		sig  string
		asm  string
	}{
		// 64-bit integer arithmetic, bitwise, shift, multiply, bit-manip, extend, move-wide, extract
		{"add64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  add x0, x0, x1\n  ret\n}\n"},
		{"sub64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  sub x0, x0, x1\n  ret\n}\n"},
		{"add64_lsl3", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  add x0, x0, x1, lsl #3\n  ret\n}\n"},
		{"add64_ext_uxtw2", "f: (a: u64, b: u32): u64", "f: (a: u64, b: u32) -> u64 = {\n  bind x0 = a\n  bind w1 = b\n  add x0, x0, w1, uxtw #2\n  ret\n}\n"},
		{"addi64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  add x0, x0, #42\n  ret\n}\n"},
		{"subi64_sh12", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  sub x0, x0, #3, lsl #12\n  ret\n}\n"},
		{"and64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  and x0, x0, x1\n  ret\n}\n"},
		{"bic64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  bic x0, x0, x1\n  ret\n}\n"},
		{"orr64_ror9", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  orr x0, x0, x1, ror #9\n  ret\n}\n"},
		{"orn64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  orn x0, x0, x1\n  ret\n}\n"},
		{"eor64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  eor x0, x0, x1\n  ret\n}\n"},
		{"eon64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  eon x0, x0, x1\n  ret\n}\n"},
		{"andi64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  and x0, x0, #0x5555555555555555\n  ret\n}\n"},
		{"orri64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  orr x0, x0, #255\n  ret\n}\n"},
		{"eori64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  eor x0, x0, #15\n  ret\n}\n"},
		{"movz64", "f: (): u64", "f: () -> u64 = {\n  movz x0, #0x1234, lsl #16\n  ret\n}\n"},
		{"movn64", "f: (): u64", "f: () -> u64 = {\n  movn x0, #0x00ff, lsl #32\n  ret\n}\n"},
		{"movk64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  movk x0, #0xabcd, lsl #16\n  ret\n}\n"},
		{"lsl_imm64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  lsl x0, x0, #13\n  ret\n}\n"},
		{"lsr_imm64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  lsr x0, x0, #13\n  ret\n}\n"},
		{"asr_imm64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  asr x0, x0, #13\n  ret\n}\n"},
		{"ror_imm64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  ror x0, x0, #17\n  ret\n}\n"},
		{"extr64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  extr x0, x0, x1, #19\n  ret\n}\n"},
		{"sxtb64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  sxtb x0, w0\n  ret\n}\n"},
		{"sxtw64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  sxtw x0, w0\n  ret\n}\n"},
		{"lslv64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  lsl x0, x0, x1\n  ret\n}\n"},
		{"lsrv64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  lsr x0, x0, x1\n  ret\n}\n"},
		{"asrv64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  asr x0, x0, x1\n  ret\n}\n"},
		{"rorv64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  ror x0, x0, x1\n  ret\n}\n"},
		// Division edge cases directly via E5 decoded-word AST extraction (#1317!)
		{"udiv64_div0", "f: (): u64", "f: () -> u64 = {\n  clobber x1\n  mov x0, #-9223372036854775808\n  mov x1, #0\n  udiv x0, x0, x1\n  ret\n}\n"},
		{"sdiv64_div0", "f: (): u64", "f: () -> u64 = {\n  clobber x1\n  mov x0, #-9223372036854775808\n  mov x1, #0\n  sdiv x0, x0, x1\n  ret\n}\n"},
		{"sdiv64_intmin_neg1", "f: (): u64", "f: () -> u64 = {\n  clobber x1\n  mov x0, #-9223372036854775808\n  mov x1, #-1\n  sdiv x0, x0, x1\n  ret\n}\n"},
		{"udiv32_div0", "f: (): u32", "f: () -> u32 = {\n  clobber x1\n  mov w0, #0x80000000\n  mov w1, #0\n  udiv w0, w0, w1\n  ret\n}\n"},
		{"sdiv32_div0", "f: (): u32", "f: () -> u32 = {\n  clobber x1\n  mov w0, #0x80000000\n  mov w1, #0\n  sdiv w0, w0, w1\n  ret\n}\n"},
		{"sdiv32_intmin_neg1", "f: (): u32", "f: () -> u32 = {\n  clobber x1\n  mov w0, #0x80000000\n  mov w1, #0xFFFFFFFF\n  sdiv w0, w0, w1\n  ret\n}\n"},
		{"rbit64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  rbit x0, x0\n  ret\n}\n"},
		{"rev64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  rev x0, x0\n  ret\n}\n"},
		{"rev32_64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  rev32 x0, x0\n  ret\n}\n"},
		{"rev16_64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  rev16 x0, x0\n  ret\n}\n"},
		{"clz64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  clz x0, x0\n  ret\n}\n"},
		{"cls64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  cls x0, x0\n  ret\n}\n"},
		{"mul64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  mul x0, x0, x1\n  ret\n}\n"},
		{"madd64", "f: (a: u64, b: u64, c: u64): u64", "f: (a: u64, b: u64, c: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  bind x2 = c\n  madd x0, x0, x1, x2\n  ret\n}\n"},
		{"msub64", "f: (a: u64, b: u64, c: u64): u64", "f: (a: u64, b: u64, c: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  bind x2 = c\n  msub x0, x0, x1, x2\n  ret\n}\n"},
		{"umaddl", "f: (a: u32, b: u32, c: u64): u64", "f: (a: u32, b: u32, c: u64) -> u64 = {\n  bind w0 = a\n  bind w1 = b\n  bind x2 = c\n  umaddl x0, w0, w1, x2\n  ret\n}\n"},
		{"smaddl", "f: (a: u32, b: u32, c: u64): u64", "f: (a: u32, b: u32, c: u64) -> u64 = {\n  bind w0 = a\n  bind w1 = b\n  bind x2 = c\n  smaddl x0, w0, w1, x2\n  ret\n}\n"},
		{"umulh", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  umulh x0, x0, x1\n  ret\n}\n"},
		// 32-bit integer arithmetic, bitwise, shift, bit-manip, extend
		{"add32", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  add w0, w0, w1\n  ret\n}\n"},
		{"sub32", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  sub w0, w0, w1\n  ret\n}\n"},
		{"eor32", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  eor w0, w0, w1\n  ret\n}\n"},
		{"rorv32", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  ror w0, w0, w1\n  ret\n}\n"},
		{"rbit32", "f: (a: u32): u32", "f: (a: u32) -> u32 = {\n  bind w0 = a\n  rbit w0, w0\n  ret\n}\n"},
		{"rev32", "f: (a: u32): u32", "f: (a: u32) -> u32 = {\n  bind w0 = a\n  rev w0, w0\n  ret\n}\n"},
		{"clz32", "f: (a: u32): u32", "f: (a: u32) -> u32 = {\n  bind w0 = a\n  clz w0, w0\n  ret\n}\n"},
		{"uxtb32", "f: (a: u32): u32", "f: (a: u32) -> u32 = {\n  bind w0 = a\n  uxtb w0, w0\n  ret\n}\n"},
		// Conditional select & conditional compare
		{"cmp_csel_hi64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  cmp x0, x1\n  csel x0, x0, x1, hi\n  ret\n}\n"},
		{"cmp_csneg_lt64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  cmp x0, #0\n  cneg x0, x0, lt\n  ret\n}\n"},
		{"cmp_csinc_eq32", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  cmp w0, w1\n  csinc w0, w0, w1, eq\n  ret\n}\n"},
		{"cmp_csinv_ge64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  cmp x0, x1\n  csinv x0, x0, x1, ge\n  ret\n}\n"},
		{"cmp_ccmp_cset64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  cmp x0, #7\n  ccmp x1, #9, #4, eq\n  cset x0, ne\n  ret\n}\n"},
		// Scalar FP & conversions (extracted directly from fp_neon.oak!)
		{"fabs64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fabs d0, d0\n  fmov x0, d0\n  ret\n}\n"},
		{"fneg32", "f: (a: u32): u32", "f: (a: u32) -> u32 = {\n  bind w0 = a\n  clobber v0\n  fmov s0, w0\n  fneg s0, s0\n  fmov w0, s0\n  ret\n}\n"},
		{"fadd64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber v0, v1\n  fmov d0, x0\n  fmov d1, x1\n  fadd d0, d0, d1\n  fmov x0, d0\n  ret\n}\n"},
		{"fsub32", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  clobber v0, v1\n  fmov s0, w0\n  fmov s1, w1\n  fsub s0, s0, s1\n  fmov w0, s0\n  ret\n}\n"},
		{"fmul64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber v0, v1\n  fmov d0, x0\n  fmov d1, x1\n  fmul d0, d0, d1\n  fmov x0, d0\n  ret\n}\n"},
		{"fdiv64", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber v0, v1\n  fmov d0, x0\n  fmov d1, x1\n  fdiv d0, d0, d1\n  fmov x0, d0\n  ret\n}\n"},
		{"fsqrt64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fsqrt d0, d0\n  fmov x0, d0\n  ret\n}\n"},
		{"fcvt_d_s", "f: (a: u32): u64", "f: (a: u32) -> u64 = {\n  bind w0 = a\n  clobber v0\n  fmov s0, w0\n  fcvt d0, s0\n  fmov x0, d0\n  ret\n}\n"},
		{"fcvt_s_d", "f: (a: u64): u32", "f: (a: u64) -> u32 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fcvt s0, d0\n  fmov w0, s0\n  ret\n}\n"},
		{"ucvtf_d_x", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber v0\n  ucvtf d0, x0\n  fmov x0, d0\n  ret\n}\n"},
		{"fcvtzs_w_d", "f: (a: u64): u32", "f: (a: u64) -> u32 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fcvtzs w0, d0\n  ret\n}\n"},
		{"fcvtzu_x_d", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fcvtzu x0, d0\n  ret\n}\n"},
		// NEON popcount pipeline (fmov + cnt + addv + umov -> eval_cnt64/eval_cnt32 AST!)
		{"neon_cnt64", "f: (a: u64): u64", "f: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  cnt v0.8b, v0.8b\n  addv b0, v0.8b\n  umov w0, v0.b[0]\n  ret\n}\n"},
		{"neon_cnt32", "f: (a: u32): u32", "f: (a: u32) -> u32 = {\n  bind w0 = a\n  clobber v0\n  fmov s0, w0\n  cnt v0.8b, v0.8b\n  addv b0, v0.8b\n  umov w0, v0.b[0]\n  ret\n}\n"},
		// NEON vector arithmetic, bitwise, compare, min, saturating sub, shift, dup, movi, addp, umov!
		{"neon_dup_add_addp2d", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber v0, v1\n  dup v0.2d, x0\n  dup v1.2d, x1\n  add v0.2d, v0.2d, v1.2d\n  addp d0, v0.2d\n  fmov x0, d0\n  ret\n}\n"},
		{"neon_vec_and_umov", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  clobber v0, v1\n  dup v0.16b, w0\n  dup v1.16b, w1\n  and v0.16b, v0.16b, v1.16b\n  umov w0, v0.b[3]\n  ret\n}\n"},
		{"neon_vec_orr_umov", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  clobber v0, v1\n  dup v0.16b, w0\n  dup v1.16b, w1\n  orr v0.16b, v0.16b, v1.16b\n  umov w0, v0.b[9]\n  ret\n}\n"},
		{"neon_vec_eor_movi", "f: (a: u32): u32", "f: (a: u32) -> u32 = {\n  bind w0 = a\n  clobber v0, v1\n  dup v0.16b, w0\n  movi v1.16b, #0x5a\n  eor v0.16b, v0.16b, v1.16b\n  umov w0, v0.b[15]\n  ret\n}\n"},
		{"neon_vec_cmeq16b", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  clobber v0, v1\n  dup v0.16b, w0\n  dup v1.16b, w1\n  cmeq v0.16b, v0.16b, v1.16b\n  umov w0, v0.b[0]\n  ret\n}\n"},
		{"neon_vec_umin16b", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  clobber v0, v1\n  dup v0.16b, w0\n  dup v1.16b, w1\n  umin v0.16b, v0.16b, v1.16b\n  umov w0, v0.b[5]\n  ret\n}\n"},
		{"neon_vec_uqsub16b", "f: (a: u32, b: u32): u32", "f: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  clobber v0, v1\n  dup v0.16b, w0\n  dup v1.16b, w1\n  uqsub v0.16b, v0.16b, v1.16b\n  umov w0, v0.b[12]\n  ret\n}\n"},
		{"neon_vec_ushr16b", "f: (a: u32): u32", "f: (a: u32) -> u32 = {\n  bind w0 = a\n  clobber v0\n  dup v0.16b, w0\n  ushr v0.16b, v0.16b, #3\n  umov w0, v0.b[7]\n  ret\n}\n"},
		{"neon_vec_sshr16b", "f: (a: u32): u32", "f: (a: u32) -> u32 = {\n  bind w0 = a\n  clobber v0\n  dup v0.16b, w0\n  sshr v0.16b, v0.16b, #2\n  umov w0, v0.b[11]\n  ret\n}\n"},
		{"neon_vec_umov_d1", "f: (a: u64, b: u64): u64", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber v0, v1\n  dup v0.2d, x0\n  dup v1.2d, x1\n  add v0.2d, v0.2d, v1.2d\n  umov x0, v0.d[1]\n  ret\n}\n"},
	}

	for _, tc := range cases {
		v := e5ExtractAndVerify(t, spec, tc.sig, tc.asm)
		if v.Kind != asm.VerdictProven {
			t.Errorf("E5 single-instruction %s: verdict=%s (%s), want proven", tc.name, v.Kind, v.Message)
		}
	}
	t.Logf("E5 decoder-driven AST extractor: %d/%d modeled integer/div/conditional/FP/NEON instructions VerdictProven directly from isa/arm64 Oak AST",
		len(cases), len(cases))
}

func TestE5DecoderDrivenMultiInstructionComposition(t *testing.T) {
	spec, err := Model()
	if err != nil {
		t.Fatalf("Model(): %v", err)
	}
	cases := []struct {
		name string
		sig  string
		asm  string
	}{
		{
			name: "mix4_u64",
			sig:  "f: (a: u64, b: u64): u64",
			asm:  "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber x2, x3\n  add x2, x0, x1\n  sub x3, x0, x1\n  eor x0, x2, x3, lsr #3\n  add x0, x0, #7\n  ret\n}\n",
		},
		{
			name: "clamp_u32",
			sig:  "f: (v: u32, lo: u32, hi: u32): u32",
			asm:  "f: (v: u32, lo: u32, hi: u32) -> u32 = {\n  bind w0 = v\n  bind w1 = lo\n  bind w2 = hi\n  cmp w0, w1\n  csel w0, w1, w0, lo\n  cmp w0, w2\n  csel w0, w2, w0, hi\n  ret\n}\n",
		},
		{
			name: "popcount_step_and_rot",
			sig:  "f: (x: u32, k: u32): u32",
			asm:  "f: (x: u32, k: u32) -> u32 = {\n  bind w0 = x\n  bind w1 = k\n  clobber w2\n  lsr w2, w0, #1\n  and w2, w2, #0x55555555\n  sub w0, w0, w2\n  ror w0, w0, w1\n  ret\n}\n",
		},
		{
			name: "fp_affine_sqrt_f64",
			sig:  "f: (a: u64, b: u64, c: u64): u64",
			asm:  "f: (a: u64, b: u64, c: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  bind x2 = c\n  clobber v0, v1, v2\n  fmov d0, x0\n  fmov d1, x1\n  fmov d2, x2\n  fmul d0, d0, d1\n  fadd d0, d0, d2\n  fabs d0, d0\n  fsqrt d0, d0\n  fmov x0, d0\n  ret\n}\n",
		},
		{
			name: "fp_roundtrip_convert",
			sig:  "f: (x: u64): u32",
			asm:  "f: (x: u64) -> u32 = {\n  bind x0 = x\n  clobber v0\n  ucvtf d0, x0\n  fneg d0, d0\n  fcvt s0, d0\n  fcvtzs w0, s0\n  ret\n}\n",
		},
		{
			name: "div_edge_pair_sdiv64_udiv64",
			sig:  "f: (): u64",
			asm:  "f: () -> u64 = {\n  clobber x1, x2, x3\n  mov x0, #-9223372036854775808\n  mov x1, #-1\n  sdiv x2, x0, x1\n  mov x3, #0\n  udiv x0, x2, x3\n  add x0, x0, x2\n  ret\n}\n",
		},
	}

	for _, tc := range cases {
		v := e5ExtractAndVerify(t, spec, tc.sig, tc.asm)
		if v.Kind != asm.VerdictProven {
			t.Errorf("E5 composition %s: verdict=%s (%s), want proven", tc.name, v.Kind, v.Message)
		}
	}
	t.Logf("E5 multi-instruction composition: %d/%d multi-instruction integer/branchless/FP/div functions VerdictProven via decoded-word AST extraction",
		len(cases), len(cases))
}

func TestE5NegativeSingleSourceMutation(t *testing.T) {
	origSources := EmbeddedSources()

	mutations := []struct {
		name string
		file string
		old  string
		mut  string
		sig  string
		asm  string
	}{
		{
			name: "step_eval_add64_op_flip",
			file: "step.oak",
			old:  "pub eval_add64: (a: u64, b: u64): u64 = a + b",
			mut:  "pub eval_add64: (a: u64, b: u64): u64 = a - b",
			sig:  "f: (a: u64, b: u64): u64",
			asm:  "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  add x0, x0, x1\n  ret\n}\n",
		},
		{
			name: "step_eval_eor64_op_flip",
			file: "step.oak",
			old:  "pub eval_eor64: (a: u64, b: u64): u64 = a ^ b",
			mut:  "pub eval_eor64: (a: u64, b: u64): u64 = a | b",
			sig:  "f: (a: u64, b: u64): u64",
			asm:  "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  eor x0, x0, x1\n  ret\n}\n",
		},
		{
			name: "step_eval_udiv64_div0_wrong",
			file: "step.oak",
			old:  "pub eval_udiv64: (a: u64, b: u64): u64 = b == u64(0) ? u64(0) | a / b",
			mut:  "pub eval_udiv64: (a: u64, b: u64): u64 = b == u64(0) ? u64(1) | a / b",
			sig:  "f: (): u64",
			asm:  "f: () -> u64 = {\n  clobber x1\n  mov x0, #-9223372036854775808\n  mov x1, #0\n  udiv x0, x0, x1\n  ret\n}\n",
		},
		{
			name: "step_eval_sdiv64_intmin_neg1_wrong",
			file: "step.oak",
			old:  "b == u64(0) ? u64(0) | (a == min64 && b == neg1 ? min64 | u64_bits_i64(i64_bits_u64(a) / i64_bits_u64(b)))",
			mut:  "b == u64(0) ? u64(0) | (a == min64 && b == neg1 ? u64(0) | u64_bits_i64(i64_bits_u64(a) / i64_bits_u64(b)))",
			sig:  "f: (): u64",
			asm:  "f: () -> u64 = {\n  clobber x1\n  mov x0, #-9223372036854775808\n  mov x1, #-1\n  sdiv x0, x0, x1\n  ret\n}\n",
		},
		{
			name: "step_eval_sdiv32_intmin_neg1_wrong",
			file: "step.oak",
			old:  "b == u32(0) ? u32(0) | (a == min32 && b == neg1 ? min32 | u32_bits_i32(i32_bits_u32(a) / i32_bits_u32(b)))",
			mut:  "b == u32(0) ? u32(0) | (a == min32 && b == neg1 ? u32(0) | u32_bits_i32(i32_bits_u32(a) / i32_bits_u32(b)))",
			sig:  "f: (): u32",
			asm:  "f: () -> u32 = {\n  clobber x1\n  mov w0, #0x80000000\n  mov w1, #0xFFFFFFFF\n  sdiv w0, w0, w1\n  ret\n}\n",
		},
		{
			name: "fp_eval_fabs64_mask_flip",
			file: "fp_neon.oak",
			old:  "pub eval_fabs64: (a: u64): u64 = a & u64(0x7FFFFFFFFFFFFFFF)",
			mut:  "pub eval_fabs64: (a: u64): u64 = a & u64(0x3FFFFFFFFFFFFFFF)",
			sig:  "f: (a: u64): u64",
			asm:  "f: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fabs d0, d0\n  fmov x0, d0\n  ret\n}\n",
		},
		{
			name: "fp_eval_fadd64_op_flip",
			file: "fp_neon.oak",
			old:  "pub eval_fadd64: (a: u64, b: u64): u64 = u64_bits_f64(f64_bits_u64(a) + f64_bits_u64(b))",
			mut:  "pub eval_fadd64: (a: u64, b: u64): u64 = u64_bits_f64(f64_bits_u64(a) - f64_bits_u64(b))",
			sig:  "f: (a: u64, b: u64): u64",
			asm:  "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber v0, v1\n  fmov d0, x0\n  fmov d1, x1\n  fadd d0, d0, d1\n  fmov x0, d0\n  ret\n}\n",
		},
		{
			name: "neon_eval_addp2d_op_flip",
			file: "fp_neon.oak",
			old:  "pub eval_vec_addp2d: (a: Vec128): u64 = a.lo + a.hi",
			mut:  "pub eval_vec_addp2d: (a: Vec128): u64 = a.lo - a.hi",
			sig:  "f: (a: u64, b: u64): u64",
			asm:  "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber v0, v1\n  dup v0.2d, x0\n  dup v1.2d, x1\n  add v0.2d, v0.2d, v1.2d\n  addp d0, v0.2d\n  fmov x0, d0\n  ret\n}\n",
		},
	}

	for _, m := range mutations {
		orig := origSources[m.file]
		if !strings.Contains(orig, m.old) {
			t.Fatalf("mutation %s: could not locate %q in %s", m.name, m.old, m.file)
		}
		mutSources := EmbeddedSources()
		mutSources[m.file] = strings.Replace(orig, m.old, m.mut, 1)
		mutSpec, err := ParseSpec(mutSources)
		if err != nil {
			t.Fatalf("ParseSpec(%s): %v", m.name, err)
		}
		v := e5ExtractAndVerify(t, mutSpec, m.sig, m.asm)
		if v.Kind != asm.VerdictMismatch {
			t.Errorf("E5 negative mutation %s: got verdict=%s (%s), want VerdictMismatch", m.name, v.Kind, v.Message)
		}
	}
	t.Logf("E5 negative single-source mutations: %d/%d mutations to step.oak/fp_neon.oak rejected as VerdictMismatch",
		len(mutations), len(mutations))
}

// ---- 3. Production VerifyEncodedWords on REAL compiler native-lowered machine
// ---- words from stdlib/bits, stdlib/endian helpers, scalar/branchless/FP,
// ---- PLUS exhaustive single-bit flip rejection! -----------------------------

func TestVerifyEncodedWordsRealStdlibAndBitFlips(t *testing.T) {
	spec, err := Model()
	if err != nil {
		t.Fatalf("Model(): %v", err)
	}

	// Build a real Oak program using stdlib/bits, stdlib/endian helpers,
	// and scalar/branchless/FP functions, and lower it with Oak's real native
	// darwin/arm64 compiler backend!
	dir := t.TempDir()
	oakMod := "module test.local/verify_bytes_stdlib\noak 0.1.0\n"
	mainSrc := `package main
import("bits")
import("endian")

// Pure scalar endian byte-pack / unpack / byte-swap helpers
pub endian_pack_u16_le: (b0: u8, b1: u8): u16 = u16(b0) | (u16(b1) << u16(8))
pub endian_pack_u16_be: (b0: u8, b1: u8): u16 = (u16(b0) << u16(8)) | u16(b1)
pub endian_pack_u32_le: (b0: u8, b1: u8, b2: u8, b3: u8): u32 =
  u32(b0) | (u32(b1) << u32(8)) | (u32(b2) << u32(16)) | (u32(b3) << u32(24))
pub endian_pack_u32_be: (b0: u8, b1: u8, b2: u8, b3: u8): u32 =
  (u32(b0) << u32(24)) | (u32(b1) << u32(16)) | (u32(b2) << u32(8)) | u32(b3)
pub endian_swap_u16: (x: u16): u16 = bits.reverse_bytes_u16(x)
pub endian_swap_u32: (x: u32): u32 = bits.reverse_bytes_u32(x)
pub endian_swap_u64: (x: u64): u64 = bits.reverse_bytes_u64(x)

// Scalar, branchless, and IEEE-754 floating-point functions
pub scalar_mix_u64: (a: u64, b: u64): u64 = ((a + b) ^ ((a - b) >> u64(3))) + u64(7)
pub branchless_max_u64: (a: u64, b: u64): u64 = a > b ? a | b
pub branchless_clamp_u32: (v: u32, lo: u32, hi: u32): u32 = v < lo ? lo | (v > hi ? hi | v)
pub branchless_abs_i64: (x: i64): i64 = x < i64(0) ? (i64(0) - x) | x
pub fp_add_f64: (a: f64, b: f64): f64 = a + b
pub fp_sub_f32: (a: f32, b: f32): f32 = a - b
pub fp_mul_f64: (a: f64, b: f64): f64 = a * b
pub fp_div_f64: (a: f64, b: f64): f64 = a / b
pub fp_sqrt_f64: (a: f64): f64 = sqrt(a)
pub fp_neg_mul_f64: (a: f64, b: f64): f64 = -(a * b)
pub fp_widen_f32: (a: f32): f64 = f64(a)

main: (): i32 {
  // Reach every stdlib/bits & endian function so the native backend lowers all of them!
  b1: u32 = bits.count_ones_u8(u8(0x55)) + bits.count_ones_u16(u16(0x55AA))
    + bits.count_ones_u32(u32(0x12345678)) + bits.count_ones_u64(u64(0x123456789ABCDEF0))
  b2: u32 = bits.leading_zeros_u8(u8(5)) + bits.leading_zeros_u16(u16(5))
    + bits.leading_zeros_u32(u32(5)) + bits.leading_zeros_u64(u64(5))
  b3: u32 = bits.trailing_zeros_u8(u8(8)) + bits.trailing_zeros_u16(u16(8))
    + bits.trailing_zeros_u32(u32(8)) + bits.trailing_zeros_u64(u64(8))
  b4: u32 = bits.bit_len_u8(u8(9)) + bits.bit_len_u16(u16(9))
    + bits.bit_len_u32(u32(9)) + bits.bit_len_u64(u64(9))
  r1: u32 = u32(bits.reverse_bits_u8(u8(0xA5))) + u32(bits.reverse_bits_u16(u16(0x1234)))
    + bits.reverse_bits_u32(u32(0x12345678)) + u32_trunc_u64(bits.reverse_bits_u64(u64(0x123456789ABCDEF0)))
  r2: u32 = u32(bits.reverse_bytes_u16(u16(0x1234))) + bits.reverse_bytes_u32(u32(0x12345678))
    + u32_trunc_u64(bits.reverse_bytes_u64(u64(0x123456789ABCDEF0)))
  r3: u32 = u32(bits.rotate_left_u8(u8(0x81), u32(1))) + u32(bits.rotate_right_u8(u8(0x81), u32(1)))
    + u32(bits.rotate_left_u16(u16(0x8001), u32(3))) + u32(bits.rotate_right_u16(u16(0x8001), u32(3)))
    + bits.rotate_left_u32(u32(0x80000001), u32(5)) + bits.rotate_right_u32(u32(0x80000001), u32(5))
    + u32_trunc_u64(bits.rotate_left_u64(u64(1), u32(7))) + u32_trunc_u64(bits.rotate_right_u64(u64(1), u32(7)))
  p: Bool = bits.is_power_of_two_u8(u8(8)) && bits.is_power_of_two_u16(u16(16))
    && bits.is_power_of_two_u32(u32(32)) && bits.is_power_of_two_u64(u64(64))
  e1: u32 = u32(endian_pack_u16_le(u8(1), u8(2))) + u32(endian_pack_u16_be(u8(1), u8(2)))
    + endian_pack_u32_le(u8(1), u8(2), u8(3), u8(4)) + endian_pack_u32_be(u8(1), u8(2), u8(3), u8(4))
    + u32(endian_swap_u16(u16(0x1234))) + endian_swap_u32(u32(0x12345678)) + u32_trunc_u64(endian_swap_u64(u64(1)))
  buf: [4]u8
  _ = endian.write_u32_be(span(&buf), u32(0), e1)
  _ = endian.read_u32_be(view(&buf), u32(0))
  s1: u64 = scalar_mix_u64(u64(b1 + b2), u64(b3 + b4)) + branchless_max_u64(u64(r1), u64(r2))
    + u64(branchless_clamp_u32(r3, u32(0), u32(100))) + u64_bits_i64(branchless_abs_i64(i64(-42)))
  f1: f64 = fp_add_f64(fp_mul_f64(1.5, 2.0), fp_div_f64(fp_sqrt_f64(4.0), fp_neg_mul_f64(1.0, 2.0)))
    + fp_widen_f32(fp_sub_f32(f32(3.0), f32(1.0)))
  (p && s1 > u64(0) && f1 > 0.0) ? i32(0) | i32(0)
}
`
	if err := os.WriteFile(filepath.Join(dir, "oak.mod"), []byte(oakMod), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(mainSrc), 0o644); err != nil {
		t.Fatal(err)
	}

	darwinArm64 := target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}
	model, err := compiler.New().
		WithPackageDir(dir).
		WithTarget(darwinArm64).
		WithNativeBodies().
		WithNativeAsm().
		SemanticModel().
		Get()
	if err != nil {
		t.Fatalf("native compilation of stdlib/bits+endian+scalar/FP program failed: %v", err)
	}

	// Collect all compiled Oak FunctionStatements and real native asm.Functions.
	oakFuncs := map[string]*ast.FunctionStatement{}
	for _, stmt := range model.Tree.Root.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Name != nil && fn.Body != nil {
			oakFuncs[fn.Name.Value] = fn
		}
	}
	asmFuncs := map[string]*asm.Function{}
	for _, fn := range model.AsmFunctions {
		asmFuncs[fn.Name] = fn
	}

	// Real stdlib/bits functions (popcount, clz, ctz, rbit, rotl, rotr, bswap, bit_len, is_power_of_two),
	// endian helpers, and scalar/branchless/FP functions!
	type targetFn struct {
		name         string
		needsCallees bool // true if the Oak body calls sibling Oak functions (e.g., leading_zeros -> trailing_zeros)
		bitFlipAll   bool // true to exhaustively test EVERY single bit flip of EVERY word
	}
	bitsName := func(fn string) string {
		return "bits__" + strings.ReplaceAll(fn, "_", "_u")
	}
	targets := []targetFn{
		// stdlib/bits: popcount (NEON fmov+cnt+addv+umov!)
		{bitsName("count_ones_u32"), false, false},
		{bitsName("count_ones_u64"), false, false},
		{bitsName("count_ones_u8"), true, false},
		{bitsName("count_ones_u16"), true, false},
		// stdlib/bits: clz
		{bitsName("leading_zeros_u32"), true, true},
		{bitsName("leading_zeros_u64"), true, false},
		{bitsName("leading_zeros_u8"), true, false},
		{bitsName("leading_zeros_u16"), true, false},
		// stdlib/bits: ctz
		{bitsName("trailing_zeros_u32"), true, true},
		{bitsName("trailing_zeros_u64"), true, false},
		{bitsName("trailing_zeros_u8"), true, false},
		{bitsName("trailing_zeros_u16"), true, false},
		// stdlib/bits: rbit
		{bitsName("reverse_bits_u8"), false, false},
		{bitsName("reverse_bits_u16"), true, false},
		{bitsName("reverse_bits_u32"), true, true},
		{bitsName("reverse_bits_u64"), true, true},
		// stdlib/bits: bswap (reverse_bytes)
		{bitsName("reverse_bytes_u16"), false, false},
		{bitsName("reverse_bytes_u32"), false, true},
		{bitsName("reverse_bytes_u64"), false, true},
		// stdlib/bits: rotl / rotr
		{bitsName("rotate_left_u8"), false, false},
		{bitsName("rotate_right_u8"), false, false},
		{bitsName("rotate_left_u16"), false, false},
		{bitsName("rotate_right_u16"), false, false},
		{bitsName("rotate_left_u32"), false, false},
		{bitsName("rotate_right_u32"), false, true},
		{bitsName("rotate_left_u64"), false, false},
		{bitsName("rotate_right_u64"), false, false},
		// stdlib/bits: bit_len & is_power_of_two
		{bitsName("bit_len_u32"), true, false},
		{bitsName("bit_len_u64"), true, false},
		{bitsName("is_power_of_two_u32"), false, false},
		{bitsName("is_power_of_two_u64"), false, false},
		// Endian byte-pack & byte-swap helpers
		{"endian_pack_u16_le", false, false},
		{"endian_pack_u16_be", false, false},
		{"endian_pack_u32_le", false, false},
		{"endian_pack_u32_be", false, false},
		{"endian_swap_u16", true, false},
		{"endian_swap_u32", true, true},
		{"endian_swap_u64", true, true},
		// Scalar, branchless, and FP functions
		{"scalar_mix_u64", false, false},
		{"branchless_max_u64", false, false},
		{"branchless_clamp_u32", false, false},
		{"branchless_abs_i64", false, false},
		{"fp_add_f64", false, false},
		{"fp_sub_f32", false, false},
		{"fp_mul_f64", false, false},
		{"fp_div_f64", false, false},
		{"fp_sqrt_f64", false, false},
		{"fp_neg_mul_f64", false, false},
		{"fp_widen_f32", false, false},
	}

	provenCount := 0
	totalWords := 0
	totalBitFlips := 0
	bitFlipRejectedMismatch := 0
	bitFlipRejectedDecode := 0

	for _, tf := range targets {
		asmFn, okA := asmFuncs[tf.name]
		oakFn, okO := oakFuncs[tf.name]
		if !okA || !okO {
			t.Fatalf("missing compiled native/Oak function %q (asm=%v, oak=%v)", tf.name, okA, okO)
		}
		raw, relocs, err := asm.EncodeFunction(asmFn)
		if err != nil {
			t.Fatalf("EncodeFunction(%s): %v", tf.name, err)
		}
		if len(relocs) != 0 {
			t.Fatalf("EncodeFunction(%s): unexpected relocs %v", tf.name, relocs)
		}
		words := make([]uint32, len(raw)/4)
		for i := range words {
			words[i] = binary.LittleEndian.Uint32(raw[i*4:])
		}
		totalWords += len(words)

		var v asm.Verdict
		if !tf.needsCallees {
			// Exercise the zero-callee top-level public API VerifyEncodedWords directly!
			v, err = VerifyEncodedWords(tf.name, words, oakFn, oakFn.Body)
		} else {
			v, err = VerifyEncodedWordsWith(spec, tf.name, words, oakFn, oakFn.Body, oakFuncs)
		}
		if err != nil {
			t.Errorf("VerifyEncodedWords(%s) [%d words]: err=%v", tf.name, len(words), err)
			continue
		}
		if v.Kind != asm.VerdictProven {
			t.Errorf("VerifyEncodedWords(%s) [%d words]: got %s (%s), want VerdictProven", tf.name, len(words), v.Kind, v.Message)
			continue
		}
		provenCount++

		if tf.bitFlipAll {
			for wi := range words {
				for bit := uint(0); bit < 32; bit++ {
					corrupted := append([]uint32(nil), words...)
					corrupted[wi] ^= 1 << bit
					// Architectural note: flipping bit 31 of `rev w0, w0` (0x5ac00800) yields
					// `rev32 x0, x0` (0xdac00800), which reverses each 32-bit half independently
					// and is therefore genuinely bit-for-bit equivalent on the 32-bit `w0` result.
					if words[wi] == 0x5AC00800 && bit == 31 && corrupted[wi] == 0xDAC00800 {
						continue
					}
					totalBitFlips++
					var vf asm.Verdict
					var ferr error
					if !tf.needsCallees {
						vf, ferr = VerifyEncodedWords(tf.name, corrupted, oakFn, oakFn.Body)
					} else {
						vf, ferr = VerifyEncodedWordsWith(spec, tf.name, corrupted, oakFn, oakFn.Body, oakFuncs)
					}
					if ferr != nil {
						bitFlipRejectedDecode++
						continue
					}
					if vf.Kind == asm.VerdictMismatch {
						bitFlipRejectedMismatch++
						continue
					}
					t.Errorf("SINGLE-BIT FLIP SURVIVED! %s word[%d] bit %d (%#08x -> %#08x): got %s (%s), want VerdictMismatch or decode/semantic refusal",
						tf.name, wi, bit, words[wi], corrupted[wi], vf.Kind, vf.Message)
				}
			}
		}
	}

	// Exhaustive 32-bit-per-word single-bit flip verification on minimal 2-word
	// FP & division machine sequences (zero redundant prologue moves -> EVERY
	// SINGLE ONE of the 64 bit flips per function MUST be rejected!).
	cleanFlipCases := []struct {
		name string
		oak  string
		asm  string
	}{
		{"fadd64_2w", "f: (a: f64, b: f64): f64 = a + b", "f: (a: f64, b: f64) -> f64 = {\n  bind d0 = a\n  bind d1 = b\n  fadd d0, d0, d1\n  ret\n}\n"},
		{"fsub32_2w", "f: (a: f32, b: f32): f32 = a - b", "f: (a: f32, b: f32) -> f32 = {\n  bind s0 = a\n  bind s1 = b\n  fsub s0, s0, s1\n  ret\n}\n"},
		{"fmul64_2w", "f: (a: f64, b: f64): f64 = a * b", "f: (a: f64, b: f64) -> f64 = {\n  bind d0 = a\n  bind d1 = b\n  fmul d0, d0, d1\n  ret\n}\n"},
		{"fdiv64_2w", "f: (a: f64, b: f64): f64 = a / b", "f: (a: f64, b: f64) -> f64 = {\n  bind d0 = a\n  bind d1 = b\n  fdiv d0, d0, d1\n  ret\n}\n"},
		{"fsqrt64_2w", "f: (a: f64): f64 = sqrt(a)", "f: (a: f64) -> f64 = {\n  bind d0 = a\n  fsqrt d0, d0\n  ret\n}\n"},
		{"fcvt_d_s_2w", "f: (a: f32): f64 = f64(a)", "f: (a: f32) -> f64 = {\n  bind s0 = a\n  fcvt d0, s0\n  ret\n}\n"},
		{"udiv64_2w", "f: (a: u64, b: u64): u64 = b == u64(0) ? u64(0) | a / b", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  udiv x0, x0, x1\n  ret\n}\n"},
		{"sdiv64_2w", "f: (a: u64, b: u64): u64 = b == u64(0) ? u64(0) | (a == u64(0x8000000000000000) && b == u64(0xFFFFFFFFFFFFFFFF) ? u64(0x8000000000000000) | u64_bits_i64(i64_bits_u64(a) / i64_bits_u64(b)))", "f: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  sdiv x0, x0, x1\n  ret\n}\n"},
	}
	for _, cf := range cleanFlipCases {
		_, words := encodeAsmSnippet(t, cf.asm)
		tree, err := compiler.New().WithSource("cf.oak", cf.oak+"\n").Parse().Get()
		if err != nil {
			t.Fatalf("parse %s: %v", cf.name, err)
		}
		fnSig := tree.Root.Statements[0].(*ast.FunctionStatement)
		v, err := VerifyEncodedWords(cf.name, words, fnSig, fnSig.Body)
		if err != nil || v.Kind != asm.VerdictProven {
			t.Fatalf("clean %s: verdict=%s err=%v, want VerdictProven", cf.name, v.Kind, err)
		}
		for wi := range words {
			for bit := uint(0); bit < 32; bit++ {
				totalBitFlips++
				corrupted := append([]uint32(nil), words...)
				corrupted[wi] ^= 1 << bit
				vf, ferr := VerifyEncodedWords(cf.name, corrupted, fnSig, fnSig.Body)
				if ferr != nil {
					bitFlipRejectedDecode++
					continue
				}
				if vf.Kind == asm.VerdictMismatch {
					bitFlipRejectedMismatch++
					continue
				}
				t.Errorf("SINGLE-BIT FLIP SURVIVED! %s word[%d] bit %d (%#08x -> %#08x): got %s (%s), want VerdictMismatch or decode/semantic refusal",
					cf.name, wi, bit, words[wi], corrupted[wi], vf.Kind, vf.Message)
			}
		}
	}

	t.Logf("VerifyEncodedWords on real compiler-lowered darwin/arm64 machine code: %d/%d stdlib/bits + endian + scalar/branchless/FP functions (%d machine words) VerdictProven; %d/%d exhaustive single-bit flips rejected (%d VerdictMismatch, %d decode/semantic refusal)",
		provenCount, len(targets), totalWords,
		bitFlipRejectedMismatch+bitFlipRejectedDecode, totalBitFlips,
		bitFlipRejectedMismatch, bitFlipRejectedDecode)
}
