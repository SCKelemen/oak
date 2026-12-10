package arm64

import (
	"encoding/binary"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/asm/census"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
	"github.com/SCKelemen/oak/target"
)

// ---- Helper: compile & run an Oak program importing isa/arm64 ---------------

func runOakWithISA(t *testing.T, mainSrc string) string {
	t.Helper()
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	isaDir, err := filepath.Abs(".")
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	oakMod := fmt.Sprintf("module test.local/driver\noak 0.1.0\nrequire github.com/sckelemen/oak/isa/arm64 v0.1.0\nreplace github.com/sckelemen/oak/isa/arm64 => %s\n", isaDir)
	if err := os.WriteFile(filepath.Join(dir, "oak.mod"), []byte(oakMod), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(mainSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	cSrc, err := compiler.New().
		WithPackageDir(dir).
		WithReplace("github.com/sckelemen/oak/isa/arm64", isaDir).
		EmitC().
		Get()
	if err != nil {
		t.Fatalf("EmitC failed: %v", err)
	}
	cPath := filepath.Join(dir, "driver.c")
	binPath := filepath.Join(dir, "driver")
	if err := os.WriteFile(cPath, []byte(cSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(cc, "-std=c11", "-O1", "-o", binPath, cPath, "-lm").CombinedOutput(); err != nil {
		t.Fatalf("cc failed: %v\n%s", err, out)
	}
	out, err := exec.Command(binPath).CombinedOutput()
	if err != nil {
		t.Fatalf("driver binary failed: %v\n%s", err, out)
	}
	return string(out)
}

func assembleWord(t *testing.T, line string, pc int64, labels map[string]int64) uint32 {
	t.Helper()
	instr, err := asm.ParseInstructionLine(asm.ArchArm64, line, 1)
	if err != nil {
		t.Fatalf("ParseInstructionLine(%q): %v", line, err)
	}
	word, _, err := asm.EncodeInstruction(instr, pc, labels)
	if err != nil {
		t.Fatalf("EncodeInstruction(%q): %v", line, err)
	}
	return word
}

// ---- 1. Package check & automated proof of all laws in laws.oak -------------

func TestISAArm64OakChecksAndProvesAllLaws(t *testing.T) {
	start := time.Now()
	model, err := compiler.New().
		WithPackageDir(".").
		WithTarget(target.Target{OS: target.OSLinux, Arch: target.ArchArm64}).
		WithSyntaxRewrite(prove.Obligations).
		Check().
		Get()
	if err != nil {
		t.Fatalf("isa/arm64 package check failed: %v", err)
	}
	results, err := prove.Theorems(model, 0)
	if err != nil {
		t.Fatalf("prove.Theorems failed: %v", err)
	}
	elapsed := time.Since(start)
	if len(results) == 0 {
		t.Fatal("expected theorems in laws.oak, got 0")
	}
	decided := 0
	for _, r := range results {
		if r.Status != prove.Decided {
			t.Errorf("theorem %s: status=%s detail=%q (want decided)", r.Name, r.Status, r.Detail)
		} else {
			decided++
		}
	}
	// G18's cold budget is measured on the native arm64 host. The x86-64
	// packages-rest shard runs this test under -race alongside every other
	// package, where the same proofs take minutes; the laws are still checked
	// and decided there, but the wall-clock budget only holds on arm64.
	if runtime.GOARCH == "arm64" && elapsed >= 60*time.Second {
		t.Errorf("prove time %v exceeded 60s cold budget (G18)", elapsed)
	}
	t.Logf("isa/arm64 laws: %d/%d decided in %v", decided, len(results), elapsed.Round(time.Millisecond))
}

// ---- 2. Byte-for-byte encoding & decoding agreement with Oak's assembler ----

type encodeTestCase struct {
	name    string
	asmLine string
	pc      int64
	labels  map[string]int64
	oakExpr string
}

func encodeTestCases() []encodeTestCase {
	var cases []encodeTestCase
	add := func(name, asmLine, oakExpr string) {
		cases = append(cases, encodeTestCase{name: name, asmLine: asmLine, oakExpr: oakExpr})
	}
	addLbl := func(name, asmLine string, pc int64, targetPC int64, oakExpr string) {
		cases = append(cases, encodeTestCase{
			name: name, asmLine: asmLine, pc: pc,
			labels: map[string]int64{"L": targetPC}, oakExpr: oakExpr,
		})
	}

	// 1. Add/Sub (shifted register) - 64-bit & 32-bit, all shift kinds & boundary regs
	for _, r := range [][3]int{{0, 1, 2}, {15, 29, 30}, {0, 31, 7}, {31, 5, 19}} {
		rd, rn, rm := r[0], r[1], r[2]
		rdx, rnx, rmx := regName("x", rd), regName("x", rn), regName("x", rm)
		rdw, rnw, rmw := regName("w", rd), regName("w", rn), regName("w", rm)
		add(fmt.Sprintf("add_x_%d_%d_%d", rd, rn, rm), fmt.Sprintf("add %s, %s, %s", rdx, rnx, rmx),
			fmt.Sprintf("arm64.insn_add(u8(1), u8(%d), u8(%d), u8(%d), arm64.SHIFT_LSL, u8(0))", rd, rn, rm))
		add(fmt.Sprintf("add_w_%d_%d_%d", rd, rn, rm), fmt.Sprintf("add %s, %s, %s", rdw, rnw, rmw),
			fmt.Sprintf("arm64.insn_add(u8(0), u8(%d), u8(%d), u8(%d), arm64.SHIFT_LSL, u8(0))", rd, rn, rm))
		add(fmt.Sprintf("adds_x_%d_%d_%d", rd, rn, rm), fmt.Sprintf("adds %s, %s, %s", rdx, rnx, rmx),
			fmt.Sprintf("arm64.insn_adds(u8(1), u8(%d), u8(%d), u8(%d), arm64.SHIFT_LSL, u8(0))", rd, rn, rm))
		add(fmt.Sprintf("sub_x_%d_%d_%d", rd, rn, rm), fmt.Sprintf("sub %s, %s, %s", rdx, rnx, rmx),
			fmt.Sprintf("arm64.insn_sub(u8(1), u8(%d), u8(%d), u8(%d), arm64.SHIFT_LSL, u8(0))", rd, rn, rm))
		add(fmt.Sprintf("subs_w_%d_%d_%d", rd, rn, rm), fmt.Sprintf("subs %s, %s, %s", rdw, rnw, rmw),
			fmt.Sprintf("arm64.insn_subs(u8(0), u8(%d), u8(%d), u8(%d), arm64.SHIFT_LSL, u8(0))", rd, rn, rm))
	}
	add("add_x_lsl_7", "add x0, x1, x2, lsl #7", "arm64.insn_add(u8(1), u8(0), u8(1), u8(2), arm64.SHIFT_LSL, u8(7))")
	add("add_x_lsr_33", "add x3, x4, x5, lsr #33", "arm64.insn_add(u8(1), u8(3), u8(4), u8(5), arm64.SHIFT_LSR, u8(33))")
	add("sub_x_asr_63", "sub x6, x7, x8, asr #63", "arm64.insn_sub(u8(1), u8(6), u8(7), u8(8), arm64.SHIFT_ASR, u8(63))")
	add("add_w_lsl_15", "add w9, w10, w11, lsl #15", "arm64.insn_add(u8(0), u8(9), u8(10), u8(11), arm64.SHIFT_LSL, u8(15))")
	add("sub_w_lsr_31", "sub w12, w13, w14, lsr #31", "arm64.insn_sub(u8(0), u8(12), u8(13), u8(14), arm64.SHIFT_LSR, u8(31))")
	add("cmp_x", "cmp x0, x1", "arm64.insn_subs(u8(1), arm64.REG_XZR, u8(0), u8(1), arm64.SHIFT_LSL, u8(0))")
	add("cmp_w", "cmp w2, w3", "arm64.insn_subs(u8(0), arm64.REG_XZR, u8(2), u8(3), arm64.SHIFT_LSL, u8(0))")
	add("cmn_x", "cmn x4, x5", "arm64.insn_adds(u8(1), arm64.REG_XZR, u8(4), u8(5), arm64.SHIFT_LSL, u8(0))")
	add("neg_x", "neg x0, x1", "arm64.insn_sub(u8(1), u8(0), arm64.REG_XZR, u8(1), arm64.SHIFT_LSL, u8(0))")
	add("neg_w", "neg w0, w1", "arm64.insn_sub(u8(0), u8(0), arm64.REG_XZR, u8(1), arm64.SHIFT_LSL, u8(0))")

	// 2. Add/Sub (extended register)
	add("add_ext_uxtw", "add x0, x1, w2, uxtw", "arm64.insn_add_ext(u8(1), u8(0), u8(1), u8(2), arm64.EXT_UXTW, u8(0))")
	add("add_ext_uxtw_3", "add x0, x1, w2, uxtw #3", "arm64.insn_add_ext(u8(1), u8(0), u8(1), u8(2), arm64.EXT_UXTW, u8(3))")
	add("add_ext_sxtw_2", "add x4, x5, w6, sxtw #2", "arm64.insn_add_ext(u8(1), u8(4), u8(5), u8(6), arm64.EXT_SXTW, u8(2))")
	add("sub_ext_uxtb", "sub x7, x8, w9, uxtb #1", "arm64.insn_sub_ext(u8(1), u8(7), u8(8), u8(9), arm64.EXT_UXTB, u8(1))")
	add("add_ext_sp", "add x0, sp, w1, uxtw #2", "arm64.insn_add_ext(u8(1), u8(0), arm64.REG_SP, u8(1), arm64.EXT_UXTW, u8(2))")
	add("cmp_ext_sxth", "cmp x0, w1, sxth", "arm64.Insn.AddSubExt(arm64.AddSubExtOp { sf: u8(1), op: arm64.OP_SUB, s: u8(1), rm: u8(1), option: arm64.EXT_SXTH, imm3: u8(0), rn: u8(0), rd: arm64.REG_XZR })")

	// 3. Logical (shifted register): AND, BIC, ORR, ORN, EOR, EON, ANDS, BICS, MOV, MVN, TST
	add("and_x", "and x0, x1, x2", "arm64.insn_and(u8(1), u8(0), u8(1), u8(2), arm64.SHIFT_LSL, u8(0))")
	add("and_w_lsr", "and w3, w4, w5, lsr #4", "arm64.insn_and(u8(0), u8(3), u8(4), u8(5), arm64.SHIFT_LSR, u8(4))")
	add("bic_x", "bic x0, x1, x2", "arm64.insn_bic(u8(1), u8(0), u8(1), u8(2), arm64.SHIFT_LSL, u8(0))")
	add("bic_w_asr", "bic w0, w1, w2, asr #9", "arm64.insn_bic(u8(0), u8(0), u8(1), u8(2), arm64.SHIFT_ASR, u8(9))")
	add("orr_x", "orr x6, x7, x8", "arm64.insn_orr(u8(1), u8(6), u8(7), u8(8), arm64.SHIFT_LSL, u8(0))")
	add("orr_x_lsl", "orr x6, x7, x8, lsl #17", "arm64.insn_orr(u8(1), u8(6), u8(7), u8(8), arm64.SHIFT_LSL, u8(17))")
	add("orr_w_ror", "orr w6, w7, w8, ror #11", "arm64.insn_orr(u8(0), u8(6), u8(7), u8(8), arm64.SHIFT_ROR, u8(11))")
	add("orn_x", "orn x9, x10, x11", "arm64.insn_orn(u8(1), u8(9), u8(10), u8(11), arm64.SHIFT_LSL, u8(0))")
	add("eor_x", "eor x12, x13, x14", "arm64.insn_eor(u8(1), u8(12), u8(13), u8(14), arm64.SHIFT_LSL, u8(0))")
	add("eor_x_ror", "eor x12, x13, x14, ror #29", "arm64.insn_eor(u8(1), u8(12), u8(13), u8(14), arm64.SHIFT_ROR, u8(29))")
	add("eon_x", "eon x15, x16, x17", "arm64.insn_eon(u8(1), u8(15), u8(16), u8(17), arm64.SHIFT_LSL, u8(0))")
	add("ands_x", "ands x0, x1, x2", "arm64.insn_ands(u8(1), u8(0), u8(1), u8(2), arm64.SHIFT_LSL, u8(0))")
	add("bics_x", "bics x9, x0, x1", "arm64.insn_bics(u8(1), u8(9), u8(0), u8(1), arm64.SHIFT_LSL, u8(0))")
	add("mov_x_reg", "mov x0, x1", "arm64.insn_orr(u8(1), u8(0), arm64.REG_XZR, u8(1), arm64.SHIFT_LSL, u8(0))")
	add("mov_w_reg", "mov w2, w3", "arm64.insn_orr(u8(0), u8(2), arm64.REG_XZR, u8(3), arm64.SHIFT_LSL, u8(0))")
	add("mvn_x", "mvn x0, x1", "arm64.insn_orn(u8(1), u8(0), arm64.REG_XZR, u8(1), arm64.SHIFT_LSL, u8(0))")
	add("mvn_w", "mvn w0, w1", "arm64.insn_orn(u8(0), u8(0), arm64.REG_XZR, u8(1), arm64.SHIFT_LSL, u8(0))")
	add("tst_x", "tst x0, x1", "arm64.insn_ands(u8(1), arm64.REG_XZR, u8(0), u8(1), arm64.SHIFT_LSL, u8(0))")

	// 4. Data-processing (2-source): UDIV, SDIV, LSLV, LSRV, ASRV, RORV
	for _, sf := range []struct {
		v int
		p string
	}{{1, "x"}, {0, "w"}} {
		p := sf.p
		add("udiv_"+p, fmt.Sprintf("udiv %s0, %s1, %s2", p, p, p), fmt.Sprintf("arm64.insn_udiv(u8(%d), u8(0), u8(1), u8(2))", sf.v))
		add("sdiv_"+p, fmt.Sprintf("sdiv %s3, %s4, %s5", p, p, p), fmt.Sprintf("arm64.insn_sdiv(u8(%d), u8(3), u8(4), u8(5))", sf.v))
		add("lslv_"+p, fmt.Sprintf("lsl %s6, %s7, %s8", p, p, p), fmt.Sprintf("arm64.insn_lslv(u8(%d), u8(6), u8(7), u8(8))", sf.v))
		add("lsrv_"+p, fmt.Sprintf("lsr %s9, %s10, %s11", p, p, p), fmt.Sprintf("arm64.insn_lsrv(u8(%d), u8(9), u8(10), u8(11))", sf.v))
		add("asrv_"+p, fmt.Sprintf("asr %s12, %s13, %s14", p, p, p), fmt.Sprintf("arm64.insn_asrv(u8(%d), u8(12), u8(13), u8(14))", sf.v))
		add("rorv_"+p, fmt.Sprintf("ror %s15, %s16, %s17", p, p, p), fmt.Sprintf("arm64.insn_rorv(u8(%d), u8(15), u8(16), u8(17))", sf.v))
	}

	// 5. Data-processing (1-source): RBIT, REV16, REV32, REV, CLZ, CLS
	add("rbit_x", "rbit x0, x1", "arm64.insn_rbit(u8(1), u8(0), u8(1))")
	add("rbit_w", "rbit w2, w3", "arm64.insn_rbit(u8(0), u8(2), u8(3))")
	add("rev16_x", "rev16 x4, x5", "arm64.insn_rev16(u8(1), u8(4), u8(5))")
	add("rev16_w", "rev16 w6, w7", "arm64.insn_rev16(u8(0), u8(6), u8(7))")
	add("rev32_x", "rev32 x8, x9", "arm64.insn_rev32(u8(8), u8(9))")
	add("rev_x", "rev x10, x11", "arm64.insn_rev(u8(1), u8(10), u8(11))")
	add("rev_w", "rev w12, w13", "arm64.insn_rev(u8(0), u8(12), u8(13))")
	add("clz_x", "clz x14, x15", "arm64.insn_clz(u8(1), u8(14), u8(15))")
	add("clz_w", "clz w16, w17", "arm64.insn_clz(u8(0), u8(16), u8(17))")
	add("cls_x", "cls x18, x19", "arm64.insn_cls(u8(1), u8(18), u8(19))")
	add("cls_w", "cls w20, w21", "arm64.insn_cls(u8(0), u8(20), u8(21))")

	// 6. Data-processing (3-source): MADD, MSUB, MUL, MNEG, UMADDL, SMADDL, UMULH, SMULH
	add("madd_x", "madd x0, x1, x2, x3", "arm64.insn_madd(u8(1), u8(0), u8(1), u8(2), u8(3))")
	add("madd_w", "madd w4, w5, w6, w7", "arm64.insn_madd(u8(0), u8(4), u8(5), u8(6), u8(7))")
	add("msub_x", "msub x8, x9, x10, x11", "arm64.insn_msub(u8(1), u8(8), u8(9), u8(10), u8(11))")
	add("msub_w", "msub w12, w13, w14, w15", "arm64.insn_msub(u8(0), u8(12), u8(13), u8(14), u8(15))")
	add("mul_x", "mul x0, x1, x2", "arm64.insn_mul(u8(1), u8(0), u8(1), u8(2))")
	add("mul_w", "mul w0, w1, w2", "arm64.insn_mul(u8(0), u8(0), u8(1), u8(2))")
	add("mneg_x", "mneg x3, x4, x5", "arm64.insn_mneg(u8(1), u8(3), u8(4), u8(5))")
	add("umaddl", "umaddl x0, w1, w2, x3", "arm64.insn_umaddl(u8(0), u8(1), u8(2), u8(3))")
	add("smaddl", "smaddl x4, w5, w6, x7", "arm64.insn_smaddl(u8(4), u8(5), u8(6), u8(7))")
	add("umulh", "umulh x0, x1, x2", "arm64.insn_umulh(u8(0), u8(1), u8(2))")
	add("smulh", "smulh x3, x4, x5", "arm64.insn_smulh(u8(3), u8(4), u8(5))")

	// 7. Add/Sub (immediate): ADDI, ADDSI, SUBI, SUBSI, SP, LSL #12, CMP imm
	add("addi_x_0", "add x0, x1, #0", "arm64.insn_addi(u8(1), u8(0), u8(1), u16(0), u8(0))")
	add("addi_x_4095", "add x2, x3, #4095", "arm64.insn_addi(u8(1), u8(2), u8(3), u16(4095), u8(0))")
	add("addi_x_sh12", "add x4, x5, #17, lsl #12", "arm64.insn_addi(u8(1), u8(4), u8(5), u16(17), u8(1))")
	add("addi_sp", "add sp, sp, #64", "arm64.insn_addi(u8(1), arm64.REG_SP, arm64.REG_SP, u16(64), u8(0))")
	add("subi_sp", "sub sp, sp, #128", "arm64.insn_subi(u8(1), arm64.REG_SP, arm64.REG_SP, u16(128), u8(0))")
	add("addi_x_sp", "add x0, sp, #16", "arm64.insn_addi(u8(1), u8(0), arm64.REG_SP, u16(16), u8(0))")
	add("addsi_w", "adds w0, w1, #42", "arm64.insn_addsi(u8(0), u8(0), u8(1), u16(42), u8(0))")
	add("subi_w_sh12", "sub w6, w7, #3, lsl #12", "arm64.insn_subi(u8(0), u8(6), u8(7), u16(3), u8(1))")
	add("subsi_x", "subs x8, x9, #100", "arm64.insn_subsi(u8(1), u8(8), u8(9), u16(100), u8(0))")
	add("cmp_w_imm", "cmp w0, #123", "arm64.insn_subsi(u8(0), arm64.REG_XZR, u8(0), u16(123), u8(0))")
	add("cmp_x_imm_sh12", "cmp x0, #5, lsl #12", "arm64.insn_subsi(u8(1), arm64.REG_XZR, u8(0), u16(5), u8(1))")

	// 8. Logical (immediate): ANDI, ORRI, EORI, ANDSI
	add("andi_x_63", "and x0, x1, #63", "arm64.insn_andi(u8(1), u8(0), u8(1), u8(1), u8(0), u8(5))")
	add("andi_w_31", "and w0, w1, #31", "arm64.insn_andi(u8(0), u8(0), u8(1), u8(0), u8(0), u8(4))")
	add("andi_w_55555555", "and w1, w1, #0x55555555", "arm64.insn_andi(u8(0), u8(1), u8(1), u8(0), u8(0), u8(60))")
	add("orri_x_ff", "orr x2, x3, #255", "arm64.insn_orri(u8(1), u8(2), u8(3), u8(1), u8(0), u8(7))")
	add("eori_x_1", "eor x4, x5, #1", "arm64.insn_eori(u8(1), u8(4), u8(5), u8(1), u8(0), u8(0))")
	add("eori_w_f0f0f0f0", "eor w6, w7, #0xf0f0f0f0", "arm64.insn_eori(u8(0), u8(6), u8(7), u8(0), u8(4), u8(51))")
	add("andsi_x_15", "ands x0, x1, #15", "arm64.insn_andsi(u8(1), u8(0), u8(1), u8(1), u8(0), u8(3))")

	// 9. Move wide: MOVZ, MOVN, MOVK across all hw shifts
	for _, hw := range []int{0, 1, 2, 3} {
		add(fmt.Sprintf("movz_x_hw%d", hw), fmt.Sprintf("movz x%d, #0x1234, lsl #%d", hw, hw*16),
			fmt.Sprintf("arm64.insn_movz(u8(1), u8(%d), u16(0x1234), u8(%d))", hw, hw))
		add(fmt.Sprintf("movn_x_hw%d", hw), fmt.Sprintf("movn x%d, #0x5678, lsl #%d", hw+4, hw*16),
			fmt.Sprintf("arm64.insn_movn(u8(1), u8(%d), u16(0x5678), u8(%d))", hw+4, hw))
		add(fmt.Sprintf("movk_x_hw%d", hw), fmt.Sprintf("movk x%d, #0x9abc, lsl #%d", hw+8, hw*16),
			fmt.Sprintf("arm64.insn_movk(u8(1), u8(%d), u16(0x9abc), u8(%d))", hw+8, hw))
	}
	add("movz_w_0", "movz w0, #0xbeef", "arm64.insn_movz(u8(0), u8(0), u16(0xbeef), u8(0))")
	add("movz_w_16", "movz w1, #0xcafe, lsl #16", "arm64.insn_movz(u8(0), u8(1), u16(0xcafe), u8(1))")
	add("movn_w_16", "movn w2, #0x00ff, lsl #16", "arm64.insn_movn(u8(0), u8(2), u16(0x00ff), u8(1))")
	add("movk_w_16", "movk w3, #0x0123, lsl #16", "arm64.insn_movk(u8(0), u8(3), u16(0x0123), u8(1))")

	// 10. Bitfield & Extract: UBFM, SBFM, BFM, EXTR + aliases (LSL/LSR/ASR/ROR #imm, UXTB/H, SXTB/H/W, UBFX/SBFX/BFI)
	add("lsl_x_imm13", "lsl x0, x1, #13", "arm64.insn_ubfm(u8(1), u8(0), u8(1), u8(51), u8(50))")
	add("lsr_x_imm13", "lsr x0, x1, #13", "arm64.insn_ubfm(u8(1), u8(0), u8(1), u8(13), u8(63))")
	add("asr_x_imm13", "asr x0, x1, #13", "arm64.insn_sbfm(u8(1), u8(0), u8(1), u8(13), u8(63))")
	add("lsl_w_imm5", "lsl w2, w3, #5", "arm64.insn_ubfm(u8(0), u8(2), u8(3), u8(27), u8(26))")
	add("lsr_w_imm5", "lsr w2, w3, #5", "arm64.insn_ubfm(u8(0), u8(2), u8(3), u8(5), u8(31))")
	add("asr_w_imm5", "asr w2, w3, #5", "arm64.insn_sbfm(u8(0), u8(2), u8(3), u8(5), u8(31))")
	add("uxtb_w", "uxtb w0, w1", "arm64.insn_ubfm(u8(0), u8(0), u8(1), u8(0), u8(7))")
	add("uxth_w", "uxth w0, w1", "arm64.insn_ubfm(u8(0), u8(0), u8(1), u8(0), u8(15))")
	add("sxtb_w", "sxtb w0, w1", "arm64.insn_sbfm(u8(0), u8(0), u8(1), u8(0), u8(7))")
	add("sxth_w", "sxth w0, w1", "arm64.insn_sbfm(u8(0), u8(0), u8(1), u8(0), u8(15))")
	add("sxtb_x", "sxtb x0, w1", "arm64.insn_sbfm(u8(1), u8(0), u8(1), u8(0), u8(7))")
	add("sxth_x", "sxth x0, w1", "arm64.insn_sbfm(u8(1), u8(0), u8(1), u8(0), u8(15))")
	add("sxtw_x", "sxtw x0, w1", "arm64.insn_sbfm(u8(1), u8(0), u8(1), u8(0), u8(31))")
	add("ubfx_x", "ubfx x0, x1, #7, #20", "arm64.insn_ubfm(u8(1), u8(0), u8(1), u8(7), u8(26))")
	add("sbfx_w", "sbfx w0, w1, #3, #9", "arm64.insn_sbfm(u8(0), u8(0), u8(1), u8(3), u8(11))")
	add("bfi_x", "bfi x0, x1, #7, #20", "arm64.insn_bfm(u8(1), u8(0), u8(1), u8(57), u8(19))")
	add("extr_x", "extr x0, x1, x2, #17", "arm64.insn_extr(u8(1), u8(0), u8(1), u8(2), u8(17))")
	add("extr_w", "extr w3, w4, w5, #5", "arm64.insn_extr(u8(0), u8(3), u8(4), u8(5), u8(5))")
	add("ror_x_imm13", "ror x0, x1, #13", "arm64.insn_extr(u8(1), u8(0), u8(1), u8(1), u8(13))")
	add("ror_w_imm7", "ror w0, w1, #7", "arm64.insn_extr(u8(0), u8(0), u8(1), u8(1), u8(7))")

	// 11. Conditional select & compare: CSEL, CSINC, CSINV, CSNEG + aliases + CCMP/CCMN
	conds := []struct {
		name string
		code int
	}{
		{"eq", 0}, {"ne", 1}, {"cs", 2}, {"cc", 3}, {"mi", 4}, {"pl", 5}, {"vs", 6},
		{"vc", 7}, {"hi", 8}, {"ls", 9}, {"ge", 10}, {"lt", 11}, {"gt", 12}, {"le", 13},
	}
	for _, c := range conds {
		add("csel_x_"+c.name, fmt.Sprintf("csel x0, x1, x2, %s", c.name),
			fmt.Sprintf("arm64.insn_csel(u8(1), u8(0), u8(1), u8(2), u8(%d))", c.code))
		add("csinc_w_"+c.name, fmt.Sprintf("csinc w3, w4, w5, %s", c.name),
			fmt.Sprintf("arm64.insn_csinc(u8(0), u8(3), u8(4), u8(5), u8(%d))", c.code))
		add("b_cond_"+c.name, fmt.Sprintf("b.%s L", c.name),
			fmt.Sprintf("arm64.insn_b_cond(u32(4), u8(%d))", c.code))
		cases[len(cases)-1].pc = 0
		cases[len(cases)-1].labels = map[string]int64{"L": 16}
	}
	add("csinv_x", "csinv x0, x1, x2, gt", "arm64.insn_csinv(u8(1), u8(0), u8(1), u8(2), arm64.COND_GT)")
	add("csneg_w", "csneg w0, w1, w2, le", "arm64.insn_csneg(u8(0), u8(0), u8(1), u8(2), arm64.COND_LE)")
	add("cset_w_eq", "cset w0, eq", "arm64.insn_csinc(u8(0), u8(0), arm64.REG_XZR, arm64.REG_XZR, arm64.COND_NE)")
	add("csetm_x_hi", "csetm x0, hi", "arm64.insn_csinv(u8(1), u8(0), arm64.REG_XZR, arm64.REG_XZR, arm64.COND_LS)")
	add("cinc_w_lo", "cinc w0, w1, lo", "arm64.insn_csinc(u8(0), u8(0), u8(1), u8(1), arm64.COND_HS)")
	add("cinv_x_ge", "cinv x0, x1, ge", "arm64.insn_csinv(u8(1), u8(0), u8(1), u8(1), arm64.COND_LT)")
	add("cneg_x_lt", "cneg x0, x0, lt", "arm64.insn_csneg(u8(1), u8(0), u8(0), u8(0), arm64.COND_GE)")
	add("ccmp_x_reg", "ccmp x0, x1, #2, hs", "arm64.insn_ccmp_reg(u8(1), u8(0), u8(1), u8(2), arm64.COND_HS)")
	add("ccmp_w_imm", "ccmp w2, #9, #4, eq", "arm64.insn_ccmp_imm(u8(0), u8(2), u8(9), u8(4), arm64.COND_EQ)")
	add("ccmn_x_reg", "ccmn x3, x4, #0, ne", "arm64.insn_ccmn_reg(u8(1), u8(3), u8(4), u8(0), arm64.COND_NE)")
	add("ccmn_w_imm", "ccmn w5, #15, #13, pl", "arm64.insn_ccmn_imm(u8(0), u8(5), u8(15), u8(13), arm64.COND_PL)")

	// 12. Branches, control & PC-relative addressing
	addLbl("b_fwd", "b L", 0, 24, "arm64.insn_b(u32(6))")
	addLbl("b_bwd", "b L", 32, 16, "arm64.insn_b(u32(0x03FFFFFC))")
	addLbl("bl_fwd", "bl L", 0, 64, "arm64.insn_bl(u32(16))")
	addLbl("cbz_x", "cbz x0, L", 0, 20, "arm64.insn_cbz(u8(1), u8(0), u32(5))")
	addLbl("cbz_w_bwd", "cbz w7, L", 40, 28, "arm64.insn_cbz(u8(0), u8(7), u32(0x7FFFD))")
	addLbl("cbnz_x", "cbnz x15, L", 0, 12, "arm64.insn_cbnz(u8(1), u8(15), u32(3))")
	addLbl("cbnz_w", "cbnz w2, L", 0, 8, "arm64.insn_cbnz(u8(0), u8(2), u32(2))")
	addLbl("tbz_lo", "tbz w0, #5, L", 0, 16, "arm64.insn_tbz(u8(0), u8(5), u16(4))")
	addLbl("tbz_hi", "tbz x1, #63, L", 0, 20, "arm64.insn_tbz(u8(1), u8(63), u16(5))")
	addLbl("tbnz_w", "tbnz w3, #31, L", 24, 12, "arm64.insn_tbnz(u8(3), u8(31), u16(0x3FFD))")
	add("ret_default", "ret", "arm64.insn_ret(arm64.REG_LR)")
	add("ret_x1", "ret x1", "arm64.insn_ret(u8(1))")
	add("br_x8", "br x8", "arm64.insn_br(u8(8))")
	add("blr_x9", "blr x9", "arm64.insn_blr(u8(9))")
	add("nop", "nop", "arm64.insn_nop()")
	add("brk_1", "brk #1", "arm64.insn_brk(u16(1))")
	add("brk_f000", "brk #0xf000", "arm64.insn_brk(u16(0xf000))")
	add("svc_0", "svc #0", "arm64.insn_svc(u16(0))")
	add("svc_80", "svc #0x80", "arm64.insn_svc(u16(0x80))")
	add("dmb_ishld", "dmb ishld", "arm64.insn_dmb(arm64.DMB_ISHLD)")
	add("dmb_ish", "dmb ish", "arm64.insn_dmb(arm64.DMB_ISH)")
	add("dmb_sy", "dmb sy", "arm64.insn_dmb(arm64.DMB_SY)")
	addLbl("adr_fwd", "adr x0, L", 0, 20, "arm64.insn_adr(u8(0), u32(20))")
	addLbl("adrp_zero", "adrp x1, L", 0, 0, "arm64.insn_adrp(u8(1), u32(0))")
	addLbl("adrp_page", "adrp x2, L", 0, 8192, "arm64.insn_adrp(u8(2), u32(2))")

	// 13. Memory: unsigned offset, unscaled, pre/post-index, register offset, pair, ordered/exclusive
	add("ldr_x_uoff", "ldr x0, [sp, #24]", "arm64.insn_ldr_uoff(u8(1), u8(0), arm64.REG_SP, u16(3))")
	add("ldr_w_uoff", "ldr w1, [x2, #12]", "arm64.insn_ldr_uoff(u8(0), u8(1), u8(2), u16(3))")
	add("str_x_uoff", "str x3, [x4, #40]", "arm64.insn_str_uoff(u8(1), u8(3), u8(4), u16(5))")
	add("str_w_uoff", "str wzr, [sp]", "arm64.insn_str_uoff(u8(0), arm64.REG_XZR, arm64.REG_SP, u16(0))")
	add("ldrb_uoff", "ldrb w5, [x6, #7]", "arm64.insn_ldrb_uoff(u8(5), u8(6), u16(7))")
	add("strb_uoff", "strb w7, [sp, #3]", "arm64.insn_strb_uoff(u8(7), arm64.REG_SP, u16(3))")
	add("ldrh_uoff", "ldrh w8, [x9, #10]", "arm64.insn_ldrh_uoff(u8(8), u8(9), u16(5))")
	add("strh_uoff", "strh w10, [x11, #6]", "arm64.insn_strh_uoff(u8(10), u8(11), u16(3))")
	add("ldrsw_uoff", "ldrsw x12, [x13, #16]", "arm64.insn_ldrsw_uoff(u8(12), u8(13), u16(4))")
	add("ldrsb_x_uoff", "ldrsb x14, [x15, #2]", "arm64.insn_ldrsb_uoff(u8(1), u8(14), u8(15), u16(2))")
	add("ldrsb_w_uoff", "ldrsb w14, [x15, #2]", "arm64.insn_ldrsb_uoff(u8(0), u8(14), u8(15), u16(2))")
	add("ldrsh_x_uoff", "ldrsh x16, [x17, #8]", "arm64.insn_ldrsh_uoff(u8(1), u8(16), u8(17), u16(4))")
	add("ldrsh_w_uoff", "ldrsh w16, [x17, #8]", "arm64.insn_ldrsh_uoff(u8(0), u8(16), u8(17), u16(4))")
	add("ldur_x_neg", "ldur x0, [x1, #-8]", "arm64.Insn.LoadStoreImm9(arm64.LoadStoreImm9Op { size: arm64.LS_SIZE_X, opc: arm64.LS_OPC_LDR, mode: arm64.LS_MODE_UNSCALED, imm9: u16(0x1F8), rn: u8(1), rt: u8(0) })")
	add("stur_w", "stur w2, [x3, #5]", "arm64.Insn.LoadStoreImm9(arm64.LoadStoreImm9Op { size: arm64.LS_SIZE_W, opc: arm64.LS_OPC_STR, mode: arm64.LS_MODE_UNSCALED, imm9: u16(5), rn: u8(3), rt: u8(2) })")
	add("str_x_pre", "str x0, [sp, #-16]!", "arm64.Insn.LoadStoreImm9(arm64.LoadStoreImm9Op { size: arm64.LS_SIZE_X, opc: arm64.LS_OPC_STR, mode: arm64.LS_MODE_PRE, imm9: u16(0x1F0), rn: arm64.REG_SP, rt: u8(0) })")
	add("ldr_x_post", "ldr x0, [sp], #16", "arm64.Insn.LoadStoreImm9(arm64.LoadStoreImm9Op { size: arm64.LS_SIZE_X, opc: arm64.LS_OPC_LDR, mode: arm64.LS_MODE_POST, imm9: u16(16), rn: arm64.REG_SP, rt: u8(0) })")
	add("ldr_x_reg_uxtw3", "ldr x0, [x1, w2, uxtw #3]", "arm64.Insn.LoadStoreReg(arm64.LoadStoreRegOp { size: arm64.LS_SIZE_X, opc: arm64.LS_OPC_LDR, rm: u8(2), option: arm64.EXT_UXTW, scale: u8(1), rn: u8(1), rt: u8(0) })")
	add("str_w_reg_uxtw2", "str w3, [x4, w5, uxtw #2]", "arm64.Insn.LoadStoreReg(arm64.LoadStoreRegOp { size: arm64.LS_SIZE_W, opc: arm64.LS_OPC_STR, rm: u8(5), option: arm64.EXT_UXTW, scale: u8(1), rn: u8(4), rt: u8(3) })")
	add("ldrb_reg_uxtw", "ldrb w6, [x7, w8, uxtw]", "arm64.Insn.LoadStoreReg(arm64.LoadStoreRegOp { size: arm64.LS_SIZE_B, opc: arm64.LS_OPC_LDR, rm: u8(8), option: arm64.EXT_UXTW, scale: u8(0), rn: u8(7), rt: u8(6) })")
	add("strb_reg_uxtw", "strb wzr, [x7, w8, uxtw]", "arm64.Insn.LoadStoreReg(arm64.LoadStoreRegOp { size: arm64.LS_SIZE_B, opc: arm64.LS_OPC_STR, rm: u8(8), option: arm64.EXT_UXTW, scale: u8(0), rn: u8(7), rt: arm64.REG_XZR })")
	add("ldrh_reg_uxtw1", "ldrh w9, [x10, w11, uxtw #1]", "arm64.Insn.LoadStoreReg(arm64.LoadStoreRegOp { size: arm64.LS_SIZE_H, opc: arm64.LS_OPC_LDR, rm: u8(11), option: arm64.EXT_UXTW, scale: u8(1), rn: u8(10), rt: u8(9) })")
	add("strh_reg_uxtw1", "strh w12, [x13, w14, uxtw #1]", "arm64.Insn.LoadStoreReg(arm64.LoadStoreRegOp { size: arm64.LS_SIZE_H, opc: arm64.LS_OPC_STR, rm: u8(14), option: arm64.EXT_UXTW, scale: u8(1), rn: u8(13), rt: u8(12) })")
	add("stp_x_sp", "stp x29, x30, [sp, #16]", "arm64.insn_stp(u8(1), u8(29), u8(30), arm64.REG_SP, u8(2))")
	add("ldp_x_sp", "ldp x29, x30, [sp, #16]", "arm64.insn_ldp(u8(1), u8(29), u8(30), arm64.REG_SP, u8(2))")
	add("stp_x_neg", "stp x0, x1, [x2, #-16]", "arm64.insn_stp(u8(1), u8(0), u8(1), u8(2), u8(126))")
	add("ldp_w", "ldp w3, w4, [x5, #8]", "arm64.insn_ldp(u8(0), u8(3), u8(4), u8(5), u8(2))")
	add("ldar_x", "ldar x0, [x1]", "arm64.Insn.LoadStoreExcl(arm64.LoadStoreExclOp { sf: u8(1), o2: u8(1), is_load: u8(1), o0: u8(1), rs: arm64.REG_XZR, rn: u8(1), rt: u8(0) })")
	add("ldar_w", "ldar w2, [x3]", "arm64.Insn.LoadStoreExcl(arm64.LoadStoreExclOp { sf: u8(0), o2: u8(1), is_load: u8(1), o0: u8(1), rs: arm64.REG_XZR, rn: u8(3), rt: u8(2) })")
	add("stlr_x", "stlr x4, [x5]", "arm64.Insn.LoadStoreExcl(arm64.LoadStoreExclOp { sf: u8(1), o2: u8(1), is_load: u8(0), o0: u8(1), rs: arm64.REG_XZR, rn: u8(5), rt: u8(4) })")
	add("stlr_w", "stlr w6, [x7]", "arm64.Insn.LoadStoreExcl(arm64.LoadStoreExclOp { sf: u8(0), o2: u8(1), is_load: u8(0), o0: u8(1), rs: arm64.REG_XZR, rn: u8(7), rt: u8(6) })")
	add("ldxr_x", "ldxr x0, [x1]", "arm64.Insn.LoadStoreExcl(arm64.LoadStoreExclOp { sf: u8(1), o2: u8(0), is_load: u8(1), o0: u8(0), rs: arm64.REG_XZR, rn: u8(1), rt: u8(0) })")
	add("ldaxr_w", "ldaxr w2, [x3]", "arm64.Insn.LoadStoreExcl(arm64.LoadStoreExclOp { sf: u8(0), o2: u8(0), is_load: u8(1), o0: u8(1), rs: arm64.REG_XZR, rn: u8(3), rt: u8(2) })")
	add("stxr_x", "stxr w0, x1, [x2]", "arm64.Insn.LoadStoreExcl(arm64.LoadStoreExclOp { sf: u8(1), o2: u8(0), is_load: u8(0), o0: u8(0), rs: u8(0), rn: u8(2), rt: u8(1) })")
	add("stlxr_w", "stlxr w3, w4, [x5]", "arm64.Insn.LoadStoreExcl(arm64.LoadStoreExclOp { sf: u8(0), o2: u8(0), is_load: u8(0), o0: u8(1), rs: u8(3), rn: u8(5), rt: u8(4) })")

	// 14. Advanced SIMD three-same: ADD, SUB, AND, BIC, ORR, ORN, EOR, CMEQ, UMIN, UMAX, UQSUB, UQADD
	add("vec_add_2d", "add v0.2d, v1.2d, v2.2d", "arm64.insn_vec_add(u8(1), arm64.SIMD_SZ_D, u8(0), u8(1), u8(2))")
	add("vec_add_16b", "add v3.16b, v4.16b, v5.16b", "arm64.insn_vec_add(u8(1), arm64.SIMD_SZ_B, u8(3), u8(4), u8(5))")
	add("vec_sub_2d", "sub v6.2d, v7.2d, v8.2d", "arm64.insn_vec_sub(u8(1), arm64.SIMD_SZ_D, u8(6), u8(7), u8(8))")
	add("vec_and_16b", "and v0.16b, v1.16b, v2.16b", "arm64.insn_vec_and(u8(1), u8(0), u8(1), u8(2))")
	add("vec_bic_16b", "bic v3.16b, v4.16b, v5.16b", "arm64.insn_vec_bic(u8(1), u8(3), u8(4), u8(5))")
	add("vec_orr_16b", "orr v6.16b, v7.16b, v8.16b", "arm64.insn_vec_orr(u8(1), u8(6), u8(7), u8(8))")
	add("vec_orn_16b", "orn v9.16b, v10.16b, v11.16b", "arm64.insn_vec_orn(u8(1), u8(9), u8(10), u8(11))")
	add("vec_eor_16b", "eor v12.16b, v13.16b, v14.16b", "arm64.insn_vec_eor(u8(1), u8(12), u8(13), u8(14))")
	add("vec_cmeq_16b", "cmeq v0.16b, v1.16b, v2.16b", "arm64.insn_vec_cmeq(u8(1), arm64.SIMD_SZ_B, u8(0), u8(1), u8(2))")
	add("vec_cmeq_2d", "cmeq v3.2d, v4.2d, v5.2d", "arm64.insn_vec_cmeq(u8(1), arm64.SIMD_SZ_D, u8(3), u8(4), u8(5))")
	add("vec_umin_16b", "umin v6.16b, v7.16b, v8.16b", "arm64.insn_vec_umin(u8(1), arm64.SIMD_SZ_B, u8(6), u8(7), u8(8))")
	add("vec_umax_16b", "umax v9.16b, v10.16b, v11.16b", "arm64.insn_vec_umax(u8(1), arm64.SIMD_SZ_B, u8(9), u8(10), u8(11))")
	add("vec_uqsub_16b", "uqsub v12.16b, v13.16b, v14.16b", "arm64.insn_vec_uqsub(u8(1), arm64.SIMD_SZ_B, u8(12), u8(13), u8(14))")
	add("vec_uqadd_16b", "uqadd v15.16b, v16.16b, v17.16b", "arm64.insn_vec_uqadd(u8(1), arm64.SIMD_SZ_B, u8(15), u8(16), u8(17))")

	// 15. Advanced SIMD two-misc, scalar pairwise, across-lanes
	add("cnt_8b", "cnt v0.8b, v1.8b", "arm64.insn_cnt(u8(0), u8(0), u8(1))")
	add("cnt_16b", "cnt v2.16b, v3.16b", "arm64.insn_cnt(u8(1), u8(2), u8(3))")
	add("addp_d_2d", "addp d0, v1.2d", "arm64.insn_addp_d(u8(0), u8(1))")
	add("addv_b_8b", "addv b0, v1.8b", "arm64.insn_addv(u8(0), arm64.SIMD_SZ_B, u8(0), u8(1))")
	add("addv_b_16b", "addv b2, v3.16b", "arm64.insn_addv(u8(1), arm64.SIMD_SZ_B, u8(2), u8(3))")
	add("addv_h_8h", "addv h4, v5.8h", "arm64.insn_addv(u8(1), arm64.SIMD_SZ_H, u8(4), u8(5))")
	add("addv_s_4s", "addv s6, v7.4s", "arm64.insn_addv(u8(1), arm64.SIMD_SZ_S, u8(6), u8(7))")
	add("umaxv_b_16b", "umaxv b8, v9.16b", "arm64.insn_umaxv(u8(1), arm64.SIMD_SZ_B, u8(8), u8(9))")
	add("uminv_b_16b", "uminv b10, v11.16b", "arm64.insn_uminv(u8(1), arm64.SIMD_SZ_B, u8(10), u8(11))")
	add("uaddlv_h_16b", "uaddlv h12, v13.16b", "arm64.insn_uaddlv(u8(1), arm64.SIMD_SZ_B, u8(12), u8(13))")

	// 16. Advanced SIMD copy (DUP general, UMOV), EXT, TBL, MOVI, SSHR/USHR
	add("dup_16b_w", "dup v0.16b, w1", "arm64.insn_dup_b(u8(1), u8(0), u8(1))")
	add("dup_8b_w", "dup v2.8b, w3", "arm64.insn_dup_b(u8(0), u8(2), u8(3))")
	add("dup_8h_w", "dup v4.8h, w5", "arm64.insn_dup_h(u8(1), u8(4), u8(5))")
	add("dup_4s_w", "dup v6.4s, w7", "arm64.insn_dup_s(u8(1), u8(6), u8(7))")
	add("dup_2d_x", "dup v8.2d, x9", "arm64.insn_dup_d(u8(8), u8(9))")
	add("umov_w_b0", "umov w0, v1.b[0]", "arm64.insn_umov_b(u8(0), u8(1), u8(0))")
	add("umov_w_b15", "umov w2, v3.b[15]", "arm64.insn_umov_b(u8(2), u8(3), u8(15))")
	add("umov_w_h5", "umov w4, v5.h[5]", "arm64.insn_umov_h(u8(4), u8(5), u8(5))")
	add("umov_w_s2", "umov w6, v7.s[2]", "arm64.insn_umov_s(u8(6), u8(7), u8(2))")
	add("umov_x_d0", "umov x8, v9.d[0]", "arm64.insn_umov_d(u8(8), u8(9), u8(0))")
	add("umov_x_d1", "umov x10, v11.d[1]", "arm64.insn_umov_d(u8(10), u8(11), u8(1))")
	add("ext_16b_0", "ext v0.16b, v1.16b, v2.16b, #0", "arm64.insn_ext(u8(1), u8(0), u8(1), u8(2), u8(0))")
	add("ext_16b_7", "ext v3.16b, v4.16b, v5.16b, #7", "arm64.insn_ext(u8(1), u8(3), u8(4), u8(5), u8(7))")
	add("ext_16b_15", "ext v6.16b, v7.16b, v8.16b, #15", "arm64.insn_ext(u8(1), u8(6), u8(7), u8(8), u8(15))")
	add("ext_8b_3", "ext v9.8b, v10.8b, v11.8b, #3", "arm64.insn_ext(u8(0), u8(9), u8(10), u8(11), u8(3))")
	add("tbl_16b", "tbl v0.16b, {v1.16b}, v2.16b", "arm64.insn_tbl(u8(1), u8(0), u8(1), u8(2))")
	add("tbl_8b", "tbl v3.8b, {v4.16b}, v5.8b", "arm64.insn_tbl(u8(0), u8(3), u8(4), u8(5))")
	add("movi_16b_0", "movi v0.16b, #0", "arm64.insn_movi_b(u8(1), u8(0), u8(0))")
	add("movi_16b_42", "movi v1.16b, #0x42", "arm64.insn_movi_b(u8(1), u8(1), u8(0x42))")
	add("movi_16b_ff", "movi v2.16b, #255", "arm64.insn_movi_b(u8(1), u8(2), u8(255))")
	add("movi_8b_5a", "movi v3.8b, #0x5a", "arm64.insn_movi_b(u8(0), u8(3), u8(0x5a))")
	add("sshr_16b_1", "sshr v0.16b, v1.16b, #1", "arm64.insn_sshr_b(u8(1), u8(0), u8(1), u8(1))")
	add("sshr_16b_7", "sshr v2.16b, v3.16b, #7", "arm64.insn_sshr_b(u8(1), u8(2), u8(3), u8(7))")
	add("sshr_16b_8", "sshr v4.16b, v5.16b, #8", "arm64.insn_sshr_b(u8(1), u8(4), u8(5), u8(8))")
	add("ushr_16b_1", "ushr v6.16b, v7.16b, #1", "arm64.insn_ushr_b(u8(1), u8(6), u8(7), u8(1))")
	add("ushr_16b_4", "ushr v8.16b, v9.16b, #4", "arm64.insn_ushr_b(u8(1), u8(8), u8(9), u8(4))")
	add("ushr_16b_8", "ushr v10.16b, v11.16b, #8", "arm64.insn_ushr_b(u8(1), u8(10), u8(11), u8(8))")

	// 17. Scalar Floating-Point: 1-source, 2-source, compare, FP<->int conversion
	add("fmov_d_d", "fmov d0, d1", "arm64.insn_fmov_reg(arm64.FP_TYPE_D, u8(0), u8(1))")
	add("fmov_s_s", "fmov s2, s3", "arm64.insn_fmov_reg(arm64.FP_TYPE_S, u8(2), u8(3))")
	add("fabs_d_d", "fabs d4, d5", "arm64.insn_fabs(arm64.FP_TYPE_D, u8(4), u8(5))")
	add("fabs_s_s", "fabs s6, s7", "arm64.insn_fabs(arm64.FP_TYPE_S, u8(6), u8(7))")
	add("fneg_d_d", "fneg d8, d9", "arm64.insn_fneg(arm64.FP_TYPE_D, u8(8), u8(9))")
	add("fneg_s_s", "fneg s10, s11", "arm64.insn_fneg(arm64.FP_TYPE_S, u8(10), u8(11))")
	add("fsqrt_d_d", "fsqrt d12, d13", "arm64.insn_fsqrt(arm64.FP_TYPE_D, u8(12), u8(13))")
	add("fsqrt_s_s", "fsqrt s14, s15", "arm64.insn_fsqrt(arm64.FP_TYPE_S, u8(14), u8(15))")
	add("fcvt_d_s", "fcvt d0, s1", "arm64.insn_fcvt_d_s(u8(0), u8(1))")
	add("fcvt_s_d", "fcvt s2, d3", "arm64.insn_fcvt_s_d(u8(2), u8(3))")
	add("fadd_d", "fadd d0, d1, d2", "arm64.insn_fadd(arm64.FP_TYPE_D, u8(0), u8(1), u8(2))")
	add("fadd_s", "fadd s3, s4, s5", "arm64.insn_fadd(arm64.FP_TYPE_S, u8(3), u8(4), u8(5))")
	add("fsub_d", "fsub d6, d7, d8", "arm64.insn_fsub(arm64.FP_TYPE_D, u8(6), u8(7), u8(8))")
	add("fsub_s", "fsub s9, s10, s11", "arm64.insn_fsub(arm64.FP_TYPE_S, u8(9), u8(10), u8(11))")
	add("fmul_d", "fmul d12, d13, d14", "arm64.insn_fmul(arm64.FP_TYPE_D, u8(12), u8(13), u8(14))")
	add("fmul_s", "fmul s15, s16, s17", "arm64.insn_fmul(arm64.FP_TYPE_S, u8(15), u8(16), u8(17))")
	add("fdiv_d", "fdiv d18, d19, d20", "arm64.insn_fdiv(arm64.FP_TYPE_D, u8(18), u8(19), u8(20))")
	add("fdiv_s", "fdiv s21, s22, s23", "arm64.insn_fdiv(arm64.FP_TYPE_S, u8(21), u8(22), u8(23))")
	add("fcmp_d_d", "fcmp d0, d1", "arm64.insn_fcmp(arm64.FP_TYPE_D, u8(0), u8(1))")
	add("fcmp_s_s", "fcmp s2, s3", "arm64.insn_fcmp(arm64.FP_TYPE_S, u8(2), u8(3))")
	add("fcmp_d_0", "fcmp d4, #0.0", "arm64.insn_fcmp_zero(arm64.FP_TYPE_D, u8(4))")
	add("fcmp_s_0", "fcmp s5, #0.0", "arm64.insn_fcmp_zero(arm64.FP_TYPE_S, u8(5))")
	add("fmov_d_x", "fmov d0, x1", "arm64.insn_fmov_to_fp(u8(1), u8(0), u8(1))")
	add("fmov_x_d", "fmov x2, d3", "arm64.insn_fmov_to_gp(u8(1), u8(2), u8(3))")
	add("fmov_s_w", "fmov s4, w5", "arm64.insn_fmov_to_fp(u8(0), u8(4), u8(5))")
	add("fmov_w_s", "fmov w6, s7", "arm64.insn_fmov_to_gp(u8(0), u8(6), u8(7))")
	add("fcvtzs_w_d", "fcvtzs w0, d1", "arm64.insn_fcvtzs(u8(0), arm64.FP_TYPE_D, u8(0), u8(1))")
	add("fcvtzs_x_d", "fcvtzs x2, d3", "arm64.insn_fcvtzs(u8(1), arm64.FP_TYPE_D, u8(2), u8(3))")
	add("fcvtzs_w_s", "fcvtzs w4, s5", "arm64.insn_fcvtzs(u8(0), arm64.FP_TYPE_S, u8(4), u8(5))")
	add("fcvtzu_x_d", "fcvtzu x6, d7", "arm64.insn_fcvtzu(u8(1), arm64.FP_TYPE_D, u8(6), u8(7))")
	add("fcvtzu_w_d", "fcvtzu w8, d9", "arm64.insn_fcvtzu(u8(0), arm64.FP_TYPE_D, u8(8), u8(9))")
	add("fcvtzu_x_s", "fcvtzu x10, s11", "arm64.insn_fcvtzu(u8(1), arm64.FP_TYPE_S, u8(10), u8(11))")
	add("ucvtf_d_x", "ucvtf d0, x1", "arm64.insn_ucvtf(u8(1), arm64.FP_TYPE_D, u8(0), u8(1))")
	add("ucvtf_s_x", "ucvtf s2, x3", "arm64.insn_ucvtf(u8(1), arm64.FP_TYPE_S, u8(2), u8(3))")
	add("ucvtf_d_w", "ucvtf d4, w5", "arm64.insn_ucvtf(u8(0), arm64.FP_TYPE_D, u8(4), u8(5))")
	add("scvtf_d_x", "scvtf d6, x7", "arm64.insn_scvtf(u8(1), arm64.FP_TYPE_D, u8(6), u8(7))")

	// 18. FP/SIMD Loads & Stores (uoff, register offset, pair — every census shape)
	add("ldr_d_sp", "ldr d0, [sp, #16]", "arm64.insn_ldr_d_uoff(u8(0), arm64.REG_SP, u16(2))")
	add("ldr_d_x", "ldr d1, [x2, #24]", "arm64.insn_ldr_d_uoff(u8(1), u8(2), u16(3))")
	add("ldr_d_reg", "ldr d3, [x4, w5, uxtw #3]", "arm64.insn_ldr_d_reg(u8(3), u8(4), u8(5), arm64.EXT_UXTW, u8(1))")
	add("ldr_q_sp", "ldr q0, [sp, #32]", "arm64.insn_ldr_q_uoff(u8(0), arm64.REG_SP, u16(2))")
	add("ldr_q_x_imm", "ldr q1, [x2, #48]", "arm64.insn_ldr_q_uoff(u8(1), u8(2), u16(3))")
	add("ldr_q_x", "ldr q2, [x3]", "arm64.insn_ldr_q_uoff(u8(2), u8(3), u16(0))")
	add("ldr_q_reg", "ldr q4, [x5, w6, uxtw]", "arm64.insn_ldr_q_reg(u8(4), u8(5), u8(6), arm64.EXT_UXTW, u8(0))")
	add("ldr_s_sp", "ldr s0, [sp, #12]", "arm64.insn_ldr_s_uoff(u8(0), arm64.REG_SP, u16(3))")
	add("ldr_s_x_imm", "ldr s1, [x2, #8]", "arm64.insn_ldr_s_uoff(u8(1), u8(2), u16(2))")
	add("ldr_s_x", "ldr s2, [x3]", "arm64.insn_ldr_s_uoff(u8(2), u8(3), u16(0))")
	add("ldr_s_reg", "ldr s4, [x5, w6, uxtw #2]", "arm64.insn_ldr_s_reg(u8(4), u8(5), u8(6), arm64.EXT_UXTW, u8(1))")
	add("str_d_sp", "str d0, [sp, #16]", "arm64.insn_str_d_uoff(u8(0), arm64.REG_SP, u16(2))")
	add("str_q_sp_imm", "str q1, [sp, #32]", "arm64.insn_str_q_uoff(u8(1), arm64.REG_SP, u16(2))")
	add("str_q_sp", "str q2, [sp]", "arm64.insn_str_q_uoff(u8(2), arm64.REG_SP, u16(0))")
	add("str_q_x_imm", "str q3, [x4, #16]", "arm64.insn_str_q_uoff(u8(3), u8(4), u16(1))")
	add("str_q_x", "str q5, [x6]", "arm64.insn_str_q_uoff(u8(5), u8(6), u16(0))")
	add("str_q_reg", "str q7, [x8, w9, uxtw]", "arm64.insn_str_q_reg(u8(7), u8(8), u8(9), arm64.EXT_UXTW, u8(0))")
	add("str_s_sp", "str s10, [sp, #4]", "arm64.insn_str_s_uoff(u8(10), arm64.REG_SP, u16(1))")
	add("str_s_reg", "str s11, [x12, w13, uxtw #2]", "arm64.insn_str_s_reg(u8(11), u8(12), u8(13), arm64.EXT_UXTW, u8(1))")
	add("ldp_d_sp", "ldp d8, d9, [sp, #16]", "arm64.insn_ldp_fp(arm64.LSFP_PAIR_D, u8(8), u8(9), arm64.REG_SP, u8(2))")
	add("stp_d_sp", "stp d8, d9, [sp, #16]", "arm64.insn_stp_fp(arm64.LSFP_PAIR_D, u8(8), u8(9), arm64.REG_SP, u8(2))")
	add("ldp_q_sp", "ldp q0, q1, [sp, #32]", "arm64.insn_ldp_fp(arm64.LSFP_PAIR_Q, u8(0), u8(1), arm64.REG_SP, u8(2))")
	add("stp_s_sp", "stp s2, s3, [sp, #8]", "arm64.insn_stp_fp(arm64.LSFP_PAIR_S, u8(2), u8(3), arm64.REG_SP, u8(2))")

	return cases
}

func regName(prefix string, num int) string {
	if num == 31 {
		return prefix + "zr"
	}
	return fmt.Sprintf("%s%d", prefix, num)
}

func TestISAArm64EncodeMatchesOakAssembler(t *testing.T) {
	cases := encodeTestCases()
	expected := make([]uint32, len(cases))
	for i, tc := range cases {
		expected[i] = assembleWord(t, tc.asmLine, tc.pc, tc.labels)
	}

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
  _ = putchar(c.Int(10))
}

check_case: (ins: isa.Insn): u32 {
  w: u32 = isa.encode(ins)
  assert(isa.decode(w) == isa.DecodeResult.Ok(ins))
  w
}

main: (): i32 {
`)
	for _, tc := range cases {
		expr := strings.ReplaceAll(tc.oakExpr, "arm64.", "isa.")
		fmt.Fprintf(&src, "  put_hex32(check_case(%s))\n", expr)
	}
	src.WriteString("  0\n}\n")

	out := runOakWithISA(t, src.String())
	lines := strings.Split(strings.TrimSpace(out), "\n")
	if len(lines) != len(cases) {
		t.Fatalf("got %d encoded words, want %d", len(lines), len(cases))
	}
	for i, line := range lines {
		got64, err := strconv.ParseUint(strings.TrimSpace(line), 16, 32)
		if err != nil {
			t.Fatalf("case %d (%s): parse hex %q: %v", i, cases[i].name, line, err)
		}
		got := uint32(got64)
		var gotLE, wantLE [4]byte
		binary.LittleEndian.PutUint32(gotLE[:], got)
		binary.LittleEndian.PutUint32(wantLE[:], expected[i])
		if gotLE != wantLE {
			t.Errorf("case %d (%s / %q): isa/arm64.encode = %08x (% x), asm.EncodeInstruction = %08x (% x)",
				i, cases[i].name, cases[i].asmLine, got, gotLE, expected[i], wantLE)
		}
	}
	t.Logf("isa/arm64 encode+decode matched Oak's assembler byte-for-byte on all %d instruction instances across all 43 classes", len(cases))
}

// ---- 3. E4a: Bridge against Oak's production verifier + negative mutation ---

func TestISAArm64BridgeAgainstProductionVerifier(t *testing.T) {
	type bridgeUnit struct {
		fnName string
		unit   string
	}
	units := []bridgeUnit{
		// 64-bit arithmetic & logic
		{"eval_add64", "eval_add64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  add x0, x0, x1\n  ret\n}\n"},
		{"eval_sub64", "eval_sub64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  sub x0, x0, x1\n  ret\n}\n"},
		{"eval_neg64", "eval_neg64: (b: u64) -> u64 = {\n  bind x0 = b\n  neg x0, x0\n  ret\n}\n"},
		{"eval_and64", "eval_and64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  and x0, x0, x1\n  ret\n}\n"},
		{"eval_bic64", "eval_bic64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  bic x0, x0, x1\n  ret\n}\n"},
		{"eval_orr64", "eval_orr64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  orr x0, x0, x1\n  ret\n}\n"},
		{"eval_orn64", "eval_orn64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  orn x0, x0, x1\n  ret\n}\n"},
		{"eval_mvn64", "eval_mvn64: (b: u64) -> u64 = {\n  bind x0 = b\n  mvn x0, x0\n  ret\n}\n"},
		{"eval_eor64", "eval_eor64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  eor x0, x0, x1\n  ret\n}\n"},
		{"eval_eon64", "eval_eon64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  eon x0, x0, x1\n  ret\n}\n"},
		// 64-bit variable shifts
		{"eval_lslv64", "eval_lslv64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  lsl x0, x0, x1\n  ret\n}\n"},
		{"eval_lsrv64", "eval_lsrv64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  lsr x0, x0, x1\n  ret\n}\n"},
		{"eval_asrv64", "eval_asrv64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  asr x0, x0, x1\n  ret\n}\n"},
		{"eval_rorv64", "eval_rorv64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  ror x0, x0, x1\n  ret\n}\n"},
		// 64-bit multiply & divide
		{"eval_mul64", "eval_mul64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  mul x0, x0, x1\n  ret\n}\n"},
		{"eval_madd64", "eval_madd64: (rn: u64, rm: u64, ra: u64) -> u64 = {\n  bind x0 = rn\n  bind x1 = rm\n  bind x2 = ra\n  madd x0, x0, x1, x2\n  ret\n}\n"},
		{"eval_msub64", "eval_msub64: (rn: u64, rm: u64, ra: u64) -> u64 = {\n  bind x0 = rn\n  bind x1 = rm\n  bind x2 = ra\n  msub x0, x0, x1, x2\n  ret\n}\n"},
		{"eval_mneg64", "eval_mneg64: (rn: u64, rm: u64) -> u64 = {\n  bind x0 = rn\n  bind x1 = rm\n  mneg x0, x0, x1\n  ret\n}\n"},
		{"eval_umaddl64", "eval_umaddl64: (rn: u32, rm: u32, ra: u64) -> u64 = {\n  bind w0 = rn\n  bind w1 = rm\n  bind x2 = ra\n  umaddl x0, w0, w1, x2\n  ret\n}\n"},
		{"eval_smaddl64", "eval_smaddl64: (rn: u32, rm: u32, ra: u64) -> u64 = {\n  bind w0 = rn\n  bind w1 = rm\n  bind x2 = ra\n  smaddl x0, w0, w1, x2\n  ret\n}\n"},
		{"eval_udiv64", "eval_udiv64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  cbz x1, zero\n  udiv x0, x0, x1\n  ret\nzero:\n  mov x0, xzr\n  ret\n}\n"},
		{"eval_sdiv64", "eval_sdiv64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber x9\n  cbz x1, zero\n  mov x9, #-9223372036854775808\n  cmp x0, x9\n  b.ne normal\n  cmp x1, #-1\n  b.eq ovf\nnormal:\n  sdiv x0, x0, x1\n  ret\novf:\n  mov x0, x9\n  ret\nzero:\n  mov x0, xzr\n  ret\n}\n"},
		{"eval_umulh64", "eval_umulh64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  umulh x0, x0, x1\n  ret\n}\n"},
		// 64-bit bit manipulation & sign/zero extend
		{"eval_rbit64", "eval_rbit64: (x: u64) -> u64 = {\n  bind x0 = x\n  rbit x0, x0\n  ret\n}\n"},
		{"eval_rev64", "eval_rev64: (x: u64) -> u64 = {\n  bind x0 = x\n  rev x0, x0\n  ret\n}\n"},
		{"eval_rev32_64", "eval_rev32_64: (x: u64) -> u64 = {\n  bind x0 = x\n  rev32 x0, x0\n  ret\n}\n"},
		{"eval_rev16_64", "eval_rev16_64: (x: u64) -> u64 = {\n  bind x0 = x\n  rev16 x0, x0\n  ret\n}\n"},
		{"eval_clz64", "eval_clz64: (x: u64) -> u64 = {\n  bind x0 = x\n  clz x0, x0\n  ret\n}\n"},
		{"eval_cls64", "eval_cls64: (x: u64) -> u64 = {\n  bind x0 = x\n  cls x0, x0\n  ret\n}\n"},
		{"eval_sxtb64", "eval_sxtb64: (x: u64) -> u64 = {\n  bind x0 = x\n  sxtb x0, w0\n  ret\n}\n"},
		{"eval_sxth64", "eval_sxth64: (x: u64) -> u64 = {\n  bind x0 = x\n  sxth x0, w0\n  ret\n}\n"},
		{"eval_sxtw64", "eval_sxtw64: (x: u64) -> u64 = {\n  bind x0 = x\n  sxtw x0, w0\n  ret\n}\n"},
		{"eval_uxtb64", "eval_uxtb64: (x: u64) -> u64 = {\n  bind x0 = x\n  uxtb w0, w0\n  ret\n}\n"},
		{"eval_uxth64", "eval_uxth64: (x: u64) -> u64 = {\n  bind x0 = x\n  uxth w0, w0\n  ret\n}\n"},
		// 64-bit conditional select
		{"eval_csel64", "eval_csel64: (a: u64, b: u64, take: Bool) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  bind w2 = take\n  cmp w2, #0\n  csel x0, x0, x1, ne\n  ret\n}\n"},
		{"eval_csinc64", "eval_csinc64: (a: u64, b: u64, take: Bool) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  bind w2 = take\n  cmp w2, #0\n  csinc x0, x0, x1, ne\n  ret\n}\n"},
		{"eval_csinv64", "eval_csinv64: (a: u64, b: u64, take: Bool) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  bind w2 = take\n  cmp w2, #0\n  csinv x0, x0, x1, ne\n  ret\n}\n"},
		{"eval_csneg64", "eval_csneg64: (a: u64, b: u64, take: Bool) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  bind w2 = take\n  cmp w2, #0\n  csneg x0, x0, x1, ne\n  ret\n}\n"},
		// 32-bit arithmetic, logic, shifts, mul/div, bit-ops, select, extend
		{"eval_add32", "eval_add32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  add w0, w0, w1\n  ret\n}\n"},
		{"eval_sub32", "eval_sub32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  sub w0, w0, w1\n  ret\n}\n"},
		{"eval_neg32", "eval_neg32: (b: u32) -> u32 = {\n  bind w0 = b\n  neg w0, w0\n  ret\n}\n"},
		{"eval_and32", "eval_and32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  and w0, w0, w1\n  ret\n}\n"},
		{"eval_bic32", "eval_bic32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  bic w0, w0, w1\n  ret\n}\n"},
		{"eval_orr32", "eval_orr32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  orr w0, w0, w1\n  ret\n}\n"},
		{"eval_orn32", "eval_orn32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  orn w0, w0, w1\n  ret\n}\n"},
		{"eval_mvn32", "eval_mvn32: (b: u32) -> u32 = {\n  bind w0 = b\n  mvn w0, w0\n  ret\n}\n"},
		{"eval_eor32", "eval_eor32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  eor w0, w0, w1\n  ret\n}\n"},
		{"eval_eon32", "eval_eon32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  eon w0, w0, w1\n  ret\n}\n"},
		{"eval_lslv32", "eval_lslv32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  lsl w0, w0, w1\n  ret\n}\n"},
		{"eval_lsrv32", "eval_lsrv32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  lsr w0, w0, w1\n  ret\n}\n"},
		{"eval_asrv32", "eval_asrv32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  asr w0, w0, w1\n  ret\n}\n"},
		{"eval_rorv32", "eval_rorv32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  ror w0, w0, w1\n  ret\n}\n"},
		{"eval_mul32", "eval_mul32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  mul w0, w0, w1\n  ret\n}\n"},
		{"eval_madd32", "eval_madd32: (rn: u32, rm: u32, ra: u32) -> u32 = {\n  bind w0 = rn\n  bind w1 = rm\n  bind w2 = ra\n  madd w0, w0, w1, w2\n  ret\n}\n"},
		{"eval_msub32", "eval_msub32: (rn: u32, rm: u32, ra: u32) -> u32 = {\n  bind w0 = rn\n  bind w1 = rm\n  bind w2 = ra\n  msub w0, w0, w1, w2\n  ret\n}\n"},
		{"eval_mneg32", "eval_mneg32: (rn: u32, rm: u32) -> u32 = {\n  bind w0 = rn\n  bind w1 = rm\n  mneg w0, w0, w1\n  ret\n}\n"},
		{"eval_udiv32", "eval_udiv32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  cbz w1, zero\n  udiv w0, w0, w1\n  ret\nzero:\n  mov w0, wzr\n  ret\n}\n"},
		{"eval_sdiv32", "eval_sdiv32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  clobber w9\n  cbz w1, zero\n  mov w9, #0x80000000\n  cmp w0, w9\n  b.ne normal\n  mov w9, #0xFFFFFFFF\n  cmp w1, w9\n  b.eq ovf\nnormal:\n  sdiv w0, w0, w1\n  ret\novf:\n  mov w0, #0x80000000\n  ret\nzero:\n  mov w0, wzr\n  ret\n}\n"},
		{"eval_rbit32", "eval_rbit32: (x: u32) -> u32 = {\n  bind w0 = x\n  rbit w0, w0\n  ret\n}\n"},
		{"eval_rev32", "eval_rev32: (x: u32) -> u32 = {\n  bind w0 = x\n  rev w0, w0\n  ret\n}\n"},
		{"eval_rev16_32", "eval_rev16_32: (x: u32) -> u32 = {\n  bind w0 = x\n  rev16 w0, w0\n  ret\n}\n"},
		{"eval_clz32", "eval_clz32: (x: u32) -> u32 = {\n  bind w0 = x\n  clz w0, w0\n  ret\n}\n"},
		{"eval_cls32", "eval_cls32: (x: u32) -> u32 = {\n  bind w0 = x\n  cls w0, w0\n  ret\n}\n"},
		{"eval_csel32", "eval_csel32: (a: u32, b: u32, take: Bool) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  bind w2 = take\n  cmp w2, #0\n  csel w0, w0, w1, ne\n  ret\n}\n"},
		{"eval_csinc32", "eval_csinc32: (a: u32, b: u32, take: Bool) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  bind w2 = take\n  cmp w2, #0\n  csinc w0, w0, w1, ne\n  ret\n}\n"},
		{"eval_csinv32", "eval_csinv32: (a: u32, b: u32, take: Bool) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  bind w2 = take\n  cmp w2, #0\n  csinv w0, w0, w1, ne\n  ret\n}\n"},
		{"eval_csneg32", "eval_csneg32: (a: u32, b: u32, take: Bool) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  bind w2 = take\n  cmp w2, #0\n  csneg w0, w0, w1, ne\n  ret\n}\n"},
		{"eval_sxtb32", "eval_sxtb32: (x: u32) -> u32 = {\n  bind w0 = x\n  sxtb w0, w0\n  ret\n}\n"},
		{"eval_sxth32", "eval_sxth32: (x: u32) -> u32 = {\n  bind w0 = x\n  sxth w0, w0\n  ret\n}\n"},
		{"eval_uxtb32", "eval_uxtb32: (x: u32) -> u32 = {\n  bind w0 = x\n  uxtb w0, w0\n  ret\n}\n"},
		{"eval_uxth32", "eval_uxth32: (x: u32) -> u32 = {\n  bind w0 = x\n  uxth w0, w0\n  ret\n}\n"},
	}

	var combined strings.Builder
	for _, u := range units {
		combined.WriteString(u.unit)
		combined.WriteByte('\n')
	}

	// Build a temporary copy of isa/arm64 with a small entry point reaching
	// the bridged units so WithVerifiedProfile()+WithEntryReachable() enforces
	// VerdictProven on every bridged model function without trying to natively
	// lower the full ADT decoder/stepper.
	bridgeDir := t.TempDir()
	for _, fname := range []string{"oak.mod", "state.oak", "encode.oak", "decode.oak", "step.oak", "fp_neon.oak"} {
		data, err := os.ReadFile(fname)
		if err != nil {
			t.Fatalf("read %s: %v", fname, err)
		}
		if err := os.WriteFile(filepath.Join(bridgeDir, fname), data, 0o644); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.WriteFile(filepath.Join(bridgeDir, "bridge_entry.oak"), []byte("package arm64\nmain: (): i32 = 0\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	darwinArm64 := target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}
	model, err := compiler.New().
		WithPackageDir(bridgeDir).
		WithAsmUnit("e4a_bridge.arm64.oakasm", combined.String()).
		WithTarget(darwinArm64).
		WithNativeAsm().
		WithVerifiedProfile().
		WithEntryReachable().
		Check().
		Get()
	if err != nil {
		t.Fatalf("E4a bridge check failed: %v", err)
	}
	for _, u := range units {
		v, ok := model.NativeVerdicts[u.fnName]
		if !ok {
			t.Errorf("%s: missing verdict in NativeVerdicts", u.fnName)
			continue
		}
		if v.Kind != asm.VerdictProven {
			t.Errorf("%s: verdict=%s (%s), want proven", u.fnName, v.Kind, v.Message)
		}
	}

	// Negative mutation test (load-bearing check): flip one operator/bit in step.oak
	// via an in-memory overlay and assert Oak's production verifier rejects them
	// with a mismatch!
	stepAbs := filepath.Join(bridgeDir, "step.oak")
	origStepBytes, err := os.ReadFile(stepAbs)
	if err != nil {
		t.Fatal(err)
	}
	origStep := string(origStepBytes)
	mutations := []struct {
		name string
		old  string
		mut  string
		unit string
	}{
		{
			name: "eval_add64_op_flip",
			old:  "pub eval_add64: (a: u64, b: u64): u64 = a + b",
			mut:  "pub eval_add64: (a: u64, b: u64): u64 = a - b",
			unit: units[0].unit,
		},
		{
			name: "eval_csinc64_const_flip",
			old:  "pub eval_csinc64: (a: u64, b: u64, take: Bool): u64 = take ? a | (b + u64(1))",
			mut:  "pub eval_csinc64: (a: u64, b: u64, take: Bool): u64 = take ? a | (b + u64(2))",
			unit: "eval_csinc64: (a: u64, b: u64, take: Bool) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  bind w2 = take\n  cmp w2, #0\n  csinc x0, x0, x1, ne\n  ret\n}\n",
		},
		{
			name: "eval_sxtb64_bit_flip",
			old:  "pub eval_sxtb64: (x: u64): u64 = ((x & u64(0xFF)) ^ u64(0x80)) - u64(0x80)",
			mut:  "pub eval_sxtb64: (x: u64): u64 = ((x & u64(0xFF)) ^ u64(0x40)) - u64(0x40)",
			unit: "eval_sxtb64: (x: u64) -> u64 = {\n  bind x0 = x\n  sxtb x0, w0\n  ret\n}\n",
		},
	}
	for _, m := range mutations {
		if !strings.Contains(origStep, m.old) {
			t.Fatalf("mutation %s: could not locate %q in step.oak", m.name, m.old)
		}
		mutated := strings.Replace(origStep, m.old, m.mut, 1)
		_, err := compiler.New().
			WithPackageDir(bridgeDir).
			WithOverlay(map[string]string{stepAbs: mutated}).
			WithAsmUnit(m.name+".arm64.oakasm", m.unit).
			WithTarget(darwinArm64).
			WithNativeAsm().
			WithVerifiedProfile().
			WithEntryReachable().
			Check().
			Get()
		if err == nil || !strings.Contains(err.Error(), "disagrees with its Oak body") {
			t.Errorf("negative mutation %s: expected VerdictMismatch rejection, got err=%v", m.name, err)
		}
	}

	// Direct unguarded UDIV/SDIV edge-case verification (#1317: no cbz, no ovf branch!)
	// via asm.Verify with step.oak's eval_{u,s}div{64,32} in fn.Callees!
	spec, err := Model()
	if err != nil {
		t.Fatalf("Model(): %v", err)
	}
	divEdges := []struct {
		name string
		decl string
		asm  string
	}{
		{"bridge_udiv64_div0", "bridge_udiv64_div0: (): u64 = eval_udiv64(u64(0x8000000000000000), u64(0))",
			"bridge_udiv64_div0: () -> u64 = {\n  clobber x1\n  mov x0, #-9223372036854775808\n  mov x1, #0\n  udiv x0, x0, x1\n  ret\n}\n"},
		{"bridge_udiv32_div0", "bridge_udiv32_div0: (): u32 = eval_udiv32(u32(0x80000000), u32(0))",
			"bridge_udiv32_div0: () -> u32 = {\n  clobber x1\n  mov w0, #0x80000000\n  mov w1, #0\n  udiv w0, w0, w1\n  ret\n}\n"},
		{"bridge_sdiv64_div0", "bridge_sdiv64_div0: (): u64 = eval_sdiv64(u64(0x8000000000000000), u64(0))",
			"bridge_sdiv64_div0: () -> u64 = {\n  clobber x1\n  mov x0, #-9223372036854775808\n  mov x1, #0\n  sdiv x0, x0, x1\n  ret\n}\n"},
		{"bridge_sdiv64_intmin_neg1", "bridge_sdiv64_intmin_neg1: (): u64 = eval_sdiv64(u64(0x8000000000000000), u64(0xFFFFFFFFFFFFFFFF))",
			"bridge_sdiv64_intmin_neg1: () -> u64 = {\n  clobber x1\n  mov x0, #-9223372036854775808\n  mov x1, #-1\n  sdiv x0, x0, x1\n  ret\n}\n"},
		{"bridge_sdiv32_div0", "bridge_sdiv32_div0: (): u32 = eval_sdiv32(u32(0x80000000), u32(0))",
			"bridge_sdiv32_div0: () -> u32 = {\n  clobber x1\n  mov w0, #0x80000000\n  mov w1, #0\n  sdiv w0, w0, w1\n  ret\n}\n"},
		{"bridge_sdiv32_intmin_neg1", "bridge_sdiv32_intmin_neg1: (): u32 = eval_sdiv32(u32(0x80000000), u32(0xFFFFFFFF))",
			"bridge_sdiv32_intmin_neg1: () -> u32 = {\n  clobber x1\n  mov w0, #0x80000000\n  mov w1, #0xFFFFFFFF\n  sdiv w0, w0, w1\n  ret\n}\n"},
	}
	for _, de := range divEdges {
		fn, _ := encodeAsmSnippet(t, de.asm)
		fn.Callees = spec.Funcs
		sig := parseE5OakSig(t, strings.Split(de.decl, " = ")[0])
		tree, err := compiler.New().WithSource("de.oak", de.decl+"\n").Parse().Get()
		if err != nil {
			t.Fatalf("parse %s: %v", de.name, err)
		}
		sig.Body = tree.Root.Statements[0].(*ast.FunctionStatement).Body
		v := asm.Verify(fn, sig, sig.Body)
		if v.Kind != asm.VerdictProven {
			t.Errorf("%s: verdict=%s (%s), want proven", de.name, v.Kind, v.Message)
		}
	}
	// Negative mutations at b == 0 and INT_MIN / -1 MUST produce VerdictMismatch!
	for _, dm := range []struct {
		name string
		old  string
		mut  string
		idx  int
	}{
		{
			name: "eval_udiv64_div0_wrong",
			old:  "pub eval_udiv64: (a: u64, b: u64): u64 = b == u64(0) ? u64(0) | a / b",
			mut:  "pub eval_udiv64: (a: u64, b: u64): u64 = b == u64(0) ? u64(1) | a / b",
			idx:  0,
		},
		{
			name: "eval_sdiv64_intmin_neg1_wrong",
			old:  "b == u64(0) ? u64(0) | (a == min64 && b == neg1 ? min64 | u64_bits_i64(i64_bits_u64(a) / i64_bits_u64(b)))",
			mut:  "b == u64(0) ? u64(0) | (a == min64 && b == neg1 ? u64(0) | u64_bits_i64(i64_bits_u64(a) / i64_bits_u64(b)))",
			idx:  3,
		},
	} {
		mutSources := EmbeddedSources()
		mutSources["step.oak"] = strings.Replace(mutSources["step.oak"], dm.old, dm.mut, 1)
		mutSpec, err := ParseSpec(mutSources)
		if err != nil {
			t.Fatalf("ParseSpec(%s): %v", dm.name, err)
		}
		de := divEdges[dm.idx]
		fn, _ := encodeAsmSnippet(t, de.asm)
		fn.Callees = mutSpec.Funcs
		tree, err := compiler.New().WithSource("de.oak", de.decl+"\n").Parse().Get()
		if err != nil {
			t.Fatalf("parse %s: %v", de.name, err)
		}
		sig := tree.Root.Statements[0].(*ast.FunctionStatement)
		if v := asm.Verify(fn, sig, sig.Body); v.Kind != asm.VerdictMismatch {
			t.Errorf("negative div mutation %s: got %s (%s), want VerdictMismatch", dm.name, v.Kind, v.Message)
		}
	}
	t.Logf("E4a production verifier bridge: %d/%d scalar/bitwise/shift/mul/div/select/extend units + %d/%d direct unguarded UDIV/SDIV edge units VerdictProven (+ %d/%d negative mutations rejected as VerdictMismatch)",
		len(units), len(units), len(divEdges), len(divEdges), len(mutations)+2, len(mutations)+2)
}

// ---- 4. E4b: Encoded machine bytes decoded & stepped by isa/arm64 -----------

func TestISAArm64EncodedBytesMatchModel(t *testing.T) {
	type encodedFunc struct {
		name      string
		asmDecl   string
		asmBody   string
		oakParams string
		oakSetup  string
		oakWant   string
		oakRead   string
		oakGuard  string
		concrete  string
	}

	funcs := []encodedFunc{
		{
			name:      "add_sub",
			asmDecl:   "add_sub: (a: u64, b: u64) -> u64",
			asmBody:   "  bind x0 = a\n  bind x1 = b\n  clobber x2, x3\n  add x2, x0, x1\n  sub x3, x0, x1\n  eor x0, x2, x3, lsr #3\n  add x0, x0, #7\n  ret\n",
			oakParams: "a: u64, b: u64",
			oakSetup:  "arm64.write_x(arm64.write_x(arm64.zero_state(), u8(0), a), u8(1), b)",
			oakWant:   "((a + b) ^ ((a - b) >> u64(3))) + u64(7)",
			oakRead:   "arm64.read_x(st, u8(0))",
			concrete:  "assert(run_add_sub(u64(100), u64(37)) == (((u64(100) + u64(37)) ^ ((u64(100) - u64(37)) >> u64(3))) + u64(7)))\n  assert(run_add_sub(u64(0), u64(0xFFFFFFFFFFFFFFFF)) == (((u64(0) + u64(0xFFFFFFFFFFFFFFFF)) ^ ((u64(0) - u64(0xFFFFFFFFFFFFFFFF)) >> u64(3))) + u64(7)))",
		},
		{
			name:      "max_u64",
			asmDecl:   "max_u64: (a: u64, b: u64) -> u64",
			asmBody:   "  bind x0 = a\n  bind x1 = b\n  cmp x0, x1\n  csel x0, x0, x1, hi\n  ret\n",
			oakParams: "a: u64, b: u64",
			oakSetup:  "arm64.write_x(arm64.write_x(arm64.zero_state(), u8(0), a), u8(1), b)",
			oakWant:   "a > b ? a | b",
			oakRead:   "arm64.read_x(st, u8(0))",
			concrete:  "assert(run_max_u64(u64(5), u64(99)) == u64(99))\n  assert(run_max_u64(u64(0x8000000000000000), u64(42)) == u64(0x8000000000000000))",
		},
		{
			name:      "clamp_u32",
			asmDecl:   "clamp_u32: (v: u32, lo: u32, hi: u32) -> u32",
			asmBody:   "  bind w0 = v\n  bind w1 = lo\n  bind w2 = hi\n  cmp w0, w1\n  csel w0, w1, w0, lo\n  cmp w0, w2\n  csel w0, w2, w0, hi\n  ret\n",
			oakParams: "v: u32, lo: u32, hi: u32",
			oakSetup:  "arm64.write_w(arm64.write_w(arm64.write_w(arm64.zero_state(), u8(0), v), u8(1), lo), u8(2), hi)",
			oakWant:   "v < lo ? lo | (v > hi ? hi | v)",
			oakRead:   "arm64.read_w(st, u8(0))",
			oakGuard:  "lo > hi || ",
			concrete:  "assert(run_clamp_u32(u32(3), u32(10), u32(20)) == u32(10))\n  assert(run_clamp_u32(u32(15), u32(10), u32(20)) == u32(15))\n  assert(run_clamp_u32(u32(99), u32(10), u32(20)) == u32(20))",
		},
		{
			name:      "popcount_step",
			asmDecl:   "popcount_step: (x: u32) -> u32",
			asmBody:   "  bind w0 = x\n  clobber w1\n  lsr w1, w0, #1\n  and w1, w1, #0x55555555\n  sub w0, w0, w1\n  ret\n",
			oakParams: "x: u32",
			oakSetup:  "arm64.write_w(arm64.zero_state(), u8(0), x)",
			oakWant:   "x - ((x >> u32(1)) & u32(0x55555555))",
			oakRead:   "arm64.read_w(st, u8(0))",
			concrete:  "assert(run_popcount_step(u32(0xFFFFFFFF)) == u32(0xAAAAAAAA))\n  assert(run_popcount_step(u32(0x12345678)) == (u32(0x12345678) - ((u32(0x12345678) >> u32(1)) & u32(0x55555555))))",
		},
		{
			name:      "abs_i64",
			asmDecl:   "abs_i64: (x: u64) -> u64",
			asmBody:   "  bind x0 = x\n  cmp x0, #0\n  cneg x0, x0, lt\n  ret\n",
			oakParams: "x: u64",
			oakSetup:  "arm64.write_x(arm64.zero_state(), u8(0), x)",
			oakWant:   "i64_bits_u64(x) < i64(0) ? (u64(0) - x) | x",
			oakRead:   "arm64.read_x(st, u8(0))",
			concrete:  "assert(run_abs_i64(u64(0xFFFFFFFFFFFFFFD6)) == u64(42))\n  assert(run_abs_i64(u64(0x8000000000000000)) == u64(0x8000000000000000))\n  assert(run_abs_i64(u64(77)) == u64(77))",
		},
	}

	// Assemble each function with Oak's assembler to obtain literal 32-bit machine words.
	var oakSrc strings.Builder
	oakSrc.WriteString("package main\nisa := import(\"github.com/sckelemen/oak/isa/arm64\")\n\n")
	totalWords := 0
	for _, fn := range funcs {
		unit, errs := asm.ParseUnit(fn.name+".arm64.oakasm", fn.asmDecl+" = {\n"+fn.asmBody+"}\n")
		if len(errs) != 0 {
			t.Fatalf("%s: ParseUnit: %v", fn.name, errs)
		}
		raw, relocs, err := asm.EncodeFunction(unit.Functions[0])
		if err != nil {
			t.Fatalf("%s: EncodeFunction: %v", fn.name, err)
		}
		if len(relocs) != 0 {
			t.Fatalf("%s: unexpected relocations: %v", fn.name, relocs)
		}
		if len(raw)%4 != 0 || len(raw) < 8 {
			t.Fatalf("%s: unexpected encoded byte length %d", fn.name, len(raw))
		}
		// Exclude the trailing `ret` word when stepping the straight-line body,
		// and verify the trailing word decodes as `RET X30`.
		nWords := len(raw) / 4
		retWord := binary.LittleEndian.Uint32(raw[(nWords-1)*4:])
		if retWord != 0xD65F03C0 {
			t.Fatalf("%s: final word = %#08x, want RET (0xd65f03c0)", fn.name, retWord)
		}
		retType := "u64"
		if strings.Contains(fn.oakRead, "read_w") {
			retType = "u32"
		}
		setup := strings.ReplaceAll(fn.oakSetup, "arm64.", "isa.")
		read := strings.ReplaceAll(fn.oakRead, "arm64.", "isa.")
		fmt.Fprintf(&oakSrc, "run_%s: (%s): %s {\n  st: isa.State = %s\n", fn.name, fn.oakParams, retType, setup)
		for wi := 0; wi < nWords-1; wi++ {
			w := binary.LittleEndian.Uint32(raw[wi*4:])
			fmt.Fprintf(&oakSrc, "  st = isa.step_word_or_keep(st, u32(0x%08X))\n", w)
			totalWords++
		}
		fmt.Fprintf(&oakSrc, "  %s\n}\n\n", read)
		fmt.Fprintf(&oakSrc, "e4b_%s_equiv: theorem (%s) {\n  %srun_%s(%s) == (%s)\n}\n\n",
			fn.name, fn.oakParams, fn.oakGuard, fn.name, paramNamesOnly(fn.oakParams), fn.oakWant)
	}
	oakSrc.WriteString("main: (): i32 {\n")
	for _, fn := range funcs {
		fmt.Fprintf(&oakSrc, "  %s\n", fn.concrete)
	}
	oakSrc.WriteString("  0\n}\n")

	// 1. Prove E4b equivalence directly via `oak prove` over the literal encoded bytes!
	isaDir, err := filepath.Abs(".")
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	oakMod := fmt.Sprintf("module test.local/e4b\noak 0.1.0\nrequire github.com/sckelemen/oak/isa/arm64 v0.1.0\nreplace github.com/sckelemen/oak/isa/arm64 => %s\n", isaDir)
	if err := os.WriteFile(filepath.Join(dir, "oak.mod"), []byte(oakMod), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(oakSrc.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	model, err := compiler.New().
		WithPackageDir(dir).
		WithReplace("github.com/sckelemen/oak/isa/arm64", isaDir).
		WithSyntaxRewrite(prove.Obligations).
		Check().
		Get()
	if err != nil {
		t.Fatalf("E4b package check failed: %v", err)
	}
	results, err := prove.Theorems(model, 0)
	if err != nil {
		t.Fatalf("E4b prove.Theorems failed: %v", err)
	}
	provenNames := map[string]bool{}
	for _, r := range results {
		if !strings.HasPrefix(r.Name, "e4b_") {
			continue
		}
		if r.Status != prove.Decided {
			t.Errorf("E4b theorem %s: status=%s (%s), want decided", r.Name, r.Status, r.Detail)
		}
		provenNames[r.Name] = true
	}
	for _, fn := range funcs {
		if !provenNames["e4b_"+fn.name+"_equiv"] {
			t.Errorf("missing E4b theorem for %s", fn.name)
		}
	}

	// 2. Also compile and execute the concrete harness to confirm runtime execution agrees!
	_ = runOakWithISA(t, oakSrc.String())

	// 3. Negative E4b check: flipping 1 bit in an encoded machine word (`add` -> `sub`, bit 30)
	// MUST turn the theorem from Decided to Refuted!
	badSrc := strings.Replace(oakSrc.String(), "u32(0x8B010002)", "u32(0xCB010002)", 1)
	if badSrc == oakSrc.String() {
		t.Fatal("expected to flip 1 bit in encoded add x2, x0, x1 word (0x8B010002)")
	}
	if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(badSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	badModel, err := compiler.New().
		WithPackageDir(dir).
		WithReplace("github.com/sckelemen/oak/isa/arm64", isaDir).
		WithSyntaxRewrite(prove.Obligations).
		Check().
		Get()
	if err != nil {
		t.Fatalf("E4b negative check failed: %v", err)
	}
	badResults, err := prove.Theorems(badModel, 0)
	if err != nil {
		t.Fatalf("E4b negative prove failed: %v", err)
	}
	refuted := false
	for _, r := range badResults {
		if r.Name == "e4b_add_sub_equiv" && r.Status == prove.Refuted {
			refuted = true
		}
	}
	if !refuted {
		t.Fatalf("flipping 1 bit in encoded machine word did not refute e4b_add_sub_equiv: %+v", badResults)
	}

	t.Logf("E4b encoded-bytes verification: %d/%d multi-instruction functions (%d machine words) proven by oak prove & executed cleanly; 1-bit encoding flip refuted",
		len(funcs), len(funcs), totalWords)
}

func paramNamesOnly(params string) string {
	var names []string
	for _, p := range strings.Split(params, ",") {
		name := strings.TrimSpace(strings.Split(p, ":")[0])
		if name != "" {
			names = append(names, name)
		}
	}
	return strings.Join(names, ", ")
}

// ---- 5. Census coverage report against darwin-arm64.txt & linux-arm64.txt ---

// instantiateCensusForm synthesizes concrete A64 assembly instruction(s) for any
// form in asm/census/{darwin,linux}-arm64.txt so TestISAArm64CensusCoverageReport
// can assemble every single census form via asm.EncodeInstruction and mechanically
// verify that isa/arm64.decode + isa/arm64.encode round-trip 100% of them.
func instantiateCensusForm(form census.Form) []string {
	mn := form.Mnemonic
	if mn == "adrl" {
		return []string{"adrp x0, ext_sym", "add x0, x0, :lo12:ext_sym"}
	}
	if mn == "ret" {
		return []string{"ret"}
	}
	if mn == "b.cond" {
		return []string{"b.eq L"}
	}
	if mn == "dmb" {
		return []string{"dmb " + form.Operands}
	}
	// Split top-level comma-separated operand tokens (preserving `[...]` and `{...}`).
	var toks []string
	depth := 0
	start := 0
	for i := 0; i < len(form.Operands); i++ {
		switch form.Operands[i] {
		case '[', '{':
			depth++
		case ']', '}':
			depth--
		case ',':
			if depth == 0 {
				toks = append(toks, strings.TrimSpace(form.Operands[start:i]))
				start = i + 1
			}
		}
	}
	if tail := strings.TrimSpace(form.Operands[start:]); tail != "" {
		toks = append(toks, tail)
	}
	// Determine access scale for memory register-offset shifts.
	memShift := func(firstTok string) int {
		switch mn {
		case "ldrb", "strb":
			return 0
		case "ldrh", "strh":
			return 1
		}
		switch firstTok {
		case "w", "wzr", "s":
			return 2
		case "x", "xzr", "d":
			return 3
		case "q":
			return 4
		}
		return 2
	}
	firstTok := ""
	if len(toks) > 0 {
		firstTok = toks[0]
	}
	rendered := make([]string, len(toks))
	for i, tok := range toks {
		r := i + 1
		if i == 0 {
			r = 0
		}
		switch {
		case tok == "x":
			rendered[i] = fmt.Sprintf("x%d", r)
		case tok == "w":
			rendered[i] = fmt.Sprintf("w%d", r)
		case tok == "sp":
			rendered[i] = "sp"
		case tok == "xzr" || tok == "wzr":
			rendered[i] = tok
		case tok == "b" || tok == "h" || tok == "s" || tok == "d" || tok == "q":
			rendered[i] = fmt.Sprintf("%s%d", tok, r)
		case strings.HasPrefix(tok, "v.") && strings.HasSuffix(tok, "[i]"):
			elem := strings.TrimSuffix(strings.TrimPrefix(tok, "v."), "[i]")
			rendered[i] = fmt.Sprintf("v%d.%s[1]", r, elem)
		case strings.HasPrefix(tok, "v."):
			arr := strings.TrimPrefix(tok, "v.")
			rendered[i] = fmt.Sprintf("v%d.%s", r, arr)
		case strings.HasPrefix(tok, "{v.") && strings.HasSuffix(tok, "}"):
			arr := strings.TrimSuffix(strings.TrimPrefix(tok, "{v."), "}")
			rendered[i] = fmt.Sprintf("{v%d.%s}", r, arr)
		case tok == "#imm":
			switch mn {
			case "brk", "svc", "movi", "and", "orr", "eor", "lsl", "lsr", "ror", "sshr", "ushr", "ext", "tbz", "tbnz", "ccmp":
				rendered[i] = "#3"
			case "add", "sub":
				rendered[i] = "#16"
			default:
				rendered[i] = "#7"
			}
		case tok == "#imm lsl #s":
			if mn == "movz" || mn == "movk" {
				rendered[i] = "#0x1234, lsl #16"
			} else {
				rendered[i] = "#1, lsl #12"
			}
		case strings.HasSuffix(tok, " lsl #s"):
			p := strings.TrimSuffix(tok, " lsl #s")
			rendered[i] = fmt.Sprintf("%s%d, lsl #3", p, r)
		case strings.HasSuffix(tok, " lsr #s"):
			p := strings.TrimSuffix(tok, " lsr #s")
			rendered[i] = fmt.Sprintf("%s%d, lsr #3", p, r)
		case tok == "w uxtw":
			rendered[i] = fmt.Sprintf("w%d, uxtw", r)
		case tok == "w uxtw #s":
			rendered[i] = fmt.Sprintf("w%d, uxtw #2", r)
		case tok == ":lo12:sym":
			rendered[i] = ":lo12:ext_sym"
		case tok == "label":
			rendered[i] = "L"
		case tok == "sym":
			rendered[i] = "ext_sym"
		case tok == "cond":
			rendered[i] = "eq"
		case strings.HasPrefix(tok, "["):
			base := "x5"
			if strings.HasPrefix(tok, "[sp") {
				base = "sp"
			}
			switch {
			case strings.HasSuffix(tok, ", #imm]!"):
				rendered[i] = fmt.Sprintf("[%s, #-16]!", base)
			case strings.HasSuffix(tok, "], #imm"):
				rendered[i] = fmt.Sprintf("[%s], #16", base)
			case strings.Contains(tok, ", #imm]"):
				rendered[i] = fmt.Sprintf("[%s, #16]", base)
			case strings.Contains(tok, ", w, uxtw #s]"):
				rendered[i] = fmt.Sprintf("[%s, w6, uxtw #%d]", base, memShift(firstTok))
			case strings.Contains(tok, ", w, uxtw]"):
				rendered[i] = fmt.Sprintf("[%s, w6, uxtw]", base)
			default:
				rendered[i] = fmt.Sprintf("[%s]", base)
			}
		default:
			rendered[i] = tok
		}
	}
	return []string{mn + " " + strings.Join(rendered, ", ")}
}

func TestISAArm64CensusCoverageReport(t *testing.T) {
	type formCheck struct {
		target string
		form   census.Form
		words  []uint32
	}
	var allChecks []formCheck
	var allWords []uint32

	labels := map[string]int64{"L": 16}
	targetMeta := []struct {
		label         string
		path          string
		wantMnemonics int
		wantForms     int
	}{
		{"darwin/arm64", filepath.Join("..", "..", "asm", "census", "darwin-arm64.txt"), 88, 260},
		{"linux/arm64", filepath.Join("..", "..", "asm", "census", "linux-arm64.txt"), 89, 261},
	}

	type targetSummary struct {
		label         string
		allMn         map[string]bool
		lines         []census.Line
		totalWeighted int
		startIdx      int
		endIdx        int
	}
	var summaries []targetSummary

	for _, tm := range targetMeta {
		raw, err := os.ReadFile(tm.path)
		if err != nil {
			t.Fatalf("read %s: %v", tm.path, err)
		}
		lines, err := census.Parse(tm.path, raw)
		if err != nil {
			t.Fatalf("parse %s: %v", tm.path, err)
		}
		allMn := map[string]bool{}
		totalWeighted := 0
		startIdx := len(allChecks)
		for _, l := range lines {
			allMn[l.Form.Mnemonic] = true
			totalWeighted += l.Count
			asmLines := instantiateCensusForm(l.Form)
			var words []uint32
			for _, al := range asmLines {
				words = append(words, assembleWord(t, al, 0, labels))
			}
			allChecks = append(allChecks, formCheck{target: tm.label, form: l.Form, words: words})
			allWords = append(allWords, words...)
		}
		summaries = append(summaries, targetSummary{
			label:         tm.label,
			allMn:         allMn,
			lines:         lines,
			totalWeighted: totalWeighted,
			startIdx:      startIdx,
			endIdx:        len(allChecks),
		})
	}

	// Run our compiled isa/arm64 decode + encode on EVERY SINGLE assembled census-form word!
	var src strings.Builder
	src.WriteString(`package main
isa := import("github.com/sckelemen/oak/isa/arm64")

putchar: (ch: c.Int): c.Int = c.extern("putchar")

check_word: (w: u32): () {
  isa.decode(w) ?
  | .Ok(ins) => {
      ok: Bool = isa.encode(ins) == w
      _ = putchar(c.Int(ok ? 49 | 48))
      _ = putchar(c.Int(10))
    }
  | .Unknown => {
      _ = putchar(c.Int(48))
      _ = putchar(c.Int(10))
    }
}

main: (): i32 {
`)
	for _, w := range allWords {
		fmt.Fprintf(&src, "  check_word(u32(0x%08X))\n", w)
	}
	src.WriteString("  0\n}\n")

	out := runOakWithISA(t, src.String())
	resultLines := strings.Split(strings.TrimSpace(out), "\n")
	if len(resultLines) != len(allWords) {
		t.Fatalf("decoded %d words, want %d", len(resultLines), len(allWords))
	}

	wordCursor := 0
	for si, sum := range summaries {
		modeledMn := map[string]bool{}
		modeledForms := 0
		modeledWeighted := 0
		var unmodeledForms []string
		for ci := sum.startIdx; ci < sum.endIdx; ci++ {
			fc := allChecks[ci]
			formOK := true
			for _, w := range fc.words {
				if strings.TrimSpace(resultLines[wordCursor]) != "1" {
					formOK = false
					t.Errorf("%s census form %q failed isa/arm64 decode+encode round-trip (word=%#08x)", sum.label, fc.form, w)
				}
				wordCursor++
			}
			if formOK {
				modeledMn[fc.form.Mnemonic] = true
				modeledForms++
				modeledWeighted += sum.lines[ci-sum.startIdx].Count
			} else {
				unmodeledForms = append(unmodeledForms, fc.form.String())
			}
		}
		pctWeighted := 100.0 * float64(modeledWeighted) / float64(sum.totalWeighted)
		t.Logf("%s census: modeled %d/%d mnemonics (%.2f%%), %d/%d forms (%.2f%%, %.2f%% of %d emitted occurrences); unmodeled: %d",
			sum.label, len(modeledMn), len(sum.allMn), 100.0*float64(len(modeledMn))/float64(len(sum.allMn)),
			modeledForms, len(sum.lines), 100.0*float64(modeledForms)/float64(len(sum.lines)),
			pctWeighted, sum.totalWeighted, len(unmodeledForms))
		if len(modeledMn) != len(sum.allMn) || modeledForms != len(sum.lines) {
			t.Fatalf("%s census coverage incomplete: %d/%d mnemonics, %d/%d forms (unmodeled: %v)",
				sum.label, len(modeledMn), len(sum.allMn), modeledForms, len(sum.lines), unmodeledForms)
		}
		if len(sum.allMn) != targetMeta[si].wantMnemonics || len(sum.lines) != targetMeta[si].wantForms {
			t.Errorf("%s census size changed: got %d mnemonics / %d forms, expected %d / %d",
				sum.label, len(sum.allMn), len(sum.lines), targetMeta[si].wantMnemonics, targetMeta[si].wantForms)
		}
	}
}

// ---- 6. Hardware differential: isa/arm64.step_word vs real ARM64 silicon ------

type hwCase struct {
	name    string
	asmBody []string // 1 or more A64 instructions operating on x0..x3 (and flags)
}

func hwDifferentialCases() []hwCase {
	return []hwCase{
		// Add / Sub (shifted reg, extended reg, immediate) + NZCV flags
		{"add_x", []string{"add x0, x0, x1"}},
		{"add_w", []string{"add w0, w0, w1"}},
		{"adds_x", []string{"adds x0, x0, x1"}},
		{"adds_w", []string{"adds w0, w0, w1"}},
		{"sub_x", []string{"sub x0, x0, x1"}},
		{"sub_w", []string{"sub w0, w0, w1"}},
		{"subs_x", []string{"subs x0, x0, x1"}},
		{"subs_w", []string{"subs w0, w0, w1"}},
		{"add_x_lsl3", []string{"add x0, x0, x1, lsl #3"}},
		{"sub_x_lsr7", []string{"sub x0, x0, x1, lsr #7"}},
		{"add_x_asr5", []string{"add x0, x0, x1, asr #5"}},
		{"add_ext_uxtw2", []string{"add x0, x0, w1, uxtw #2"}},
		{"add_ext_sxtw", []string{"add x0, x0, w1, sxtw"}},
		{"sub_ext_uxtb", []string{"sub x0, x0, w1, uxtb"}},
		{"addi_x", []string{"add x0, x0, #1234"}},
		{"addi_x_sh12", []string{"add x0, x0, #7, lsl #12"}},
		{"addsi_x", []string{"adds x0, x0, #4095"}},
		{"subsi_w", []string{"subs w0, w0, #17"}},
		// Logical (shifted reg & logical immediate) + NZCV flags
		{"and_x", []string{"and x0, x0, x1"}},
		{"ands_x", []string{"ands x0, x0, x1"}},
		{"bic_x", []string{"bic x0, x0, x1"}},
		{"bics_w", []string{"bics w0, w0, w1"}},
		{"orr_x_ror9", []string{"orr x0, x0, x1, ror #9"}},
		{"orn_x", []string{"orn x0, x0, x1"}},
		{"eor_x_asr7", []string{"eor x0, x0, x1, asr #7"}},
		{"eon_w", []string{"eon w0, w0, w1"}},
		{"mvn_x", []string{"mvn x0, x1"}},
		{"neg_x", []string{"neg x0, x1"}},
		{"andi_x", []string{"and x0, x0, #0x5555555555555555"}},
		{"orri_w", []string{"orr w0, w0, #0xf0f0f0f0"}},
		{"eori_x", []string{"eor x0, x0, #255"}},
		{"andsi_w", []string{"ands w0, w0, #31"}},
		// Move wide
		{"movz_movk_x", []string{"movz x0, #0x1234, lsl #16", "movk x0, #0x5678, lsl #48", "movk x0, #0x9abc"}},
		{"movn_x", []string{"movn x0, #0x00ff, lsl #32"}},
		{"movz_movk_w", []string{"movz w0, #0xbeef", "movk w0, #0xcafe, lsl #16"}},
		// Variable shifts & bitfield / extract
		{"lslv_x", []string{"lsl x0, x0, x1"}},
		{"lsrv_x", []string{"lsr x0, x0, x1"}},
		{"asrv_x", []string{"asr x0, x0, x1"}},
		{"rorv_x", []string{"ror x0, x0, x1"}},
		{"lslv_w", []string{"lsl w0, w0, w1"}},
		{"lsrv_w", []string{"lsr w0, w0, w1"}},
		{"asrv_w", []string{"asr w0, w0, w1"}},
		{"rorv_w", []string{"ror w0, w0, w1"}},
		{"lsl_imm_x", []string{"lsl x0, x0, #13"}},
		{"lsr_imm_x", []string{"lsr x0, x0, #13"}},
		{"asr_imm_x", []string{"asr x0, x0, #13"}},
		{"ror_imm_x", []string{"ror x0, x0, #13"}},
		{"extr_x", []string{"extr x0, x0, x1, #17"}},
		{"extr_w", []string{"extr w0, w0, w1, #5"}},
		{"ubfx_x", []string{"ubfx x0, x0, #7, #20"}},
		{"sbfx_x", []string{"sbfx x0, x0, #7, #20"}},
		{"bfi_x", []string{"bfi x0, x1, #7, #20"}},
		{"sxtb_x", []string{"sxtb x0, w0"}},
		{"sxth_x", []string{"sxth x0, w0"}},
		{"sxtw_x", []string{"sxtw x0, w0"}},
		{"uxtb_w", []string{"uxtb w0, w0"}},
		{"uxth_w", []string{"uxth w0, w0"}},
		// Multiply, divide & bit-manipulation
		{"mul_x", []string{"mul x0, x0, x1"}},
		{"mul_w", []string{"mul w0, w0, w1"}},
		{"madd_x", []string{"madd x0, x0, x1, x2"}},
		{"msub_x", []string{"msub x0, x0, x1, x2"}},
		{"umaddl", []string{"umaddl x0, w0, w1, x2"}},
		{"smaddl", []string{"smaddl x0, w0, w1, x2"}},
		{"umulh", []string{"umulh x0, x0, x1"}},
		{"smulh", []string{"smulh x0, x0, x1"}},
		{"udiv_x", []string{"udiv x0, x0, x1"}},
		{"sdiv_x", []string{"sdiv x0, x0, x1"}},
		{"udiv_w", []string{"udiv w0, w0, w1"}},
		{"sdiv_w", []string{"sdiv w0, w0, w1"}},
		{"rbit_x", []string{"rbit x0, x0"}},
		{"rbit_w", []string{"rbit w0, w0"}},
		{"rev_x", []string{"rev x0, x0"}},
		{"rev_w", []string{"rev w0, w0"}},
		{"rev32_x", []string{"rev32 x0, x0"}},
		{"rev16_x", []string{"rev16 x0, x0"}},
		{"clz_x", []string{"clz x0, x0"}},
		{"clz_w", []string{"clz w0, w0"}},
		{"cls_x", []string{"cls x0, x0"}},
		{"cls_w", []string{"cls w0, w0"}},
		// Compare, conditional compare, conditional select (testing every flag & cond)
		{"cmp_csel_hi", []string{"cmp x0, x1", "csel x0, x0, x1, hi"}},
		{"cmp_csel_lt", []string{"cmp x0, x1", "csel x0, x0, x1, lt"}},
		{"cmp_csinc_ls", []string{"cmp x0, x1", "csinc x0, x0, x1, ls"}},
		{"cmp_csinv_gt", []string{"cmp x0, x1", "csinv x0, x0, x1, gt"}},
		{"cmp_csneg_le", []string{"cmp x0, x1", "csneg x0, x0, x1, le"}},
		{"cmp_cset_vs", []string{"subs x3, x0, x1", "cset x0, vs"}},
		{"cmp_ccmp_reg", []string{"cmp x0, x1", "ccmp x1, x2, #5, hs", "csel x0, x0, x2, lo"}},
		{"cmp_ccmp_imm", []string{"cmp x0, #7", "ccmp x1, #9, #4, eq", "cset x0, ne"}},
		{"cmp_ccmn_reg", []string{"cmp x0, x1", "ccmn x1, x2, #10, ne", "cset x0, mi"}},
		// Multi-instruction realistic sequences
		{"clamp_u32", []string{"cmp w0, w1", "csel w0, w1, w0, lo", "cmp w0, w2", "csel w0, w2, w0, hi"}},
		{"abs_i64", []string{"cmp x0, #0", "cneg x0, x0, lt"}},
		{"popcount_step", []string{"lsr w3, w0, #1", "and w3, w3, #0x55555555", "sub w0, w0, w3"}},
	}
}

func hwInputs() [][3]uint64 {
	edges := []uint64{
		0, 1, 2, 3, 7, 15, 31, 63, 64,
		0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF,
		0x7FFFFFFF, 0x80000000, 0xFFFFFFFF,
		0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF,
	}
	var out [][3]uint64
	for i, a := range edges {
		b := edges[(i*5+3)%len(edges)]
		c := edges[(i*11+7)%len(edges)]
		out = append(out, [3]uint64{a, b, c})
	}
	// Crucial signed division overflow & zero-divisor edge cases (64-bit & 32-bit, #1317)
	out = append(out,
		[3]uint64{0, 0, 0},
		[3]uint64{1, 0, 0},
		[3]uint64{0xFFFFFFFFFFFFFFFF, 0, 0},
		[3]uint64{0x8000000000000000, 0, 0},
		[3]uint64{0x7FFFFFFFFFFFFFFF, 0, 0},
		[3]uint64{0x80000000, 0, 0},
		[3]uint64{0x7FFFFFFF, 0, 0},
		[3]uint64{0xFFFFFFFF, 0, 0},
		[3]uint64{0x123456789ABCDEF0, 0, 0xFEDCBA9876543210},
		[3]uint64{0x8000000000000000, 0xFFFFFFFFFFFFFFFF, 1},
		[3]uint64{0x8000000000000000, 1, 0},
		[3]uint64{0x8000000000000000, 2, 0},
		[3]uint64{0x7FFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0},
		[3]uint64{0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0},
		[3]uint64{0, 0xFFFFFFFFFFFFFFFF, 0},
		[3]uint64{0x80000000, 0xFFFFFFFF, 0},
		[3]uint64{0x80000000, 1, 0},
		[3]uint64{0x80000000, 2, 0},
		[3]uint64{0x7FFFFFFF, 0xFFFFFFFF, 0},
		[3]uint64{0xFFFFFFFF, 0xFFFFFFFF, 0},
		[3]uint64{0, 0xFFFFFFFF, 0},
	)
	// Deterministic PRNG 64-bit random words
	s := uint64(0x9E3779B97F4A7C15)
	next := func() uint64 {
		s = s*6364136223846793005 + 1442695040888963407
		return s
	}
	for i := 0; i < 32; i++ {
		out = append(out, [3]uint64{next(), next(), next()})
	}
	return out
}

func TestISAArm64HardwareDifferential(t *testing.T) {
	if runtime.GOARCH != "arm64" {
		t.Skip("hardware differential requires an arm64 host")
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}

	cases := hwDifferentialCases()
	inputs := hwInputs()

	// Encode every instruction with Oak's assembler to get literal 32-bit machine words.
	wordsByCase := make([][]uint32, len(cases))
	for i, c := range cases {
		for _, line := range c.asmBody {
			wordsByCase[i] = append(wordsByCase[i], assembleWord(t, line, 0, nil))
		}
	}

	// 1. Run our Oak `isa/arm64.step_word` over every (case, input) pair!
	var oakDriver strings.Builder
	oakDriver.WriteString(`package main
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

emit_state: (st: isa.State): () {
  put_hex64(isa.read_x(st, u8(0)))
  _ = putchar(c.Int(32))
  put_hex64(isa.read_x(st, u8(1)))
  _ = putchar(c.Int(32))
  put_hex64(isa.read_x(st, u8(2)))
  _ = putchar(c.Int(32))
  put_hex64(isa.read_x(st, u8(3)))
  _ = putchar(c.Int(32))
  put_hex4(u64(isa.flags_to_nzcv(st.flags)))
  _ = putchar(c.Int(10))
}

init_state: (a: u64, b: u64, c_val: u64): isa.State {
  s0: isa.State = isa.zero_state()
  s1: isa.State = isa.write_x(s0, u8(0), a)
  s2: isa.State = isa.write_x(s1, u8(1), b)
  isa.write_x(s2, u8(2), c_val)
}

step_checked: (st: isa.State, w: u32): isa.State {
  isa.step_word(st, w) ?
  | .Ok(next) => next
  | .Unknown => {
      assert(false)
      st
    }
}
`)
	for i, words := range wordsByCase {
		fmt.Fprintf(&oakDriver, "run_%d: (a: u64, b: u64, c_val: u64): () {\n  st: isa.State = init_state(a, b, c_val)\n", i)
		for _, w := range words {
			fmt.Fprintf(&oakDriver, "  st = step_checked(st, u32(0x%08X))\n", w)
		}
		oakDriver.WriteString("  emit_state(st)\n}\n")
	}
	oakDriver.WriteString("main: (): i32 {\n")
	fmt.Fprintf(&oakDriver, "  in_a: [%d]u64 = [%d]u64{", len(inputs), len(inputs))
	for idx, in := range inputs {
		if idx > 0 {
			oakDriver.WriteString(", ")
		}
		fmt.Fprintf(&oakDriver, "u64(0x%x)", in[0])
	}
	oakDriver.WriteString("}\n")
	fmt.Fprintf(&oakDriver, "  in_b: [%d]u64 = [%d]u64{", len(inputs), len(inputs))
	for idx, in := range inputs {
		if idx > 0 {
			oakDriver.WriteString(", ")
		}
		fmt.Fprintf(&oakDriver, "u64(0x%x)", in[1])
	}
	oakDriver.WriteString("}\n")
	fmt.Fprintf(&oakDriver, "  in_c: [%d]u64 = [%d]u64{", len(inputs), len(inputs))
	for idx, in := range inputs {
		if idx > 0 {
			oakDriver.WriteString(", ")
		}
		fmt.Fprintf(&oakDriver, "u64(0x%x)", in[2])
	}
	oakDriver.WriteString("}\n")
	for i := range cases {
		fmt.Fprintf(&oakDriver, "  j_%d: u32 = u32(0)\n  while j_%d < u32(%d) {\n    run_%d(in_a[j_%d], in_b[j_%d], in_c[j_%d])\n    j_%d = j_%d + u32(1)\n  }\n",
			i, i, len(inputs), i, i, i, i, i, i)
	}
	oakDriver.WriteString("  0\n}\n")
	oakOut := runOakWithISA(t, oakDriver.String())

	// 2. Run the EXACT same instructions natively on real ARM64 hardware,
	// initializing NZCV=0 before each sequence and reading x0..x3 + NZCV afterwards!
	var cSrc strings.Builder
	cSrc.WriteString("#include <stdio.h>\n#include <stdint.h>\n")
	cSrc.WriteString("typedef struct { uint64_t x0, x1, x2, x3, nzcv; } hw_out;\n")
	for i, c := range cases {
		fmt.Fprintf(&cSrc, "static hw_out hw_%d(uint64_t a, uint64_t b, uint64_t c_val) {\n", i)
		cSrc.WriteString("  register uint64_t r0 __asm__(\"x0\") = a;\n")
		cSrc.WriteString("  register uint64_t r1 __asm__(\"x1\") = b;\n")
		cSrc.WriteString("  register uint64_t r2 __asm__(\"x2\") = c_val;\n")
		cSrc.WriteString("  register uint64_t r3 __asm__(\"x3\") = 0;\n")
		cSrc.WriteString("  uint64_t flags = 0;\n")
		cSrc.WriteString("  __asm__ volatile(\n")
		cSrc.WriteString("    \"msr nzcv, xzr\\n\\t\"\n")
		for _, line := range c.asmBody {
			fmt.Fprintf(&cSrc, "    %q\n", line+"\n\t")
		}
		cSrc.WriteString("    \"mrs %[fl], nzcv\\n\\t\"\n")
		cSrc.WriteString("    : \"+r\"(r0), \"+r\"(r1), \"+r\"(r2), \"+r\"(r3), [fl] \"=r\"(flags)\n")
		cSrc.WriteString("    : : \"cc\");\n")
		cSrc.WriteString("  hw_out o = { r0, r1, r2, r3, (flags >> 28) & 0xF };\n  return o;\n}\n")
	}
	cSrc.WriteString("int main(void) {\n  static const uint64_t ins[][3] = {\n")
	for _, in := range inputs {
		fmt.Fprintf(&cSrc, "    {0x%xULL, 0x%xULL, 0x%xULL},\n", in[0], in[1], in[2])
	}
	cSrc.WriteString("  };\n  int n = (int)(sizeof(ins) / sizeof(ins[0]));\n")
	for i := range cases {
		fmt.Fprintf(&cSrc, "  for (int j = 0; j < n; j++) { hw_out o = hw_%d(ins[j][0], ins[j][1], ins[j][2]); printf(\"%%016llx %%016llx %%016llx %%016llx %%llx\\n\", (unsigned long long)o.x0, (unsigned long long)o.x1, (unsigned long long)o.x2, (unsigned long long)o.x3, (unsigned long long)o.nzcv); }\n", i)
	}
	cSrc.WriteString("  return 0;\n}\n")

	hwDir := t.TempDir()
	hwC := filepath.Join(hwDir, "hw.c")
	hwBin := filepath.Join(hwDir, "hw")
	if err := os.WriteFile(hwC, []byte(cSrc.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(cc, "-std=c11", "-O1", "-o", hwBin, hwC).CombinedOutput(); err != nil {
		t.Fatalf("hw cc failed: %v\n%s", err, out)
	}
	hwOutBytes, err := exec.Command(hwBin).CombinedOutput()
	if err != nil {
		t.Fatalf("hw binary failed: %v\n%s", err, hwOutBytes)
	}

	// 3. Compare EVERY single (case, input) output register x0..x3 AND NZCV flags!
	oakLines := strings.Split(strings.TrimSpace(oakOut), "\n")
	hwLines := strings.Split(strings.TrimSpace(string(hwOutBytes)), "\n")
	wantLines := len(cases) * len(inputs)
	if len(oakLines) != wantLines || len(hwLines) != wantLines {
		t.Fatalf("line counts oak=%d hw=%d want=%d", len(oakLines), len(hwLines), wantLines)
	}
	mismatches := 0
	for idx := 0; idx < wantLines; idx++ {
		if oakLines[idx] != hwLines[idx] {
			ci := idx / len(inputs)
			ji := idx % len(inputs)
			mismatches++
			if mismatches <= 20 {
				t.Errorf("case %q input[%d]=(%#x, %#x, %#x):\n  isa/arm64: %s\n  silicon  : %s",
					cases[ci].name, ji, inputs[ji][0], inputs[ji][1], inputs[ji][2], oakLines[idx], hwLines[idx])
			}
		}
	}
	if mismatches > 0 {
		t.Fatalf("%d mismatches between isa/arm64.step_word and real ARM64 hardware", mismatches)
	}
	t.Logf("hardware differential (%s/%s): 100%% agreement on %d instruction sequences × %d inputs = %d executions (x0..x3 + NZCV)",
		runtime.GOOS, runtime.GOARCH, len(cases), len(inputs), wantLines)
}

// ---- 7. E4a NEON & FP Production Verifier Bridge + N3 NEON Intrinsics -------

func TestISAArm64NEONAndFPBridge(t *testing.T) {
	type bridgeUnit struct {
		fnName string
		unit   string
	}
	units := []bridgeUnit{
		// Scalar FP bit-sign & moves
		{"eval_fmov32", "eval_fmov32: (a: u32) -> u32 = {\n  bind w0 = a\n  clobber v0\n  fmov s0, w0\n  fmov s0, s0\n  fmov w0, s0\n  ret\n}\n"},
		{"eval_fmov64", "eval_fmov64: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fmov d0, d0\n  fmov x0, d0\n  ret\n}\n"},
		{"eval_fabs32", "eval_fabs32: (a: u32) -> u32 = {\n  bind w0 = a\n  clobber v0\n  fmov s0, w0\n  fabs s0, s0\n  fmov w0, s0\n  ret\n}\n"},
		{"eval_fabs64", "eval_fabs64: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fabs d0, d0\n  fmov x0, d0\n  ret\n}\n"},
		{"eval_fneg32", "eval_fneg32: (a: u32) -> u32 = {\n  bind w0 = a\n  clobber v0\n  fmov s0, w0\n  fneg s0, s0\n  fmov w0, s0\n  ret\n}\n"},
		{"eval_fneg64", "eval_fneg64: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fneg d0, d0\n  fmov x0, d0\n  ret\n}\n"},
		// Scalar FP arithmetic & sqrt
		{"eval_fadd32", "eval_fadd32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  clobber v0, v1\n  fmov s0, w0\n  fmov s1, w1\n  fadd s0, s0, s1\n  fmov w0, s0\n  ret\n}\n"},
		{"eval_fadd64", "eval_fadd64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber v0, v1\n  fmov d0, x0\n  fmov d1, x1\n  fadd d0, d0, d1\n  fmov x0, d0\n  ret\n}\n"},
		{"eval_fsub32", "eval_fsub32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  clobber v0, v1\n  fmov s0, w0\n  fmov s1, w1\n  fsub s0, s0, s1\n  fmov w0, s0\n  ret\n}\n"},
		{"eval_fsub64", "eval_fsub64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber v0, v1\n  fmov d0, x0\n  fmov d1, x1\n  fsub d0, d0, d1\n  fmov x0, d0\n  ret\n}\n"},
		{"eval_fmul32", "eval_fmul32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  clobber v0, v1\n  fmov s0, w0\n  fmov s1, w1\n  fmul s0, s0, s1\n  fmov w0, s0\n  ret\n}\n"},
		{"eval_fmul64", "eval_fmul64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber v0, v1\n  fmov d0, x0\n  fmov d1, x1\n  fmul d0, d0, d1\n  fmov x0, d0\n  ret\n}\n"},
		{"eval_fdiv32", "eval_fdiv32: (a: u32, b: u32) -> u32 = {\n  bind w0 = a\n  bind w1 = b\n  clobber v0, v1\n  fmov s0, w0\n  fmov s1, w1\n  fdiv s0, s0, s1\n  fmov w0, s0\n  ret\n}\n"},
		{"eval_fdiv64", "eval_fdiv64: (a: u64, b: u64) -> u64 = {\n  bind x0 = a\n  bind x1 = b\n  clobber v0, v1\n  fmov d0, x0\n  fmov d1, x1\n  fdiv d0, d0, d1\n  fmov x0, d0\n  ret\n}\n"},
		{"eval_fsqrt32", "eval_fsqrt32: (a: u32) -> u32 = {\n  bind w0 = a\n  clobber v0\n  fmov s0, w0\n  fsqrt s0, s0\n  fmov w0, s0\n  ret\n}\n"},
		{"eval_fsqrt64", "eval_fsqrt64: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fsqrt d0, d0\n  fmov x0, d0\n  ret\n}\n"},
		// FP width & integer conversions
		{"eval_fcvt_s_to_d", "eval_fcvt_s_to_d: (a: u32) -> u64 = {\n  bind w0 = a\n  clobber v0\n  fmov s0, w0\n  fcvt d0, s0\n  fmov x0, d0\n  ret\n}\n"},
		{"eval_fcvt_d_to_s", "eval_fcvt_d_to_s: (a: u64) -> u32 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fcvt s0, d0\n  fmov w0, s0\n  ret\n}\n"},
		{"eval_ucvtf_w_to_s", "eval_ucvtf_w_to_s: (x: u32) -> u32 = {\n  bind w0 = x\n  clobber v0\n  ucvtf s0, w0\n  fmov w0, s0\n  ret\n}\n"},
		{"eval_ucvtf_x_to_s", "eval_ucvtf_x_to_s: (x: u64) -> u32 = {\n  bind x0 = x\n  clobber v0\n  ucvtf s0, x0\n  fmov w0, s0\n  ret\n}\n"},
		{"eval_ucvtf_w_to_d", "eval_ucvtf_w_to_d: (x: u32) -> u64 = {\n  bind w0 = x\n  clobber v0\n  ucvtf d0, w0\n  fmov x0, d0\n  ret\n}\n"},
		{"eval_ucvtf_x_to_d", "eval_ucvtf_x_to_d: (x: u64) -> u64 = {\n  bind x0 = x\n  clobber v0\n  ucvtf d0, x0\n  fmov x0, d0\n  ret\n}\n"},
		{"eval_scvtf_w_to_s", "eval_scvtf_w_to_s: (x: u32) -> u32 = {\n  bind w0 = x\n  clobber v0\n  scvtf s0, w0\n  fmov w0, s0\n  ret\n}\n"},
		{"eval_scvtf_x_to_s", "eval_scvtf_x_to_s: (x: u64) -> u32 = {\n  bind x0 = x\n  clobber v0\n  scvtf s0, x0\n  fmov w0, s0\n  ret\n}\n"},
		{"eval_scvtf_w_to_d", "eval_scvtf_w_to_d: (x: u32) -> u64 = {\n  bind w0 = x\n  clobber v0\n  scvtf d0, w0\n  fmov x0, d0\n  ret\n}\n"},
		{"eval_scvtf_x_to_d", "eval_scvtf_x_to_d: (x: u64) -> u64 = {\n  bind x0 = x\n  clobber v0\n  scvtf d0, x0\n  fmov x0, d0\n  ret\n}\n"},
		{"eval_fcvtzs_s_to_w", "eval_fcvtzs_s_to_w: (a: u32) -> u32 = {\n  bind w0 = a\n  clobber v0\n  fmov s0, w0\n  fcvtzs w0, s0\n  ret\n}\n"},
		{"eval_fcvtzs_s_to_x", "eval_fcvtzs_s_to_x: (a: u32) -> u64 = {\n  bind w0 = a\n  clobber v0\n  fmov s0, w0\n  fcvtzs x0, s0\n  ret\n}\n"},
		{"eval_fcvtzs_d_to_w", "eval_fcvtzs_d_to_w: (a: u64) -> u32 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fcvtzs w0, d0\n  ret\n}\n"},
		{"eval_fcvtzs_d_to_x", "eval_fcvtzs_d_to_x: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fcvtzs x0, d0\n  ret\n}\n"},
		{"eval_fcvtzu_s_to_w", "eval_fcvtzu_s_to_w: (a: u32) -> u32 = {\n  bind w0 = a\n  clobber v0\n  fmov s0, w0\n  fcvtzu w0, s0\n  ret\n}\n"},
		{"eval_fcvtzu_s_to_x", "eval_fcvtzu_s_to_x: (a: u32) -> u64 = {\n  bind w0 = a\n  clobber v0\n  fmov s0, w0\n  fcvtzu x0, s0\n  ret\n}\n"},
		{"eval_fcvtzu_d_to_w", "eval_fcvtzu_d_to_w: (a: u64) -> u32 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fcvtzu w0, d0\n  ret\n}\n"},
		{"eval_fcvtzu_d_to_x", "eval_fcvtzu_d_to_x: (a: u64) -> u64 = {\n  bind x0 = a\n  clobber v0\n  fmov d0, x0\n  fcvtzu x0, d0\n  ret\n}\n"},
		// NEON popcount pipeline (fmov + cnt + addv + umov)
		{"eval_cnt32", "eval_cnt32: (x: u32) -> u32 = {\n  bind w0 = x\n  clobber v0\n  fmov s0, w0\n  cnt v0.8b, v0.8b\n  addv b0, v0.8b\n  umov w0, v0.b[0]\n  ret\n}\n"},
		{"eval_cnt64", "eval_cnt64: (x: u64) -> u64 = {\n  bind x0 = x\n  clobber v0\n  fmov d0, x0\n  cnt v0.8b, v0.8b\n  addv b0, v0.8b\n  umov w0, v0.b[0]\n  ret\n}\n"},
	}

	var combined strings.Builder
	for _, u := range units {
		combined.WriteString(u.unit)
		combined.WriteByte('\n')
	}

	bridgeDir := t.TempDir()
	for _, fname := range []string{"oak.mod", "state.oak", "encode.oak", "decode.oak", "step.oak", "fp_neon.oak"} {
		data, err := os.ReadFile(fname)
		if err != nil {
			t.Fatalf("read %s: %v", fname, err)
		}
		if err := os.WriteFile(filepath.Join(bridgeDir, fname), data, 0o644); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.WriteFile(filepath.Join(bridgeDir, "bridge_entry.oak"), []byte("package arm64\nmain: (): i32 = 0\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	darwinArm64 := target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}
	model, err := compiler.New().
		WithPackageDir(bridgeDir).
		WithAsmUnit("e4a_fp_neon_bridge.arm64.oakasm", combined.String()).
		WithTarget(darwinArm64).
		WithNativeAsm().
		WithVerifiedProfile().
		WithEntryReachable().
		Check().
		Get()
	if err != nil {
		t.Fatalf("E4a FP/NEON bridge check failed: %v", err)
	}
	for _, u := range units {
		v, ok := model.NativeVerdicts[u.fnName]
		if !ok {
			t.Errorf("%s: missing verdict in NativeVerdicts", u.fnName)
			continue
		}
		if v.Kind != asm.VerdictProven {
			t.Errorf("%s: verdict=%s (%s), want proven", u.fnName, v.Kind, v.Message)
		}
	}

	// Also verify ALL 4 NEON `arm64.*` intrinsics (`uaddlv_u8x16`, `umaxv_u8x16`,
	// `uminv_u8x16`, `cnt_u8x16`) + `simd.*` ops directly against `isa/arm64`!
	neonRuntimeSrc := `package main
isa := import("github.com/sckelemen/oak/isa/arm64")

vec_from_arr: (a: [16]u8): isa.Vec128 {
  lo: u64 = u64(a[0]) | (u64(a[1]) << u64(8)) | (u64(a[2]) << u64(16)) | (u64(a[3]) << u64(24))
    | (u64(a[4]) << u64(32)) | (u64(a[5]) << u64(40)) | (u64(a[6]) << u64(48)) | (u64(a[7]) << u64(56))
  hi: u64 = u64(a[8]) | (u64(a[9]) << u64(8)) | (u64(a[10]) << u64(16)) | (u64(a[11]) << u64(24))
    | (u64(a[12]) << u64(32)) | (u64(a[13]) << u64(40)) | (u64(a[14]) << u64(48)) | (u64(a[15]) << u64(56))
  isa.Vec128 { lo: lo, hi: hi }
}

check_simd_eq: (sv: simd.U8x16, want: isa.Vec128): () {
  out: [16]u8
  simd.store_u8x16(span(&out), u32(0), sv)
  assert(vec_from_arr(out) == want)
}

main: (): i32 {
  a: [16]u8 = [16]u8{u8(0), u8(1), u8(7), u8(15), u8(31), u8(63), u8(127), u8(128), u8(129), u8(170), u8(200), u8(240), u8(254), u8(255), u8(42), u8(99)}
  b: [16]u8 = [16]u8{u8(5), u8(1), u8(3), u8(15), u8(100), u8(63), u8(200), u8(128), u8(12), u8(170), u8(250), u8(10), u8(254), u8(1), u8(42), u8(0)}
  idx: [16]u8 = [16]u8{u8(15), u8(14), u8(0), u8(1), u8(7), u8(8), u8(16), u8(255), u8(3), u8(4), u8(5), u8(6), u8(12), u8(13), u8(17), u8(2)}
  sa: simd.U8x16 = simd.load_u8x16(view(&a), u32(0))
  sb: simd.U8x16 = simd.load_u8x16(view(&b), u32(0))
  sidx: simd.U8x16 = simd.load_u8x16(view(&idx), u32(0))
  va: isa.Vec128 = vec_from_arr(a)
  vb: isa.Vec128 = vec_from_arr(b)
  vidx: isa.Vec128 = vec_from_arr(idx)

  // All 4 NEON arm64.* intrinsics match isa/arm64 value & decoded-word semantics!
  assert(arm64.uaddlv_u8x16(sa) == isa.eval_vec_uaddlv16b(va))
  assert(arm64.umaxv_u8x16(sa) == isa.eval_vec_umaxv16b(va))
  assert(arm64.uminv_u8x16(sa) == isa.eval_vec_uminv16b(va))
  check_simd_eq(arm64.cnt_u8x16(sa), isa.eval_vec_cnt16b(va))

  assert(arm64.uaddlv_u8x16(sb) == isa.eval_vec_uaddlv16b(vb))
  assert(arm64.umaxv_u8x16(sb) == isa.eval_vec_umaxv16b(vb))
  assert(arm64.uminv_u8x16(sb) == isa.eval_vec_uminv16b(vb))
  check_simd_eq(arm64.cnt_u8x16(sb), isa.eval_vec_cnt16b(vb))

  // All census NEON simd.* operations match isa/arm64!
  check_simd_eq(simd.and_u8x16(sa, sb), isa.eval_vec_and(va, vb))
  check_simd_eq(simd.or_u8x16(sa, sb), isa.eval_vec_orr(va, vb))
  check_simd_eq(simd.xor_u8x16(sa, sb), isa.eval_vec_eor(va, vb))
  check_simd_eq(simd.eq_u8x16(sa, sb), isa.eval_vec_cmeq16b(va, vb))
  check_simd_eq(simd.min_u8x16(sa, sb), isa.eval_vec_umin16b(va, vb))
  check_simd_eq(simd.max_u8x16(sa, sb), isa.eval_vec_umax16b(va, vb))
  check_simd_eq(simd.subs_u8x16(sa, sb), isa.eval_vec_uqsub16b(va, vb))
  check_simd_eq(simd.shr_u8x16(sa, u32(3)), isa.eval_vec_ushr16b(va, u8(3)))
  check_simd_eq(simd.tbl_u8x16(sa, sidx), isa.eval_vec_tbl16b(va, vidx))
  check_simd_eq(simd.prev_u8x16(sa, sb, u32(5)), isa.eval_vec_ext16b(va, vb, u8(11)))
  check_simd_eq(simd.splat_u8x16(u8(0x5A)), isa.eval_vec_movi16b(u8(0x5A)))
  0
}
`
	_ = runOakWithISA(t, neonRuntimeSrc)
	t.Logf("E4a FP/NEON bridge: %d/%d FP & NEON units VerdictProven + all 4 NEON arm64.* intrinsics & 11 simd.* ops match isa/arm64",
		len(units), len(units))
}

// ---- 8. Hardware differential: NEON & FP step_word vs real ARM64 silicon ----

func hwNEONAndFPCases() []hwCase {
	return []hwCase{
		// Integer NEON vector instructions (all 14 census NEON mnemonics + vec add/and/orr/eor)
		{"vec_add_2d", []string{"add v0.2d, v0.2d, v1.2d"}},
		{"vec_add_16b", []string{"add v0.16b, v0.16b, v1.16b"}},
		{"vec_and_16b", []string{"and v0.16b, v0.16b, v1.16b"}},
		{"vec_orr_16b", []string{"orr v0.16b, v0.16b, v1.16b"}},
		{"vec_eor_16b", []string{"eor v0.16b, v0.16b, v1.16b"}},
		{"vec_cmeq_16b", []string{"cmeq v0.16b, v0.16b, v1.16b"}},
		{"vec_umin_16b", []string{"umin v0.16b, v0.16b, v1.16b"}},
		{"vec_uqsub_16b", []string{"uqsub v0.16b, v0.16b, v1.16b"}},
		{"vec_cnt_8b", []string{"cnt v0.8b, v0.8b"}},
		{"vec_cnt_16b", []string{"cnt v0.16b, v0.16b"}},
		{"vec_addp_d_2d", []string{"addp d0, v0.2d"}},
		{"vec_addv_b_8b", []string{"addv b0, v0.8b"}},
		{"vec_umaxv_b_16b", []string{"umaxv b0, v0.16b"}},
		{"vec_uminv_b_16b", []string{"uminv b0, v0.16b"}},
		{"vec_uaddlv_h_16b", []string{"uaddlv h0, v0.16b"}},
		{"vec_dup_16b_w", []string{"dup v0.16b, w0"}},
		{"vec_dup_4s_w", []string{"dup v0.4s, w0"}},
		{"vec_dup_2d_x", []string{"dup v0.2d, x0"}},
		{"vec_umov_w_b0", []string{"umov w0, v0.b[0]"}},
		{"vec_umov_w_b7", []string{"umov w0, v0.b[7]"}},
		{"vec_umov_w_b15", []string{"umov w0, v0.b[15]"}},
		{"vec_umov_x_d0", []string{"umov x0, v0.d[0]"}},
		{"vec_umov_x_d1", []string{"umov x0, v0.d[1]"}},
		{"vec_ext_0", []string{"ext v0.16b, v0.16b, v1.16b, #0"}},
		{"vec_ext_3", []string{"ext v0.16b, v0.16b, v1.16b, #3"}},
		{"vec_ext_8", []string{"ext v0.16b, v0.16b, v1.16b, #8"}},
		{"vec_ext_13", []string{"ext v0.16b, v0.16b, v1.16b, #13"}},
		{"vec_tbl_16b", []string{"tbl v0.16b, {v0.16b}, v1.16b"}},
		{"vec_movi_16b", []string{"movi v0.16b, #0x5a"}},
		{"vec_ushr_16b_1", []string{"ushr v0.16b, v0.16b, #1"}},
		{"vec_ushr_16b_4", []string{"ushr v0.16b, v0.16b, #4"}},
		{"vec_ushr_16b_8", []string{"ushr v0.16b, v0.16b, #8"}},
		{"vec_sshr_16b_1", []string{"sshr v0.16b, v0.16b, #1"}},
		{"vec_sshr_16b_7", []string{"sshr v0.16b, v0.16b, #7"}},
		{"vec_sshr_16b_8", []string{"sshr v0.16b, v0.16b, #8"}},
		// Multi-instruction NEON popcount lowering
		{"neon_popcount64", []string{"fmov d0, x0", "cnt v0.8b, v0.8b", "addv b0, v0.8b", "umov w0, v0.b[0]"}},
		// Scalar FP instructions (all 13 census FP mnemonics)
		{"fp_fmov_d_d", []string{"fmov d0, d1"}},
		{"fp_fmov_s_s", []string{"fmov s0, s1"}},
		{"fp_fmov_d_x", []string{"fmov d0, x0"}},
		{"fp_fmov_x_d", []string{"fmov x0, d0"}},
		{"fp_fmov_s_w", []string{"fmov s0, w0"}},
		{"fp_fmov_w_s", []string{"fmov w0, s0"}},
		{"fp_fabs_d", []string{"fabs d0, d0"}},
		{"fp_fabs_s", []string{"fabs s0, s0"}},
		{"fp_fneg_d", []string{"fneg d0, d0"}},
		{"fp_fneg_s", []string{"fneg s0, s0"}},
		{"fp_fadd_d", []string{"fadd d0, d0, d1"}},
		{"fp_fadd_s", []string{"fadd s0, s0, s1"}},
		{"fp_fsub_d", []string{"fsub d0, d0, d1"}},
		{"fp_fsub_s", []string{"fsub s0, s0, s1"}},
		{"fp_fmul_d", []string{"fmul d0, d0, d1"}},
		{"fp_fmul_s", []string{"fmul s0, s0, s1"}},
		{"fp_fdiv_d", []string{"fdiv d0, d0, d1"}},
		{"fp_fdiv_s", []string{"fdiv s0, s0, s1"}},
		{"fp_fsqrt_d", []string{"fsqrt d0, d0"}},
		{"fp_fsqrt_s", []string{"fsqrt s0, s0"}},
		{"fp_fcmp_d", []string{"fcmp d0, d1"}},
		{"fp_fcmp_s", []string{"fcmp s0, s1"}},
		{"fp_fcmp_d_0", []string{"fcmp d0, #0.0"}},
		{"fp_fcvt_d_s", []string{"fcvt d0, s0"}},
		{"fp_fcvt_s_d", []string{"fcvt s0, d0"}},
		{"fp_fcvtzs_w_d", []string{"fcvtzs w0, d0"}},
		{"fp_fcvtzs_x_d", []string{"fcvtzs x0, d0"}},
		{"fp_fcvtzs_w_s", []string{"fcvtzs w0, s0"}},
		{"fp_fcvtzu_x_d", []string{"fcvtzu x0, d0"}},
		{"fp_fcvtzu_w_d", []string{"fcvtzu w0, d0"}},
		{"fp_fcvtzu_w_s", []string{"fcvtzu w0, s0"}},
		{"fp_ucvtf_d_x", []string{"ucvtf d0, x0"}},
		{"fp_ucvtf_s_x", []string{"ucvtf s0, x0"}},
		{"fp_ucvtf_d_w", []string{"ucvtf d0, w0"}},
		{"fp_scvtf_d_x", []string{"scvtf d0, x0"}},
	}
}

type hwVecInput struct {
	x0, x1     uint64
	v0lo, v0hi uint64
	v1lo, v1hi uint64
}

func hwNEONAndFPInputs() []hwVecInput {
	f64Vals := []float64{
		0.0, math.Copysign(0.0, -1.0), 1.0, -1.0, 0.5, -0.5, 2.0, -3.5,
		42.75, -123.25, 1e12, -1e12, 1e-12, 2147483647.0, -2147483648.0,
		2147483648.0, -2147483649.0, 1e20, -1e20, math.Inf(1), math.Inf(-1), math.NaN(),
	}
	f32Vals := []float32{
		0.0, float32(math.Copysign(0.0, -1.0)), 1.0, -1.0, 0.5, -2.5, 16.0, -100.25,
		1e6, -1e6, float32(math.Inf(1)), float32(math.Inf(-1)), float32(math.NaN()),
	}
	var out []hwVecInput
	for i, a := range f64Vals {
		b := f64Vals[(i*7+3)%len(f64Vals)]
		f32a := uint64(math.Float32bits(f32Vals[i%len(f32Vals)]))
		f32b := uint64(math.Float32bits(f32Vals[(i*5+1)%len(f32Vals)]))
		out = append(out, hwVecInput{
			x0:   uint64(i)*0x1111111111111111 ^ 0x8000000000000000,
			x1:   uint64(i+1) * 0x0102030405060708,
			v0lo: math.Float64bits(a),
			v0hi: f32a | (f32b << 32),
			v1lo: math.Float64bits(b),
			v1hi: (uint64(i) * 0x0F0E0D0C0B0A0908) ^ 0x0706050403020100,
		})
	}
	// Specific byte-level edge patterns for NEON integer ops & f32 scalar ops in low 32 bits
	for i, f32a := range f32Vals {
		f32b := f32Vals[(i*3+2)%len(f32Vals)]
		out = append(out, hwVecInput{
			x0:   uint64(math.Float32bits(f32a)),
			x1:   uint64(math.Float32bits(f32b)),
			v0lo: uint64(math.Float32bits(f32a)) | (uint64(0xFF807F01) << 32),
			v0hi: 0x0001020304050607,
			v1lo: uint64(math.Float32bits(f32b)) | (uint64(0x01020304) << 32),
			v1hi: 0x0F0E0D0C0B0A0908,
		})
	}
	// Deterministic PRNG byte/table/shift patterns (avoiding sNaN in low bits by masking normal floats)
	s := uint64(0x243F6A8885A308D3)
	next := func() uint64 {
		s = s*6364136223846793005 + 1442695040888963407
		return s
	}
	for i := 0; i < 16; i++ {
		// Force exponent non-all-ones so random words don't accidentally hit sNaN quietening edge cases
		d0 := next() &^ (uint64(1) << 62)
		d1 := next() &^ (uint64(1) << 62)
		out = append(out, hwVecInput{
			x0:   next(),
			x1:   next(),
			v0lo: d0,
			v0hi: next(),
			v1lo: d1,
			v1hi: next(),
		})
	}
	return out
}

func TestISAArm64NEONAndFPHardwareDifferential(t *testing.T) {
	if runtime.GOARCH != "arm64" {
		t.Skip("hardware differential requires an arm64 host")
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}

	cases := hwNEONAndFPCases()
	inputs := hwNEONAndFPInputs()

	wordsByCase := make([][]uint32, len(cases))
	for i, c := range cases {
		for _, line := range c.asmBody {
			wordsByCase[i] = append(wordsByCase[i], assembleWord(t, line, 0, nil))
		}
	}

	// 1. Run our Oak `isa/arm64.step_word` over every (case, input) pair!
	var oakDriver strings.Builder
	oakDriver.WriteString(`package main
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

emit_state: (st: isa.State): () {
  v0: isa.Vec128 = isa.read_v(st, u8(0))
  put_hex64(isa.read_x(st, u8(0)))
  _ = putchar(c.Int(32))
  put_hex64(v0.lo)
  _ = putchar(c.Int(32))
  put_hex64(v0.hi)
  _ = putchar(c.Int(32))
  put_hex4(u64(isa.flags_to_nzcv(st.flags)))
  _ = putchar(c.Int(10))
}

init_state: (x0: u64, x1: u64, v0lo: u64, v0hi: u64, v1lo: u64, v1hi: u64): isa.State {
  s0: isa.State = isa.zero_state()
  s1: isa.State = isa.write_x(s0, u8(0), x0)
  s2: isa.State = isa.write_x(s1, u8(1), x1)
  s3: isa.State = isa.write_v(s2, u8(0), isa.Vec128 { lo: v0lo, hi: v0hi })
  isa.write_v(s3, u8(1), isa.Vec128 { lo: v1lo, hi: v1hi })
}

step_checked: (st: isa.State, w: u32): isa.State {
  isa.step_word(st, w) ?
  | .Ok(next) => next
  | .Unknown => {
      assert(false)
      st
    }
}
`)
	for i, words := range wordsByCase {
		fmt.Fprintf(&oakDriver, "run_%d: (x0: u64, x1: u64, v0lo: u64, v0hi: u64, v1lo: u64, v1hi: u64): () {\n  st: isa.State = init_state(x0, x1, v0lo, v0hi, v1lo, v1hi)\n", i)
		for _, w := range words {
			fmt.Fprintf(&oakDriver, "  st = step_checked(st, u32(0x%08X))\n", w)
		}
		oakDriver.WriteString("  emit_state(st)\n}\n")
	}
	oakDriver.WriteString("main: (): i32 {\n")
	writeArr := func(name string, get func(hwVecInput) uint64) {
		fmt.Fprintf(&oakDriver, "  %s: [%d]u64 = [%d]u64{", name, len(inputs), len(inputs))
		for idx, in := range inputs {
			if idx > 0 {
				oakDriver.WriteString(", ")
			}
			fmt.Fprintf(&oakDriver, "u64(0x%x)", get(in))
		}
		oakDriver.WriteString("}\n")
	}
	writeArr("in_x0", func(v hwVecInput) uint64 { return v.x0 })
	writeArr("in_x1", func(v hwVecInput) uint64 { return v.x1 })
	writeArr("in_v0lo", func(v hwVecInput) uint64 { return v.v0lo })
	writeArr("in_v0hi", func(v hwVecInput) uint64 { return v.v0hi })
	writeArr("in_v1lo", func(v hwVecInput) uint64 { return v.v1lo })
	writeArr("in_v1hi", func(v hwVecInput) uint64 { return v.v1hi })
	for i := range cases {
		fmt.Fprintf(&oakDriver, "  j_%d: u32 = u32(0)\n  while j_%d < u32(%d) {\n    run_%d(in_x0[j_%d], in_x1[j_%d], in_v0lo[j_%d], in_v0hi[j_%d], in_v1lo[j_%d], in_v1hi[j_%d])\n    j_%d = j_%d + u32(1)\n  }\n",
			i, i, len(inputs), i, i, i, i, i, i, i, i, i)
	}
	oakDriver.WriteString("  0\n}\n")
	oakOut := runOakWithISA(t, oakDriver.String())

	// 2. Run the EXACT same instructions natively on real ARM64 silicon!
	var cSrc strings.Builder
	cSrc.WriteString("#include <stdio.h>\n#include <stdint.h>\n")
	cSrc.WriteString("typedef struct { uint64_t x0, v0lo, v0hi, nzcv; } hw_vout;\n")
	for i, c := range cases {
		fmt.Fprintf(&cSrc, "static hw_vout hw_%d(uint64_t x0_in, uint64_t x1_in, uint64_t v0lo, uint64_t v0hi, uint64_t v1lo, uint64_t v1hi) {\n", i)
		cSrc.WriteString("  uint64_t vin[4] = { v0lo, v0hi, v1lo, v1hi };\n")
		cSrc.WriteString("  uint64_t vout[2] = { 0, 0 };\n")
		cSrc.WriteString("  register uint64_t r0 __asm__(\"x0\") = x0_in;\n")
		cSrc.WriteString("  register uint64_t r1 __asm__(\"x1\") = x1_in;\n")
		cSrc.WriteString("  uint64_t flags = 0;\n")
		cSrc.WriteString("  __asm__ volatile(\n")
		cSrc.WriteString("    \"ldr q0, [%[vin], #0]\\n\\t\"\n")
		cSrc.WriteString("    \"ldr q1, [%[vin], #16]\\n\\t\"\n")
		cSrc.WriteString("    \"msr nzcv, xzr\\n\\t\"\n")
		for _, line := range c.asmBody {
			fmt.Fprintf(&cSrc, "    %q\n", line+"\n\t")
		}
		cSrc.WriteString("    \"str q0, [%[vout], #0]\\n\\t\"\n")
		cSrc.WriteString("    \"mrs %[fl], nzcv\\n\\t\"\n")
		cSrc.WriteString("    : \"+r\"(r0), \"+r\"(r1), [fl] \"=r\"(flags)\n")
		cSrc.WriteString("    : [vin] \"r\"(vin), [vout] \"r\"(vout)\n")
		cSrc.WriteString("    : \"v0\", \"v1\", \"cc\", \"memory\");\n")
		cSrc.WriteString("  hw_vout o = { r0, vout[0], vout[1], (flags >> 28) & 0xF };\n  return o;\n}\n")
	}
	cSrc.WriteString("int main(void) {\n  static const uint64_t ins[][6] = {\n")
	for _, in := range inputs {
		fmt.Fprintf(&cSrc, "    {0x%xULL, 0x%xULL, 0x%xULL, 0x%xULL, 0x%xULL, 0x%xULL},\n",
			in.x0, in.x1, in.v0lo, in.v0hi, in.v1lo, in.v1hi)
	}
	cSrc.WriteString("  };\n  int n = (int)(sizeof(ins) / sizeof(ins[0]));\n")
	for i := range cases {
		fmt.Fprintf(&cSrc, "  for (int j = 0; j < n; j++) { hw_vout o = hw_%d(ins[j][0], ins[j][1], ins[j][2], ins[j][3], ins[j][4], ins[j][5]); printf(\"%%016llx %%016llx %%016llx %%llx\\n\", (unsigned long long)o.x0, (unsigned long long)o.v0lo, (unsigned long long)o.v0hi, (unsigned long long)o.nzcv); }\n", i)
	}
	cSrc.WriteString("  return 0;\n}\n")

	hwDir := t.TempDir()
	hwC := filepath.Join(hwDir, "hw_fp_neon.c")
	hwBin := filepath.Join(hwDir, "hw_fp_neon")
	if err := os.WriteFile(hwC, []byte(cSrc.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(cc, "-std=c11", "-O1", "-o", hwBin, hwC).CombinedOutput(); err != nil {
		t.Fatalf("hw_fp_neon cc failed: %v\n%s", err, out)
	}
	hwOutBytes, err := exec.Command(hwBin).CombinedOutput()
	if err != nil {
		t.Fatalf("hw_fp_neon binary failed: %v\n%s", err, hwOutBytes)
	}

	// 3. Compare EVERY single (case, input) output: x0, v0.lo, v0.hi, AND NZCV!
	oakLines := strings.Split(strings.TrimSpace(oakOut), "\n")
	hwLines := strings.Split(strings.TrimSpace(string(hwOutBytes)), "\n")
	wantLines := len(cases) * len(inputs)
	if len(oakLines) != wantLines || len(hwLines) != wantLines {
		t.Fatalf("line counts oak=%d hw=%d want=%d", len(oakLines), len(hwLines), wantLines)
	}
	mismatches := 0
	for idx := 0; idx < wantLines; idx++ {
		if oakLines[idx] != hwLines[idx] {
			ci := idx / len(inputs)
			ji := idx % len(inputs)
			mismatches++
			if mismatches <= 20 {
				t.Errorf("case %q input[%d]=(x0=%#x, v0=(%#x,%#x), v1=(%#x,%#x)):\n  isa/arm64: %s\n  silicon  : %s",
					cases[ci].name, ji, inputs[ji].x0, inputs[ji].v0lo, inputs[ji].v0hi, inputs[ji].v1lo, inputs[ji].v1hi,
					oakLines[idx], hwLines[idx])
			}
		}
	}
	if mismatches > 0 {
		t.Fatalf("%d mismatches between isa/arm64.step_word and real ARM64 hardware (NEON/FP)", mismatches)
	}
	t.Logf("NEON/FP hardware differential (%s/%s): 100%% agreement on %d instruction sequences × %d inputs = %d executions (x0 + v0[127:0] + NZCV)",
		runtime.GOOS, runtime.GOARCH, len(cases), len(inputs), wantLines)
}
