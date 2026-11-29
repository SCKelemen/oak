package asm

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// The RV64 lane (docs/spec/94-assembler.md §9): parsing, the seam
// checker, the verifier, the encoder against GNU as, the ELF writer, and
// the C emitter. The differential tests skip without the riscv64-elf
// toolchain.

func rv64Unit(t *testing.T, decl, body string) (*Function, []error) {
	t.Helper()
	unit, errs := ParseUnit("u.rv64.oakasm", decl+" = {\n"+body+"\n}\n")
	if unit == nil || len(unit.Functions) == 0 {
		return nil, errs
	}
	return unit.Functions[0], errs
}

func rv64Check(t *testing.T, decl, body string) []string {
	t.Helper()
	fn, errs := rv64Unit(t, decl, body)
	if len(errs) != 0 {
		t.Fatalf("parse: %v", errs)
	}
	sig, err := parseSignature(decl)
	if err != nil {
		t.Fatal(err)
	}
	return Check(fn, sig, map[string]bool{"helper": true})
}

func rv64Verify(t *testing.T, decl, oakBody, asmBody string) Verdict {
	t.Helper()
	fn, errs := rv64Unit(t, decl, asmBody)
	if len(errs) != 0 {
		t.Fatalf("parse: %v", errs)
	}
	sig, err := parseSignature(decl)
	if err != nil {
		t.Fatal(err)
	}
	if findings := Check(fn, sig, nil); len(findings) != 0 {
		t.Fatalf("checker: %v", findings)
	}
	spec, err := parseSignatureWithBody(decl + " = " + oakBody)
	if err != nil {
		t.Fatal(err)
	}
	return Verify(fn, sig, spec.Body)
}

const rv64AddDecl = "add_rv: (left, right: u32) -> u32"
const rv64AddBody = `
  bind a0 = left
  bind a1 = right
  addw a0, a0, a1
  ret`

func TestRV64ParseLane(t *testing.T) {
	fn, errs := rv64Unit(t, rv64AddDecl, rv64AddBody)
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	if fn.Arch != ArchRV64 {
		t.Fatalf("arch %q from the unit path", fn.Arch)
	}
	if got := fn.Bindings[0].Register; got.Class != ClassRV64X || got.Num != 10 {
		t.Fatalf("a0 parsed as %+v", got)
	}
	// The directive form, and sp as the frame register.
	unit, errs := ParseUnit("u.oakasm", "f: (x: u64) -> u64 = {\n  arch rv64\n  bind a0 = x\n  frame 16\n  addi sp, sp, -16\n  sd a0, 8(sp)\n  ld a0, 8(sp)\n  addi sp, sp, 16\n  ret\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	if unit.Functions[0].Arch != ArchRV64 {
		t.Fatal("arch directive not honored")
	}
	mem := unit.Functions[0].Items[2].(Instruction).Operands[1].(Memory)
	if mem.Base.Class != ClassSP || mem.Offset != 8 {
		t.Fatalf("8(sp) parsed as %+v", mem)
	}
	// call stays one item; the encoder spends two words on it.
	unit, errs = ParseUnit("u.rv64.oakasm", "g: (x: u64) -> u64 = {\n  bind a0 = x\n  call helper\n  ret\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	if call := unit.Functions[0].Items[0].(Instruction); call.Mnemonic != "call" || rv64Words(call) != 2 {
		t.Fatalf("call parsed as %+v", call)
	}
	// Rejections at parse time.
	// (vector spellings outside the landed subset, an offset on a vector
	// memory operand, and a vtype spelled short all fail at parse.)
	for _, bad := range []string{"  vfredusum.vs v0, v1, v2", "  vle32.v v1, 4(a0)", "  vsetvli t0, a1, e32, m1", "  add a0, a0", "  ld a0, [sp]", "  addi a0, a0, a1", "  x32 a0"} {
		if _, errs := rv64Unit(t, rv64AddDecl, "  bind a0 = left\n  bind a1 = right\n"+bad+"\n  ret"); len(errs) == 0 {
			t.Errorf("%q parsed", strings.TrimSpace(bad))
		}
	}
}

func TestRV64CheckerAccepts(t *testing.T) {
	cases := map[string][2]string{
		"add": {rv64AddDecl, rv64AddBody},
		"frame save/restore": {"acc: (a, b: u64) -> u64", `
  bind a0 = a
  bind a1 = b
  frame 16
  addi sp, sp, -16
  sd s0, 8(sp)
  mv s0, a0
  add a0, s0, a1
  ld s0, 8(sp)
  addi sp, sp, 16
  ret`},
		"counted loop with clobber": {"trip: (x, y: u32) -> u32", `
  bind a0 = x
  bind a1 = y
  clobber t0
  li t0, 3
loop:
  addw a0, a0, a1
  addi t0, t0, -1
  bnez t0, loop
  ret`},
		"comparison branch": {"pick: (x, y: u64) -> u64", `
  bind a0 = x
  bind a1 = y
  bltu a0, a1, small
  mv a0, a1
small:
  ret`},
		"trap block after ret": {"guard: (x, y: u64) -> u64", `
  bind a0 = x
  bind a1 = y
  frame 16
  addi sp, sp, -16
  beqz a1, trap
  divu a0, a0, a1
  addi sp, sp, 16
  ret
trap:
  ebreak`},
		"call with ra saved": {"twice: (x: u64) -> u64", `
  bind a0 = x
  frame 16
  addi sp, sp, -16
  sd ra, 8(sp)
  call helper
  ld ra, 8(sp)
  addi sp, sp, 16
  ret`},
		"span pair": {"first: (v: [*]u32) -> u32", `
  bind a0, a1 = v
  mv a0, a1
  ret`},
	}
	for name, c := range cases {
		if findings := rv64Check(t, c[0], c[1]); len(findings) != 0 {
			t.Errorf("%s: %v", name, findings)
		}
	}
}

func TestRV64CheckerRejects(t *testing.T) {
	cases := map[string][3]string{
		"unbound write":           {rv64AddDecl, "  bind a0 = left\n  bind a1 = right\n  add t1, a0, a1\n  mv a0, t1\n  ret", "write to t1"},
		"wrong contract register": {rv64AddDecl, "  bind a1 = left\n  bind a0 = right\n  ret", "must be bound to a0"},
		"unbound parameter":       {rv64AddDecl, "  bind a0 = left\n  ret", "right is not bound"},
		"ret inside frame":        {"f: (x: u64) -> u64", "  bind a0 = x\n  frame 16\n  addi sp, sp, -16\n  ret", "sp displacement 16"},
		"frame overflow":          {"f: (x: u64) -> u64", "  bind a0 = x\n  frame 16\n  addi sp, sp, -16\n  sd a0, 16(sp)\n  addi sp, sp, 16\n  ret", "outside the declared frame"},
		"misaligned slot":         {"f: (x: u64) -> u64", "  bind a0 = x\n  frame 16\n  addi sp, sp, -16\n  sd a0, 4(sp)\n  addi sp, sp, 16\n  ret", "not aligned"},
		"callee-saved unsaved":    {"f: (x: u64) -> u64", "  bind a0 = x\n  mv s1, a0\n  ret", "callee-saved"},
		// A load from another slot is the body using a saved register, not
		// a restore (docs/spec/94-assembler.md §9.ar), so this is refused at
		// the ret that never restores s0 from 8(sp), not at the load.
		"used from another slot, never restored": {"f: (x: u64) -> u64", "  bind a0 = x\n  frame 16\n  addi sp, sp, -16\n  sd s0, 8(sp)\n  mv s0, a0\n  ld s0, 0(sp)\n  addi sp, sp, 16\n  ret", "not restored"},
		"not restored":                           {"f: (x: u64) -> u64", "  bind a0 = x\n  frame 16\n  addi sp, sp, -16\n  sd s0, 8(sp)\n  mv s0, a0\n  addi sp, sp, 16\n  ret", "not restored"},
		"memory through a0":                      {"f: (x: u64) -> u64", "  bind a0 = x\n  ld a0, 0(a0)\n  ret", "only the sp frame"},
		"fall-through":                           {rv64AddDecl, "  bind a0 = left\n  bind a1 = right\n  addw a0, a0, a1", "falls through"},
		"call without saving ra":                 {"f: (x: u64) -> u64", "  bind a0 = x\n  call helper\n  ret", "overwrites ra"},
		"clobber ra":                             {"f: (x: u64) -> u64", "  bind a0 = x\n  clobber ra\n  ret", "return address"},
		"clobber callee-saved":                   {"f: (x: u64) -> u64", "  bind a0 = x\n  clobber s2\n  ret", "callee-saved"},
		"sp by non-multiple":                     {"f: (x: u64) -> u64", "  bind a0 = x\n  frame 32\n  addi sp, sp, -8\n  addi sp, sp, 8\n  ret", "multiple of 16"},
		"unreachable":                            {"f: (x: u64) -> u64", "  bind a0 = x\n  ret\n  mv a0, a0", "unreachable"},
		"disp disagreement":                      {"f: (x: u64) -> u64", "  bind a0 = x\n  frame 16\n  beqz a0, out\n  addi sp, sp, -16\nout:\n  ret", "disagrees"},
		"label after ret unknown":                {"f: (x: u64) -> u64", "  bind a0 = x\n  ret\nlater:\n  ret", "no known stack displacement"},
		"read unwritten":                         {"f: (x: u64) -> u64", "  bind a0 = x\n  clobber t0\n  add a0, a0, t0\n  ret", "neither bound nor written"},
		"caller-saved after call":                {"f: (x, y: u64) -> u64", "  bind a0 = x\n  bind a1 = y\n  frame 16\n  addi sp, sp, -16\n  sd ra, 8(sp)\n  call helper\n  add a0, a0, a1\n  ld ra, 8(sp)\n  addi sp, sp, 16\n  ret", "neither bound nor written"},
		"never returns":                          {"f: (x: u64) -> never", "  bind a0 = x\n  ret", "never-returning"},
		"immediate range":                        {"f: (x: u64) -> u64", "  bind a0 = x\n  addi a0, a0, 4096\n  ret", "12-bit"},
		"shift range":                            {"f: (x: u64) -> u64", "  bind a0 = x\n  slli a0, a0, 64\n  ret", "0..63"},
	}
	for name, c := range cases {
		findings := rv64Check(t, c[0], c[1])
		if len(findings) == 0 {
			t.Errorf("%s: accepted", name)
			continue
		}
		if !strings.Contains(strings.Join(findings, "\n"), c[2]) {
			t.Errorf("%s: findings %v lack %q", name, findings, c[2])
		}
	}
}

func TestRV64Verify(t *testing.T) {
	proven := func(name string, v Verdict) {
		if v.Kind != VerdictProven {
			t.Errorf("%s: %s (%s)", name, v.Kind, v.Message)
		}
	}
	proven("addw", rv64Verify(t, rv64AddDecl, "{ left + right }", rv64AddBody))
	proven("sub64", rv64Verify(t, "d: (a, b: u64) -> u64", "{ a - b }", "  bind a0 = a\n  bind a1 = b\n  sub a0, a0, a1\n  ret"))
	proven("xor/shift", rv64Verify(t, "m: (a, b: u64) -> u64", "{ (a ^ b) << u64(3) }", "  bind a0 = a\n  bind a1 = b\n  xor a0, a0, a1\n  slli a0, a0, 3\n  ret"))
	proven("frame round trip", rv64Verify(t, "acc: (a, b: u64) -> u64", "{ a + b }", `
  bind a0 = a
  bind a1 = b
  frame 16
  addi sp, sp, -16
  sd s0, 8(sp)
  mv s0, a0
  add a0, s0, a1
  ld s0, 8(sp)
  addi sp, sp, 16
  ret`))
	proven("counted loop", rv64Verify(t, "trip: (x, y: u32) -> u32", "{ x + y + y + y }", `
  bind a0 = x
  bind a1 = y
  clobber t0
  li t0, 3
loop:
  addw a0, a0, a1
  addi t0, t0, -1
  bnez t0, loop
  ret`))
	proven("unsigned min", rv64Verify(t, "umin: (x, y: u64) -> u64", "{ x < y ? x | y }", `
  bind a0 = x
  bind a1 = y
  bltu a0, a1, small
  mv a0, a1
small:
  ret`))
	proven("signed select", rv64Verify(t, "smax: (x, y: i64) -> i64", "{ x < y ? y | x }", `
  bind a0 = x
  bind a1 = y
  bge a0, a1, keep
  mv a0, a1
keep:
  ret`))
	proven("sltu as Bool", rv64Verify(t, "below: (x, y: u64) -> Bool", "{ x < y }", "  bind a0 = x\n  bind a1 = y\n  sltu a0, a0, a1\n  ret"))
	proven("narrow sign extension", rv64Verify(t, "neg8: (x: i8) -> i8", "{ i8(0) - x }", "  bind a0 = x\n  negw a0, a0\n  ret"))
	proven("li 32-bit", rv64Verify(t, "k: (x: u32) -> u32", "{ x + u32(305419896) }", "  bind a0 = x\n  clobber t0\n  li t0, 305419896\n  addw a0, a0, t0\n  ret"))
	if v := rv64Verify(t, rv64AddDecl, "{ left - right }", rv64AddBody); v.Kind != VerdictMismatch {
		t.Errorf("mismatch not reported: %s (%s)", v.Kind, v.Message)
	}
	if v := rv64Verify(t, "q: (a, b: u64) -> u64", "{ a + b }", "  bind a0 = a\n  bind a1 = b\n  mulhu a0, a0, a1\n  ret"); v.Kind != VerdictMismatch {
		t.Errorf("mulhu mismatch not reported: %s (%s)", v.Kind, v.Message)
	}
	// Division carries RISC-V's total semantics.
	term := binaryTerm("rv.divu", paramTerm("a", 64), constTerm(0, 64))
	if got := term.eval(map[string]uint64{"a": 7}); got != ^uint64(0) {
		t.Errorf("divu by zero = %x", got)
	}
	term = binaryTerm("rv.rem", paramTerm("a", 32), constTerm(uint64(0xffffffff), 32))
	if got := term.eval(map[string]uint64{"a": 0x80000000}); got != 0 {
		t.Errorf("rem overflow = %x", got)
	}
}

// rv64GNUText renders a function body as GNU assembler input.
func rv64GNUText(fn *Function) string {
	var b strings.Builder
	b.WriteString(".option norelax\n.text\n")
	numbers := map[string]int{}
	for _, item := range fn.Items {
		if label, ok := item.(Label); ok {
			numbers[label.Name] = len(numbers) + 1
		}
	}
	defined := map[string]bool{}
	for _, item := range fn.Items {
		switch it := item.(type) {
		case Label:
			defined[it.Name] = true
			fmt.Fprintf(&b, "%d:\n", numbers[it.Name])
		case Instruction:
			fmt.Fprintf(&b, "  %s\n", renderRV64Instruction(it, nil, numbers, defined))
		}
	}
	return b.String()
}

func requireRV64Tools(t *testing.T, tools ...string) {
	t.Helper()
	for _, tool := range tools {
		if strings.HasPrefix(tool, "riscv64-elf-") {
			tool = rv64Tool(strings.TrimPrefix(tool, "riscv64-elf-"))
		}
		if _, err := exec.LookPath(tool); err != nil {
			requireOracle(t, tool+" not present")
		}
	}
}

// gnuAssemble assembles GNU text with riscv64-elf-as and returns the raw
// text section.
func gnuAssemble(t *testing.T, text string) []byte {
	t.Helper()
	return gnuAssembleWith(t, text, "rv64im", "lp64")
}

// gnuAssembleWith assembles for the given architecture string and ABI.
func gnuAssembleWith(t *testing.T, text, march, mabi string) []byte {
	t.Helper()
	dir := t.TempDir()
	src := filepath.Join(dir, "u.s")
	obj := filepath.Join(dir, "u.o")
	bin := filepath.Join(dir, "u.bin")
	if err := os.WriteFile(src, []byte(text), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(rv64Tool("as"), "-march="+march, "-mabi="+mabi, "-o", obj, src).CombinedOutput(); err != nil {
		t.Fatalf("riscv64-elf-as: %v\n%s\n%s", err, out, text)
	}
	if out, err := exec.Command(rv64Tool("objcopy"), "-O", "binary", "-j", ".text", obj, bin).CombinedOutput(); err != nil {
		t.Fatalf("objcopy: %v\n%s", err, out)
	}
	data, err := os.ReadFile(bin)
	if err != nil {
		t.Fatal(err)
	}
	return data
}

// The encoder agrees with GNU as on every instruction of the lane: each
// table entry with representative operands, the pseudo-instructions, and
// the branch, load, store, and call forms.
func TestRV64EncoderAgreesWithGNUAs(t *testing.T) {
	requireRV64Tools(t, "riscv64-elf-as", "riscv64-elf-objcopy")
	body := `
  bind a0 = x
  bind a1 = y
  clobber t0, t1, t2, t3, a2
  frame 32
  addi sp, sp, -32
  sd ra, 24(sp)
  sd s0, 16(sp)
  sw a0, 8(sp)
  sh a1, 4(sp)
  sb a1, 0(sp)
  ld s0, 16(sp)
  lw t0, 8(sp)
  lwu t1, 8(sp)
  lh t2, 4(sp)
  lhu t3, 4(sp)
  lb t0, 0(sp)
  lbu t1, 0(sp)
  add t0, a0, a1
  sub t1, a0, a1
  and t2, a0, a1
  or t3, a0, a1
  xor t0, a0, a1
  sll t1, a0, a1
  srl t2, a0, a1
  sra t3, a0, a1
  slt t0, a0, a1
  sltu t1, a0, a1
  addw t2, a0, a1
  subw t3, a0, a1
  sllw t0, a0, a1
  srlw t1, a0, a1
  sraw t2, a0, a1
  mul t3, a0, a1
  mulh t0, a0, a1
  mulhsu t1, a0, a1
  mulhu t2, a0, a1
  div t3, a0, a1
  divu t0, a0, a1
  rem t1, a0, a1
  remu t2, a0, a1
  mulw t3, a0, a1
  divw t0, a0, a1
  divuw t1, a0, a1
  remw t2, a0, a1
  remuw t3, a0, a1
  addi t0, a0, -2048
  andi t1, a0, 2047
  ori t2, a0, 255
  xori t3, a0, -1
  slti t0, a0, -7
  sltiu t1, a0, 7
  slli t2, a0, 63
  srli t3, a0, 1
  srai t0, a0, 32
  addiw t1, a0, 100
  slliw t2, a0, 31
  srliw t3, a0, 3
  sraiw t0, a0, 5
  lui t1, 1048575
  lui t2, 305419
  li t3, 305419896
  li t0, -1
  li t1, 4096
  li t2, 2047
  mv a2, a0
  not t3, a0
  neg t0, a0
  negw t1, a0
  sext.w t2, a0
  nop
  call helper
loop:
  beq a0, a1, loop
  bne a0, a1, loop
  blt a0, a1, done
  bge a0, a1, done
  bltu a0, a1, loop
  bgeu a0, a1, done
  beqz a0, done
  bnez a0, loop
  bgez a0, done
  bltz a0, done
  blez a0, done
  bgtz a0, done
  beqz a1, trap
  j done
done:
  ld ra, 24(sp)
  addi sp, sp, 32
  ret
trap:
  ebreak`
	fn, errs := rv64Unit(t, "enc: (x, y: u64) -> u64", body)
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	ours, relocs, err := EncodeFunction(fn)
	if err != nil {
		t.Fatal(err)
	}
	theirs := gnuAssemble(t, rv64GNUText(fn))
	if !bytes.Equal(ours, theirs) {
		offset := 0
		for offset < len(ours) && offset < len(theirs) && bytes.Equal(ours[offset:offset+4], theirs[offset:offset+4]) {
			offset += 4
		}
		t.Fatalf("encodings differ at byte %d: ours %x, GNU as %x (ours %d bytes, theirs %d)", offset, ours[offset:min(offset+4, len(ours))], theirs[offset:min(offset+4, len(theirs))], len(ours), len(theirs))
	}
	if len(relocs) != 1 || relocs[0].Kind != "riscv_call_plt" || relocs[0].Symbol != "helper" {
		t.Fatalf("relocations %+v", relocs)
	}
}

// The ELF object is EM_RISCV with the call relocation, and links with the
// GNU linker against a definition of the callee.
func TestRV64ObjectELF(t *testing.T) {
	fn, errs := rv64Unit(t, "twice: (x: u64) -> u64", `
  bind a0 = x
  frame 16
  addi sp, sp, -16
  sd ra, 8(sp)
  call helper
  ld ra, 8(sp)
  addi sp, sp, 16
  ret`)
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	encoded, err := EncodeFunctions([]*Function{fn}, func(s string) string { return s })
	if err != nil {
		t.Fatal(err)
	}
	object, err := WriteObject(ELF, encoded)
	if err != nil {
		t.Fatal(err)
	}
	if machine := binary.LittleEndian.Uint16(object[18:20]); machine != 243 {
		t.Fatalf("e_machine %d, want EM_RISCV (243)", machine)
	}
	if _, err := WriteObject(MachO, encoded); err == nil {
		t.Fatal("Mach-O accepted an rv64 object")
	}
	requireRV64Tools(t, "riscv64-elf-gcc", "riscv64-elf-objdump")
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "unit.o"), object, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "helper.c"), []byte("unsigned long helper(unsigned long x) { return x + x; }\nvoid _start(void) {}\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command(rv64Tool("gcc"), "-march=rv64im", "-mabi=lp64", "-nostdlib", "-o", filepath.Join(dir, "out.elf"), filepath.Join(dir, "helper.c"), filepath.Join(dir, "unit.o")).CombinedOutput(); err != nil {
		t.Fatalf("link: %v\n%s", err, out)
	}
	out, err := exec.Command(rv64Tool("objdump"), "-d", filepath.Join(dir, "out.elf")).CombinedOutput()
	if err != nil {
		t.Fatalf("objdump: %v\n%s", err, out)
	}
	if !strings.Contains(string(out), "<twice>:") || !strings.Contains(string(out), "jalr") {
		t.Fatalf("linked image lacks the unit:\n%s", out)
	}
}

func TestRV64EmitC(t *testing.T) {
	fn, errs := rv64Unit(t, "pick: (x, y: u64) -> u64", "  bind a0 = x\n  bind a1 = y\n  bltu a0, a1, small\n  mv a0, a1\nsmall:\n  ret")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	c := EmitC(fn, "oak_pick", func(s string) string { return "oak_" + s })
	for _, want := range []string{"#if (defined(__riscv) && (__riscv_xlen == 64)) && !defined(OAK_PORTABLE_INTRINSICS)", `"  bltu a0, a1, 1f\n"`, `"  mv a0, a1\n"`, `"1:\n"`, "requires an RV64 target"} {
		if !strings.Contains(c, want) {
			t.Errorf("emitted C lacks %q:\n%s", want, c)
		}
	}
	extern := EmitCExtern(fn, "oak_pick")
	if !strings.Contains(extern, "#if !(defined(__riscv) && (__riscv_xlen == 64)) || defined(OAK_PORTABLE_INTRINSICS)") {
		t.Errorf("extern guard:\n%s", extern)
	}
}

// Span element memory (docs/spec/94-assembler.md §9): the LP64 length
// register is the psABI-widened u32, so a bound needs the normalized copy
// (or, GCC's shape, the raw comparison of two widened u32 parameters); an
// element is addressed through a guarded index scaled by the element
// size, or at a constant offset below a proven minimum length.
const rv64SumDecl = "sum_rv: (v: []u32) -> u32"
const rv64SumBody = `
  bind a0, a1 = v
  clobber t0, t1, t2, t3
  slli t1, a1, 32
  srli t1, t1, 32
  li t0, 0
  li t3, 0
loop:
  bgeu t0, t1, done
  slli t2, t0, 2
  add t2, a0, t2
  lw t2, 0(t2)
  addw t3, t3, t2
  addi t0, t0, 1
  j loop
done:
  mv a0, t3
  ret`

const rv64FirstDecl = "first_rv: (v: []u32) -> u32"
const rv64FirstBody = `
  bind a0, a1 = v
  clobber t0, t1
  slli t1, a1, 32
  srli t1, t1, 32
  li t0, 1
  bltu t1, t0, empty
  lw a0, 0(a0)
  ret
empty:
  ebreak`

func TestRV64SpanMemoryChecker(t *testing.T) {
	for name, c := range map[string][2]string{
		"guarded loop":   {rv64SumDecl, rv64SumBody},
		"minimum length": {rv64FirstDecl, rv64FirstBody},
		// The guard fixpoint (docs/spec/94-assembler.md §9.ae): a label
		// reached from one path keeps that path's guard facts.
		"guard kept through a label reached from one path": {rv64FirstDecl, strings.Replace(rv64FirstBody, "  lw a0, 0(a0)", "again:\n  lw a0, 0(a0)", 1)},
		"store through a span": {"zero_rv: (s: [*]u32) -> u32", `
  bind a0, a1 = s
  clobber t0, t1
  slli t1, a1, 32
  srli t1, t1, 32
  li t0, 1
  bltu t1, t0, empty
  sw zero, 0(a0)
  li a0, 0
  ret
empty:
  ebreak`},
		"owned array in the frame": {"pick_rv: (i: u32) -> u32", `
  bind a0 = i
  clobber t0, t1, t2
  frame 32
  addi sp, sp, -32
  sd zero, 0(sp)
  sd zero, 8(sp)
  li t0, 7
  sw t0, 4(sp)
  addi t1, sp, 0
  slli t0, a0, 32
  srli t0, t0, 32
  li t2, 4
  bgeu t0, t2, trap
  slli t0, t0, 2
  add t0, t1, t0
  lw a0, 0(t0)
  addi sp, sp, 32
  ret
trap:
  ebreak`},
		"span parked across a call": {"walk_rv: (v: []u32) -> u32", `
  bind a0, a1 = v
  clobber t0, t1, t2
  frame 48
  addi sp, sp, -48
  sd ra, 0(sp)
  sd s1, 16(sp)
  sd s2, 24(sp)
  sd s3, 32(sp)
  mv s1, a0
  mv s2, a1
  slli s3, s2, 32
  srli s3, s3, 32
  call helper
  li t0, 0
  bgeu t0, s3, empty
  slli t0, t0, 2
  add t0, s1, t0
  lw a0, 0(t0)
  ld s1, 16(sp)
  ld s2, 24(sp)
  ld s3, 32(sp)
  ld ra, 0(sp)
  addi sp, sp, 48
  ret
empty:
  ebreak`},
		"constant bound within the minimum": {"third_rv: (v: []u64) -> u64", `
  bind a0, a1 = v
  clobber t0, t1, t2
  slli t1, a1, 32
  srli t1, t1, 32
  li t0, 4
  bltu t1, t0, empty
  li t2, 2
  li t0, 4
  bgeu t2, t0, empty
  slli t2, t2, 3
  add t2, a0, t2
  ld a0, 0(t2)
  ret
empty:
  ebreak`},
		// GCC's shape (Oak.RiscV.index_guard_widened, widened_scale): the
		// widened u32 pair compared raw, the index zero-extended and scaled
		// in one shift pair, the element address formed in the base.
		"gcc guarded read": {rv64IndexDecl, rv64IndexBody},
		"gcc guarded byte read": {"index_rv8: (v: []u8, i: u32) -> u8", `
  bind a0, a1 = v
  bind a2 = i
  bgeu a2, a1, trap
  slli a2, a2, 32
  srli a2, a2, 32
  add a0, a0, a2
  lbu a0, 0(a0)
  ret
trap:
  ebreak`},
	} {
		if findings := rv64Check(t, c[0], c[1]); len(findings) != 0 {
			t.Errorf("%s: %v", name, findings)
		}
	}
	rejections := map[string][3]string{
		"no guard": {rv64FirstDecl, "  bind a0, a1 = v\n  lw a0, 0(a0)\n  ret", "without a length guard"},
		// The raw guard proves only the low halves' order: the index must be
		// zero-extended before it scales or addresses.
		"raw guard scaled without zero extension":     {rv64IndexDecl, strings.Replace(strings.Replace(rv64IndexBody, "  slli a5, a2, 32\n", "", 1), "  srli a2, a5, 30\n", "  slli a2, a2, 2\n", 1), "guarded element address"},
		"raw guard unscaled byte address":             {"index_rv8: (v: []u8, i: u32) -> u8", "  bind a0, a1 = v\n  bind a2 = i\n  bgeu a2, a1, trap\n  add a0, a0, a2\n  lbu a0, 0(a0)\n  ret\ntrap:\n  ebreak", "guarded element address"},
		"raw guard on a rewritten index":              {rv64IndexDecl, strings.Replace(rv64IndexBody, "  bgeu a2, a1, trap\n", "  addi a2, a2, 1\n  bgeu a2, a1, trap\n", 1), "guarded element address"},
		"raw guard against a rewritten length":        {rv64IndexDecl, strings.Replace(rv64IndexBody, "  bgeu a2, a1, trap\n", "  addi a1, a1, -1\n  bgeu a2, a1, trap\n", 1), "guarded element address"},
		"raw guard on a u64 index":                    {"index_rv64: (v: []u32, i: u64) -> u32", strings.TrimPrefix(rv64IndexBody, "\n"), "guarded element address"},
		"fused scale of the wrong width":              {rv64IndexDecl, strings.Replace(rv64IndexBody, "  srli a2, a5, 30\n", "  srli a2, a5, 29\n", 1), "guarded element address"},
		"raw length as bound":                         {rv64SumDecl, strings.Replace(rv64SumBody, "  bgeu t0, t1, done", "  bgeu t0, a1, done", 1), "only the sp frame, a bound span base under a length guard, or a guarded element address"},
		"wrong scale":                                 {rv64SumDecl, strings.Replace(rv64SumBody, "  slli t2, t0, 2", "  slli t2, t0, 3", 1), "guarded element address"},
		"width mismatch":                              {rv64SumDecl, strings.Replace(rv64SumBody, "  lw t2, 0(t2)", "  ld t2, 0(t2)", 1), "outside its 4-byte element"},
		"offset past element":                         {rv64SumDecl, strings.Replace(rv64SumBody, "  lw t2, 0(t2)", "  lw t2, 4(t2)", 1), "outside its 4-byte element"},
		"store to a view":                             {rv64FirstDecl, strings.Replace(rv64FirstBody, "  lw a0, 0(a0)", "  sw t0, 0(a0)\n  li a0, 0", 1), "read-only view"},
		"guard lost at a label another path skips to": {rv64FirstDecl, strings.Replace(rv64FirstBody, "  bltu t1, t0, empty\n  lw a0, 0(a0)", "  beqz t0, again\n  bltu t1, t0, empty\nagain:\n  lw a0, 0(a0)", 1), "without a length guard"},
		"past the minimum":                            {rv64FirstDecl, strings.Replace(rv64FirstBody, "  lw a0, 0(a0)", "  lw a0, 4(a0)", 1), "reaches past the 1 elements"},
		"guard on the wrong register":                 {rv64SumDecl, strings.Replace(rv64SumBody, "  slli t2, t0, 2", "  slli t2, t3, 2", 1), "guarded element address"},
		"bound base after a call":                     {"walk_rv: (v: []u32) -> u32", "  bind a0, a1 = v\n  clobber t0, t1\n  frame 48\n  addi sp, sp, -48\n  sd ra, 0(sp)\n  sd s2, 24(sp)\n  sd s3, 32(sp)\n  mv s2, a1\n  slli s3, s2, 32\n  srli s3, s3, 32\n  call helper\n  li t0, 0\n  bgeu t0, s3, empty\n  slli t0, t0, 2\n  add t0, a0, t0\n  lw a0, 0(t0)\n  ld s2, 24(sp)\n  ld s3, 32(sp)\n  ld ra, 0(sp)\n  addi sp, sp, 48\n  ret\nempty:\n  ebreak", "only the sp frame, a bound span base under a length guard, or a guarded element address"},
		"clobbered raw length normalized":             {"walk_rv: (v: []u32) -> u32", "  bind a0, a1 = v\n  clobber t0, t1\n  frame 32\n  addi sp, sp, -32\n  sd ra, 0(sp)\n  sd s1, 16(sp)\n  mv s1, a0\n  call helper\n  slli t1, a1, 32\n  srli t1, t1, 32\n  li t0, 0\n  bgeu t0, t1, empty\n  slli t0, t0, 2\n  add t0, s1, t0\n  lw a0, 0(t0)\n  ld s1, 16(sp)\n  ld ra, 0(sp)\n  addi sp, sp, 32\n  ret\nempty:\n  ebreak", "neither bound nor written"},
		"frame array past the frame":                  {"pick_rv: (i: u32) -> u32", "  bind a0 = i\n  clobber t0, t1, t2\n  frame 16\n  addi sp, sp, -16\n  addi t1, sp, 0\n  li t2, 5\n  bgeu a0, t2, trap\n  slli t0, a0, 2\n  add t0, t1, t0\n  lw a0, 0(t0)\n  addi sp, sp, 16\n  ret\ntrap:\n  ebreak", "guarded element address"},
		"frame array without a guard":                 {"pick_rv: (i: u32) -> u32", "  bind a0 = i\n  clobber t0, t1\n  frame 16\n  addi sp, sp, -16\n  addi t1, sp, 0\n  slli t0, a0, 2\n  add t0, t1, t0\n  lw a0, 0(t0)\n  addi sp, sp, 16\n  ret", "guarded element address"},
		"frame array wrong scale":                     {"pick_rv: (i: u32) -> u32", "  bind a0 = i\n  clobber t0, t1, t2\n  frame 16\n  addi sp, sp, -16\n  addi t1, sp, 0\n  li t2, 4\n  bgeu a0, t2, trap\n  slli t0, a0, 3\n  add t0, t1, t0\n  lw a0, 0(t0)\n  addi sp, sp, 16\n  ret\ntrap:\n  ebreak", "guarded element address"},
	}
	for name, c := range rejections {
		findings := rv64Check(t, c[0], c[1])
		if len(findings) == 0 {
			t.Errorf("%s: accepted", name)
			continue
		}
		if !strings.Contains(strings.Join(findings, "\n"), c[2]) {
			t.Errorf("%s: findings %v lack %q", name, findings, c[2])
		}
	}
}

// GCC's guarded element read of `oak_0index` at -O1 (docs/spec/94-assembler.md
// §9, span element memory): the psABI pair compared raw, the fused
// zero-extend-and-scale, the address in the base register.
const rv64IndexDecl = "index_rv: (v: []u32, i: u32) -> u32"
const rv64IndexBody = `
  bind a0, a1 = v
  bind a2 = i
  clobber a5
  bgeu a2, a1, trap
  slli a5, a2, 32
  srli a2, a5, 30
  add a0, a0, a2
  lw a0, 0(a0)
  ret
trap:
  ebreak`

func TestRV64SpanMemoryVerify(t *testing.T) {
	v := rv64Verify(t, rv64IndexDecl, "{ v[i] }", rv64IndexBody)
	if v.Kind != VerdictProven {
		t.Errorf("gcc guarded read: %s (%s)", v.Kind, v.Message)
	}
	v = rv64Verify(t, rv64IndexDecl, "{ v[i + u32(1)] }", rv64IndexBody)
	if v.Kind != VerdictMismatch {
		t.Errorf("gcc guarded read mismatch not reported: %s (%s)", v.Kind, v.Message)
	}
	// GCC's guarded store (`oak_store`): the same shape, the element written
	// and proven as span memory (spanStoreRV64); a wrong value is a mismatch.
	storeDecl := "store_rv: (v: [*]u32, i: u32, x: u32) -> ()"
	storeBody := strings.Replace(strings.Replace(rv64IndexBody, "  lw a0, 0(a0)\n", "  sw a3, 0(a0)\n", 1), "  bind a2 = i\n", "  bind a2 = i\n  bind a3 = x\n", 1)
	v = rv64Verify(t, storeDecl, "{ v[i] = x }", storeBody)
	if v.Kind != VerdictProven || !strings.Contains(v.Message, "the span memory it writes (v)") {
		t.Errorf("gcc guarded store: %s (%s)", v.Kind, v.Message)
	}
	v = rv64Verify(t, storeDecl, "{ v[i] = x + u32(1) }", storeBody)
	if v.Kind != VerdictMismatch {
		t.Errorf("gcc guarded store mismatch not reported: %s (%s)", v.Kind, v.Message)
	}
	v = rv64Verify(t, rv64FirstDecl, "{ v[0] }", rv64FirstBody)
	if v.Kind != VerdictProven {
		t.Errorf("first element: %s (%s)", v.Kind, v.Message)
	}
	v = rv64Verify(t, rv64FirstDecl, "{ v[0] + u32(1) }", rv64FirstBody)
	if v.Kind != VerdictMismatch {
		t.Errorf("first element mismatch not reported: %s (%s)", v.Kind, v.Message)
	}
	// The data-dependent element loop is coupled inductively: the 64-bit
	// counter is the zero-extended i, the W-form accumulator the
	// sign-extended total (docs/spec/94-assembler.md §9).
	v = rv64Verify(t, rv64SumDecl, "{\n  total: u32 = u32(0)\n  i: u32 = u32(0)\n  while i < len(v) {\n    total = total + v[i]\n    i = i + u32(1)\n  }\n  total\n}", rv64SumBody)
	if v.Kind != VerdictProven {
		t.Errorf("span sum: %s (%s)", v.Kind, v.Message)
	}
}

// The F and D extensions under LP64D (docs/spec/94-assembler.md §9): f32/f64
// parameters in fa0–fa7, the result in fa0, fs0–fs11 under the frame
// obligation, ft* and fa* clobberable; a unit touching the floating-point
// file is checked and trusted (the verifier's terms are integers).
const rv64FmaDecl = "fma_rv: (a, b, c: f64) -> f64"
const rv64FmaBody = `
  bind fa0 = a
  bind fa1 = b
  bind fa2 = c
  fmadd.d fa0, fa0, fa1, fa2
  ret`

func TestRV64FloatChecker(t *testing.T) {
	accept := map[string][2]string{
		"fused multiply-add": {rv64FmaDecl, rv64FmaBody},
		"mixed integer and float contract": {"scale_rv: (n: u32, x: f64) -> f64", `
  bind a0 = n
  bind fa0 = x
  clobber ft0
  fcvt.d.wu ft0, a0
  fmul.d fa0, fa0, ft0, rne
  ret`},
		"callee-saved fs0 saved and restored": {"hyp_rv: (x, y: f64) -> f64", `
  bind fa0 = x
  bind fa1 = y
  frame 16
  addi sp, sp, -16
  fsd fs0, 8(sp)
  fmul.d fs0, fa0, fa0
  fmadd.d fa0, fa1, fa1, fs0
  fsqrt.d fa0, fa0
  fld fs0, 8(sp)
  addi sp, sp, 16
  ret`},
		"comparison writes an integer result": {"below_rv: (x, y: f64) -> Bool", `
  bind fa0 = x
  bind fa1 = y
  flt.d a0, fa0, fa1
  ret`},
		"f32 through the file": {"half_rv: (x: f32) -> f32", `
  bind fa0 = x
  clobber ft0
  fcvt.s.w ft0, zero
  fadd.s fa0, fa0, ft0
  ret`},
	}
	for name, c := range accept {
		if findings := rv64Check(t, c[0], c[1]); len(findings) != 0 {
			t.Errorf("%s: %v", name, findings)
		}
	}
	reject := map[string][3]string{
		"wrong contract register":      {rv64FmaDecl, strings.Replace(rv64FmaBody, "bind fa1 = b", "bind fa3 = b", 1), "must be bound to fa1"},
		"integer register for a float": {rv64FmaDecl, strings.Replace(rv64FmaBody, "bind fa0 = a", "bind a0 = a", 1), "must be bound to fa0"},
		"unbound temporary":            {rv64FmaDecl, strings.Replace(rv64FmaBody, "  fmadd.d fa0, fa0, fa1, fa2", "  fmul.d ft0, fa0, fa1\n  fadd.d fa0, ft0, fa2", 1), "write to ft0"},
		"callee-saved unsaved":         {rv64FmaDecl, strings.Replace(rv64FmaBody, "  fmadd.d fa0, fa0, fa1, fa2", "  fmul.d fs0, fa0, fa1\n  fadd.d fa0, fs0, fa2", 1), "callee-saved (fs0"},
		"clobber callee-saved":         {rv64FmaDecl, "  clobber fs1\n" + rv64FmaBody, "callee-saved"},
		"result never written":         {"zero_rv: (x: f64) -> f64", "  bind fa0 = x\n  clobber ft0\n  fmv.d.x ft0, zero\n  ret", ""},
		"float memory off the frame":   {"peek_rv: (x: f64) -> f64", "  bind fa0 = x\n  fld fa0, 0(a0)\n  ret", "only the sp frame"},
		"contract exhausted":           {"many_rv: (a, b, c, d, e, f, g, h, i: f64) -> f64", "  ret", "fa0–fa7 is exhausted"},
	}
	for name, c := range reject {
		findings := rv64Check(t, c[0], c[1])
		if name == "result never written" {
			// fa0 is bound (the parameter) so a plain ret returns x: legal.
			if len(findings) != 0 {
				t.Errorf("%s: %v", name, findings)
			}
			continue
		}
		if len(findings) == 0 {
			t.Errorf("%s: accepted", name)
			continue
		}
		if !strings.Contains(strings.Join(findings, "\n"), c[2]) {
			t.Errorf("%s: findings %v lack %q", name, findings, c[2])
		}
	}
	// Parse-time shape errors.
	for _, bad := range []string{"  fadd.d fa0, fa1", "  fadd.d fa0, a0, fa1", "  fmadd.d fa0, fa1, fa2", "  fadd.d fa0, fa1, fa2, nearest", "  fld a0, 0(sp)"} {
		if _, errs := rv64Unit(t, rv64FmaDecl, "  bind fa0 = a\n  bind fa1 = b\n  bind fa2 = c\n"+bad+"\n  ret"); len(errs) == 0 {
			t.Errorf("%q parsed", strings.TrimSpace(bad))
		}
	}
	// Verified up to the IEEE operations (asm/rv64_verify_float.go): the
	// fused unit is fma(a, b, c), and a body that spells the two
	// operations a * b + c is a mismatch (the backends never contract).
	fn, _ := rv64Unit(t, rv64FmaDecl, rv64FmaBody)
	sig, _ := parseSignature(rv64FmaDecl)
	fused, err := parseSignatureWithBody(rv64FmaDecl + " = { fma(a, b, c) }")
	if err != nil {
		t.Fatal(err)
	}
	if v := Verify(fn, sig, fused.Body); v.Kind != VerdictProven {
		t.Errorf("float unit verdict %s (%s), want proven", v.Kind, v.Message)
	}
	separate, err := parseSignatureWithBody(rv64FmaDecl + " = { a * b + c }")
	if err != nil {
		t.Fatal(err)
	}
	if v := Verify(fn, sig, separate.Body); v.Kind != VerdictMismatch {
		t.Errorf("float unit verdict %s (%s), want mismatch", v.Kind, v.Message)
	}
}

// Every F/D mnemonic of the lane agrees with GNU as under lp64d.
func TestRV64FloatEncoderAgreesWithGNUAs(t *testing.T) {
	requireRV64Tools(t, "riscv64-elf-as", "riscv64-elf-objcopy")
	body := `
  bind fa0 = x
  bind fa1 = y
  bind a0 = n
  clobber ft0, ft1, ft2, t0, t1
  frame 32
  addi sp, sp, -32
  fsd fs0, 24(sp)
  fld fs0, 24(sp)
  fcvt.s.d ft2, fa0
  fsw ft2, 16(sp)
  flw ft2, 16(sp)
  fadd.d ft0, fa0, fa1
  fsub.d ft1, fa0, fa1, rne
  fmul.d ft2, fa0, fa1, rtz
  fdiv.d ft0, fa0, fa1, rdn
  fsqrt.d ft1, fa0, rup
  fmin.d ft2, fa0, fa1
  fmax.d ft0, fa0, fa1
  fsgnj.d ft1, fa0, fa1
  fsgnjn.d ft2, fa0, fa1
  fsgnjx.d ft0, fa0, fa1
  fmadd.d ft1, fa0, fa1, ft0
  fmsub.d ft2, fa0, fa1, ft0, rmm
  fnmadd.d ft0, fa0, fa1, ft1
  fnmsub.d ft1, fa0, fa1, ft2
  feq.d t0, fa0, fa1
  flt.d t1, fa0, fa1
  fle.d t0, fa0, fa1
  fclass.d t1, fa0
  fmv.x.d t0, fa0
  fmv.d.x ft0, a0
  fcvt.w.d t1, fa0, rtz
  fcvt.wu.d t0, fa0
  fcvt.l.d t1, fa0
  fcvt.lu.d t0, fa0
  fcvt.d.w ft1, a0
  fcvt.d.wu ft2, a0
  fcvt.d.l ft0, a0
  fcvt.d.lu ft1, a0
  fcvt.s.d ft2, fa0
  fcvt.d.s ft0, ft2
  fadd.s ft1, ft2, ft2
  fsub.s ft0, ft2, ft2
  fmul.s ft1, ft2, ft2
  fdiv.s ft0, ft2, ft2
  fsqrt.s ft1, ft2
  fmin.s ft0, ft2, ft2
  fmax.s ft1, ft2, ft2
  fsgnj.s ft0, ft2, ft2
  fmadd.s ft1, ft2, ft2, ft0
  feq.s t0, ft2, ft2
  flt.s t1, ft2, ft2
  fle.s t0, ft2, ft2
  fclass.s t1, ft2
  fmv.x.w t0, ft2
  fmv.w.x ft0, a0
  fcvt.w.s t1, ft2
  fcvt.wu.s t0, ft2
  fcvt.l.s t1, ft2
  fcvt.lu.s t0, ft2
  fcvt.s.w ft1, a0
  fcvt.s.wu ft0, a0
  fcvt.s.l ft1, a0
  fcvt.s.lu ft0, a0
  fmv.d fa0, ft0
  addi sp, sp, 32
  ret`
	body = strings.Replace(body, "  fmv.d fa0, ft0\n", "  fsgnj.d fa0, ft0, ft0\n", 1)
	fn, errs := rv64Unit(t, "fenc: (x, y: f64, n: u32) -> f64", body)
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	sig, _ := parseSignature("fenc: (x, y: f64, n: u32) -> f64")
	if findings := Check(fn, sig, nil); len(findings) != 0 {
		t.Fatalf("checker: %v", findings)
	}
	ours, _, err := EncodeFunction(fn)
	if err != nil {
		t.Fatal(err)
	}
	theirs := gnuAssembleWith(t, rv64GNUText(fn), "rv64imfd", "lp64d")
	if !bytes.Equal(ours, theirs) {
		offset := 0
		for offset < len(ours) && offset < len(theirs) && bytes.Equal(ours[offset:offset+4], theirs[offset:offset+4]) {
			offset += 4
		}
		t.Fatalf("encodings differ at byte %d: ours %x, GNU as %x", offset, ours[offset:min(offset+4, len(ours))], theirs[offset:min(offset+4, len(theirs))])
	}
}

// Composites under the LP64 psABI (docs/spec/94-assembler.md §9): a record
// of up to 16 bytes binds one chunk per 8 bytes, a larger one its
// address (a readable region of its size); a result of up to 16 bytes
// leaves in a0 and a1, a larger one is written through the area whose
// address arrives as the hidden first argument in a0.
func TestRV64CheckerComposites(t *testing.T) {
	composites := map[string]Composite{
		"Point": {Size: 8, Fields: []CompositeField{{Name: "x", Offset: 0, Size: 4, Scalar: "i32"}, {Name: "y", Offset: 4, Size: 4, Scalar: "i32"}}},
		"Pair":  {Size: 16, Fields: []CompositeField{{Name: "lo", Offset: 0, Size: 8, Scalar: "u64"}, {Name: "hi", Offset: 8, Size: 8, Scalar: "u64"}}},
		"Wide":  {Size: 24, Fields: []CompositeField{{Name: "a", Offset: 0, Size: 8, Scalar: "u64"}, {Name: "b", Offset: 8, Size: 8, Scalar: "u64"}, {Name: "c", Offset: 16, Size: 4, Scalar: "u32"}}},
	}
	check := func(decl, body string, twoChunk map[string]bool) []string {
		fn, errs := rv64Unit(t, decl, body)
		if len(errs) != 0 {
			t.Fatalf("parse: %v", errs)
		}
		fn.Composites = composites
		fn.TwoChunkResults = twoChunk
		sig, err := parseSignature(decl)
		if err != nil {
			t.Fatal(err)
		}
		return Check(fn, sig, map[string]bool{"helper": true, "pair_of": true})
	}
	accepted := map[string][2]string{
		"one chunk in and out": {"shift_rv: (p: Point) -> Point", `
  bind a0 = p
  clobber t0
  frame 16
  addi sp, sp, -16
  sd a0, 0(sp)
  lw t0, 0(sp)
  addiw t0, t0, 1
  sw t0, 0(sp)
  ld a0, 0(sp)
  addi sp, sp, 16
  ret`},
		"two chunks swapped": {"swap_rv: (p: Pair) -> Pair", `
  bind a0, a1 = p
  clobber t0
  mv t0, a0
  mv a0, a1
  mv a1, t0
  ret`},
		"by reference read": {"wide_c_rv: (w: Wide) -> u32", `
  bind a0 = w
  lw a0, 16(a0)
  ret`},
		"result area written": {"make_rv: (k: u64) -> Wide", `
  bind a1 = k
  sd a1, 0(a0)
  sd a1, 8(a0)
  sw a1, 16(a0)
  ret`},
		"two-chunk callee result read": {"hi_rv: (k: u64) -> u64", `
  bind a0 = k
  frame 16
  addi sp, sp, -16
  sd ra, 8(sp)
  call pair_of
  mv a0, a1
  ld ra, 8(sp)
  addi sp, sp, 16
  ret`},
	}
	for name, c := range accepted {
		if findings := check(c[0], c[1], map[string]bool{"pair_of": true}); len(findings) != 0 {
			t.Errorf("%s: %v", name, findings)
		}
	}
	rejected := map[string][3]string{
		"two chunks bound alone":      {"swap_rv: (p: Pair) -> Pair", "  bind a0 = p\n  ret", "arrives as two chunks"},
		"one chunk bound as two":      {"shift_rv: (p: Point) -> Point", "  bind a0, a1 = p\n  ret", "arrives in a0 alone"},
		"second chunk not written":    {"pair_rv: (k: u64) -> Pair", "  bind a0 = k\n  ret", "second chunk a1"},
		"store through the reference": {"wide_c_rv: (w: Wide) -> u32", "  bind a0 = w\n  sw a0, 16(a0)\n  lw a0, 16(a0)\n  ret", "read-only"},
		"past the reference":          {"wide_c_rv: (w: Wide) -> u32", "  bind a0 = w\n  lw a0, 24(a0)\n  ret", "outside its 24-byte element"},
		"past the result area":        {"make_rv: (k: u64) -> Wide", "  bind a1 = k\n  sd a1, 24(a0)\n  ret", "outside its 24-byte element"},
		"a1 after an unknown callee":  {"hi_rv: (k: u64) -> u64", "  bind a0 = k\n  frame 16\n  addi sp, sp, -16\n  sd ra, 8(sp)\n  call helper\n  mv a0, a1\n  ld ra, 8(sp)\n  addi sp, sp, 16\n  ret", "neither bound nor written"},
	}
	for name, c := range rejected {
		findings := check(c[0], c[1], map[string]bool{"pair_of": true})
		if len(findings) == 0 {
			t.Errorf("%s: accepted", name)
			continue
		}
		if !strings.Contains(strings.Join(findings, "\n"), c[2]) {
			t.Errorf("%s: findings %v lack %q", name, findings, c[2])
		}
	}
}
