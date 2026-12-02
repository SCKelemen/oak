package compiler

import (
	"fmt"
	"regexp"
	"runtime"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/target"
)

// Instruction realizations of the bits package on the native AArch64 lane
// (docs/spec/74-bits.md §3, docs/spec/94-assembler.md §9 "Instruction
// realizations"): which instructions each operation lowers to at each
// width, that every one keeps a proven verdict against the Oak body as
// written, that a call disappears into its caller, and that a body one
// constant away from an idiom is left alone.

// bitsNativeName is the program-internal name of a bits function: the
// package prefix, and the letter after each underscore doubled.
func bitsNativeName(function string) string {
	return "bits__" + strings.ReplaceAll(function, "_", "_u")
}

// nativeMnemonics lists a lowered function's instructions in order.
func nativeMnemonics(fn *asm.Function) []string {
	var out []string
	for _, item := range fn.Items {
		if ins, isIns := item.(asm.Instruction); isIns {
			mnemonic := ins.Mnemonic
			if mnemonic == "b." {
				mnemonic += ins.Cond
			}
			out = append(out, mnemonic)
		}
	}
	return out
}

// bitsNativeSelection is the instruction sequence of each realized
// operation, the return aside. A narrow operand is masked on entry (the
// ABI leaves its upper bits unspecified) and a narrow result on exit;
// AArch64 has no scalar population count, so `count_ones` is the four
// instructions through a vector register that a C compiler selects.
var bitsNativeSelection = map[string]string{
	"count_ones_u8":  "and fmov cnt addv umov",
	"count_ones_u16": "and fmov cnt addv umov",
	"count_ones_u32": "fmov cnt addv umov",
	"count_ones_u64": "fmov cnt addv umov",

	"leading_zeros_u8":  "and clz sub",
	"leading_zeros_u16": "and clz sub",
	"leading_zeros_u32": "clz",
	"leading_zeros_u64": "clz mov",

	"trailing_zeros_u8":  "and orr rbit clz",
	"trailing_zeros_u16": "and orr rbit clz",
	"trailing_zeros_u32": "rbit clz",
	"trailing_zeros_u64": "rbit clz mov",

	"bit_len_u8":  "and movz clz sub",
	"bit_len_u16": "and movz clz sub",
	"bit_len_u32": "movz clz sub",
	"bit_len_u64": "movz clz sub",

	"reverse_bits_u8":  "and rbit lsr and",
	"reverse_bits_u16": "and rbit lsr and",
	"reverse_bits_u32": "rbit",
	"reverse_bits_u64": "rbit",

	"reverse_bytes_u16": "and rev lsr and",
	"reverse_bytes_u32": "rev",
	"reverse_bytes_u64": "rev",

	"rotate_right_u8":  "and orr orr orr ror and",
	"rotate_left_u8":   "and orr orr orr neg ror and",
	"rotate_right_u16": "and orr ror and mov",
	"rotate_left_u16":  "and orr neg ror and mov",
	"rotate_right_u32": "ror",
	"rotate_left_u32":  "neg ror",
	"rotate_right_u64": "mov ror",
	"rotate_left_u64":  "neg ror",

	"mul_wide_u64": "sub umulh mul mov add",
}

// bitsNativeRealizations is the instruction expression each operation the
// search realizes is proven equal to. The operations absent from it reach
// their instructions through these, expanded at the call: the narrow
// counts and `bit_len`.
var bitsNativeRealizations = map[string]string{
	"count_ones_u32":     "arm64.cnt32(x)",
	"count_ones_u64":     "u32_trunc_u64(arm64.cnt64(x))",
	"count_ones_u8":      "arm64.cnt32(u32(x))",
	"count_ones_u16":     "arm64.cnt32(u32(x))",
	"leading_zeros_u32":  "arm64.clz32(x)",
	"leading_zeros_u64":  "u32_trunc_u64(arm64.clz64(x))",
	"leading_zeros_u8":   "arm64.clz32(u32(x)) - u32(24)",
	"leading_zeros_u16":  "arm64.clz32(u32(x)) - u32(16)",
	"trailing_zeros_u32": "arm64.clz32(arm64.rbit32(x))",
	"trailing_zeros_u64": "u32_trunc_u64(arm64.clz64(arm64.rbit64(x)))",
	"trailing_zeros_u8":  "arm64.clz32(arm64.rbit32(u32(x) | u32(256)))",
	"trailing_zeros_u16": "arm64.clz32(arm64.rbit32(u32(x) | u32(65536)))",
	"reverse_bits_u8":    "u8_trunc_u32(arm64.rbit32(u32(x)) >> 24)",
	"reverse_bits_u16":   "u16_trunc_u32(arm64.rbit32(u32(x)) >> 16)",
	"reverse_bits_u32":   "arm64.rbit32(x)",
	"reverse_bits_u64":   "arm64.rbit64(x)",
	"reverse_bytes_u16":  "u16_trunc_u32(arm64.rev32(u32(x)) >> 16)",
	"reverse_bytes_u32":  "arm64.rev32(x)",
	"reverse_bytes_u64":  "arm64.rev64(x)",
	"rotate_right_u8":    "u8_trunc_u32(arm64.rorv32(u32(x) | (u32(x) << 8) | (u32(x) << 16) | (u32(x) << 24), count))",
	"rotate_left_u8":     "u8_trunc_u32(arm64.rorv32(u32(x) | (u32(x) << 8) | (u32(x) << 16) | (u32(x) << 24), u32(0) - count))",
	"rotate_right_u16":   "u16_trunc_u32(arm64.rorv32(u32(x) | (u32(x) << 16), count))",
	"rotate_left_u16":    "u16_trunc_u32(arm64.rorv32(u32(x) | (u32(x) << 16), u32(0) - count))",
	"rotate_right_u32":   "arm64.rorv32(x, count)",
	"rotate_left_u32":    "arm64.rorv32(x, u32(0) - count)",
	"rotate_right_u64":   "arm64.rorv64(x, u64(count))",
	"rotate_left_u64":    "arm64.rorv64(x, u64(u32(0) - count))",
	"mul_wide_u64":       "bits__ProductU64 { high: arm64.umulh(a, b), low: a * b }",
}

// bitsNativeModel lowers the program that calls every operation once.
func bitsNativeModel(t *testing.T) (*SemanticModel, []string) {
	t.Helper()
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/bits-selection\noak 0.1.0\n",
		"main.oak": bitsNativeProgram(),
	})
	var infos []string
	comp := New().WithPackageDir(root).WithTarget(target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}).WithNativeBodies().WithNativeAsm().
		WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
			if d.Source == "native" {
				infos = append(infos, d.Message)
			}
		})
	model, err := comp.SemanticModel().Get()
	if err != nil {
		t.Fatalf("native lowering: %v\n%s", err, strings.Join(infos, "\n"))
	}
	return model, infos
}

// Each operation lowers to its instruction, and the body that holds it is
// proven equal to the portable definition.
func TestNativeShapesBitsInstructionSelection(t *testing.T) {
	model, infos := bitsNativeModel(t)
	units := map[string]*asm.Function{}
	for _, fn := range model.AsmFunctions {
		units[fn.Name] = fn
	}
	for function, want := range bitsNativeSelection {
		unit := units[bitsNativeName(function)]
		if unit == nil {
			t.Errorf("bits.%s was not lowered natively", function)
			continue
		}
		got := nativeMnemonics(unit)
		if len(got) == 0 || got[len(got)-1] != "ret" {
			t.Errorf("bits.%s does not end in a return: %v", function, got)
			continue
		}
		if body := strings.Join(got[:len(got)-1], " "); body != want {
			t.Errorf("bits.%s lowers to %q, want %q", function, body, want)
		}
		if verdict, judged := model.NativeVerdicts[bitsNativeName(function)]; !judged || verdict.Kind != asm.VerdictProven {
			t.Errorf("bits.%s is not proven equal to its Oak body: %s", function, verdict.Message)
		}
	}
	// What the search realized, and as what.
	realized := map[string]string{}
	line := regexp.MustCompile(`^native backend: bits__(\w+) is realized as (.*?): proven equal to its Oak body`)
	for _, info := range infos {
		if match := line.FindStringSubmatch(info); match != nil {
			realized[strings.ReplaceAll(match[1], "_u", "_")] = match[2]
		}
	}
	for function, want := range bitsNativeRealizations {
		if got := realized[function]; got != want {
			t.Errorf("bits.%s is realized as %q, want %q", function, got, want)
		}
	}
	for function, got := range realized {
		if _, expected := bitsNativeRealizations[function]; !expected {
			t.Errorf("bits.%s is realized as %q, which this test does not pin", function, got)
		}
	}
	// No verdict here is weaker than a proof: not one of the 45 bits
	// bodies, and not a caller that holds their instructions.
	judged := 0
	for name, verdict := range model.NativeVerdicts {
		if !strings.HasPrefix(name, "bits__") && name != "main" && !strings.HasPrefix(name, "next_power_is_") {
			continue // the rest of the program: the standard library's other bodies
		}
		judged++
		if verdict.Kind != asm.VerdictProven {
			t.Errorf("%s: %s", name, verdict.Message)
		}
	}
	if judged != 45+1+4 {
		t.Errorf("%d bits bodies and callers were judged, want 50", judged)
	}
}

// A call to a realized operation is the instruction in the caller: main
// calls every operation and keeps a call only to the ones with no single
// instruction.
func TestNativeShapesBitsCallsDisappear(t *testing.T) {
	model, _ := bitsNativeModel(t)
	var main *asm.Function
	for _, fn := range model.AsmFunctions {
		if fn.Name == "main" {
			main = fn
		}
	}
	if main == nil {
		t.Fatal("main was not lowered natively")
	}
	inlined := map[string]bool{}
	for function := range bitsNativeSelection {
		inlined[bitsNativeName(function)] = true
	}
	counts := map[string]int{}
	for _, item := range main.Items {
		ins, isIns := item.(asm.Instruction)
		if !isIns {
			continue
		}
		counts[ins.Mnemonic]++
		if ins.Mnemonic != "bl" || len(ins.Operands) == 0 {
			continue
		}
		if callee, isSymbol := ins.Operands[0].(asm.Symbol); isSymbol && inlined[callee.Name] {
			t.Errorf("main calls %s; its instruction belongs in the caller", callee.Name)
		}
	}
	// Four widths of each count and reversal, the 32- and 64-bit product.
	for mnemonic, least := range map[string]int{"cnt": 4, "clz": 12, "rbit": 8, "rev": 3, "ror": 8, "umulh": 1} {
		if counts[mnemonic] < least {
			t.Errorf("main holds %d %s instruction(s), want at least %d", counts[mnemonic], mnemonic, least)
		}
	}
	if verdict := model.NativeVerdicts["main"]; verdict.Kind != asm.VerdictProven {
		t.Errorf("main is not proven: %s", verdict.Message)
	}
}

// nativeIdiomProgram holds user functions that are instructions in other
// spellings — operands commuted, masks on the other side, locals renamed —
// and functions one constant away from each. `pub` keeps the source
// inliner from folding them into main.
const nativeIdiomProgram = `
pub ones: (v: u32): u32 {
  a: u32 = v - (u32(0x55555555) & (v >> 1))
  b: u32 = ((a >> 2) & 0x33333333) + (0x33333333 & a)
  c: u32 = 0x0F0F0F0F & ((b >> 4) + b)
  (0x01010101 * c) >> 24
}

pub ones_near: (v: u32): u32 {
  a: u32 = v - (u32(0x55555555) & (v >> 1))
  b: u32 = ((a >> 2) & 0x33333333) + (0x33333331 & a)
  c: u32 = 0x0F0F0F0F & ((b >> 4) + b)
  (0x01010101 * c) >> 24
}

pub swap: (v: u32): u32 = (v >> 24) | ((v >> 8) & 0x0000FF00) | ((v << 8) & 0x00FF0000) | (v << 24)

pub swap_near: (v: u32): u32 = (v >> 24) | ((v >> 8) & 0x0000FF00) | ((v << 8) & 0x00FE0000) | (v << 24)

pub mirror: (v: u64): u64 {
  a: u64 = ((v & 0x5555555555555555) << 1) | ((v >> 1) & 0x5555555555555555)
  b: u64 = ((a & 0x3333333333333333) << 2) | ((a >> 2) & 0x3333333333333333)
  c: u64 = ((b & 0x0F0F0F0F0F0F0F0F) << 4) | ((b >> 4) & 0x0F0F0F0F0F0F0F0F)
  d: u64 = ((c & 0x00FF00FF00FF00FF) << 8) | ((c >> 8) & 0x00FF00FF00FF00FF)
  e: u64 = ((d & 0x0000FFFF0000FFFF) << 16) | ((d >> 16) & 0x0000FFFF0000FFFF)
  (e << 32) | (e >> 32)
}

pub mirror_near: (v: u64): u64 {
  a: u64 = ((v & 0x5555555555555555) << 1) | ((v >> 1) & 0x5555555555555555)
  b: u64 = ((a & 0x3333333333333333) << 2) | ((a >> 2) & 0x3333333333333333)
  c: u64 = ((b & 0x0F0F0F0F0F0F0F0F) << 4) | ((b >> 4) & 0x0F0F0F0F0F0F0F0F)
  d: u64 = ((c & 0x00FF00FF00FF00FF) << 8) | ((c >> 8) & 0x00FF00FF00FF00FF)
  e: u64 = ((d & 0x0000FFFF0000FFFF) << 16) | ((d >> 16) & 0x0000FFFF0000FFFE)
  (e << 32) | (e >> 32)
}

pub turn: (v: u32, n: u32): u32 = (v >> ((u32(32) - (n & 31)) & 31)) | (v << (n & 31))

pub turn_near: (v: u32, n: u32): u32 = (v >> ((u32(32) - (n & 31)) & 31)) | (v << (n & 30))

pub top: (p: u64, q: u64): u64 {
  ph: u64 = p >> 32
  pl: u64 = 0xFFFFFFFF & p
  qh: u64 = q >> 32
  ql: u64 = 0xFFFFFFFF & q
  mid: u64 = ((ql * pl) >> 32) + ql * ph
  far: u64 = qh * pl + (0xFFFFFFFF & mid)
  (far >> 32) + ((mid >> 32) + qh * ph)
}

pub top_near: (p: u64, q: u64): u64 {
  pl: u64 = p & 0xFFFFFFFF
  ph: u64 = p >> 32
  ql: u64 = q & 0xFFFFFFFF
  qh: u64 = q >> 32
  mid: u64 = ph * ql + ((pl * ql) >> 32)
  far: u64 = (mid & 0x7FFFFFFF) + pl * qh
  ph * qh + (mid >> 32) + (far >> 32)
}

mix: (acc: u64, value: u64): u64 = (acc ^ value) * u64(1099511628211)

main: (): i32 {
  assert(ones(u32(0xF00F0001)) == u32(9))
  assert(swap(u32(0x11223344)) == u32(0x44332211))
  assert(mirror(u64(1)) == u64(9223372036854775808))
  assert(turn(u32(0x80000001), u32(33)) == u32(3))
  assert(top(u64(18446744073709551600), u64(1311768467463790321)) == u64(1311768467463790319))
  acc: u64 = u64(14695981039346656037)
  x: u64 = u64(0x0123456789ABCDEF)
  i: u32 = 0
  while i < u32(64) {
    x = x * u64(6364136223846793005) + u64(1442695040888963407)
    acc = mix(acc, u64(ones_near(u32_trunc_u64(x))))
    acc = mix(acc, u64(swap_near(u32_trunc_u64(x >> 7))))
    acc = mix(acc, mirror_near(x))
    acc = mix(acc, u64(turn_near(u32_trunc_u64(x), i)))
    acc = mix(acc, top_near(x, acc))
    acc = mix(acc, u64(ones(u32_trunc_u64(x))) + mirror(x) + top(x, acc))
    i = i + u32(1)
  }
  i32_bits_u32(u32_trunc_u64(acc % u64(100))) + 100
}
`

// A different spelling of an idiom is still the instruction, since the
// search compares values and not shapes; a body one constant away is not
// equal to any instruction and lowers as written. Both stay proven, and
// the natively lowered program computes what the C-lowered one does.
func TestNativeShapesIdiomsAndNearMisses(t *testing.T) {
	var infos []string
	comp := nativeShapeCompilation("idioms.oak", nativeIdiomProgram).WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			infos = append(infos, d.Message)
		}
	})
	model, err := comp.SemanticModel().Get()
	if err != nil {
		t.Fatalf("native lowering: %v\n%s", err, strings.Join(infos, "\n"))
	}
	units := map[string]*asm.Function{}
	for _, fn := range model.AsmFunctions {
		units[fn.Name] = fn
	}
	instructions := map[string]bool{"cnt": true, "clz": true, "rbit": true, "rev": true, "ror": true, "umulh": true}
	selected := func(name string) []string {
		var out []string
		for _, mnemonic := range nativeMnemonics(units[name]) {
			if instructions[mnemonic] {
				out = append(out, mnemonic)
			}
		}
		return out
	}
	joined := strings.Join(infos, "\n")
	for name, want := range map[string]string{"ones": "cnt", "swap": "rev", "mirror": "rbit", "turn": "ror", "top": "umulh"} {
		if units[name] == nil {
			t.Fatalf("%s was not lowered natively\n%s", name, joined)
		}
		if got := strings.Join(selected(name), " "); got != want {
			t.Errorf("%s selects %q, want %q: %v", name, got, want, nativeMnemonics(units[name]))
		}
		if !strings.Contains(joined, "native backend: "+name+" is realized as ") {
			t.Errorf("%s is not reported as realized", name)
		}
		near := name + "_near"
		if units[near] == nil {
			t.Fatalf("%s was not lowered natively\n%s", near, joined)
		}
		// The near miss keeps what its own spelling lowers to (a constant
		// rotation is one `ror` as written), never the idiom's instruction.
		if got := strings.Join(selected(near), " "); got != map[string]string{"mirror_near": "ror"}[near] {
			t.Errorf("%s is one constant away from %s and must lower as written, but selects %q", near, name, got)
		}
		if strings.Contains(joined, "native backend: "+near+" is realized as ") {
			t.Errorf("%s is reported as realized", near)
		}
		if len(nativeMnemonics(units[near])) <= len(nativeMnemonics(units[name])) {
			t.Errorf("%s (%d instructions) is not longer than %s (%d)", near, len(nativeMnemonics(units[near])), name, len(nativeMnemonics(units[name])))
		}
	}
	var weak []string
	for name, verdict := range model.NativeVerdicts {
		if verdict.Kind != asm.VerdictProven {
			weak = append(weak, fmt.Sprintf("%s: %s", name, verdict.Message))
		}
	}
	sort.Strings(weak)
	if len(weak) != 0 {
		t.Errorf("verdicts weaker than a proof:\n%s", strings.Join(weak, "\n"))
	}
	if runtime.GOARCH != "arm64" {
		return
	}
	_, native, abnormal := buildAndRunFrom(t, "native_idioms", New().WithSource("idioms.oak", nativeIdiomProgram).WithNativeBodies().WithNativeAsm())
	if abnormal || native < 100 {
		t.Fatalf("natively lowered idioms exited (%d, abnormal=%v)", native, abnormal)
	}
	_, portable, abnormal := buildAndRunFrom(t, "native_idioms_c", New().WithSource("idioms.oak", nativeIdiomProgram))
	if abnormal || portable != native {
		t.Fatalf("C-lowered idioms exited (%d, abnormal=%v), the natively lowered ones %d", portable, abnormal, native)
	}
}

// nativeBesideProductProgram puts a realized operation beside a product of
// two unknown words, which no diagram decides: the caller is proven only
// when its two sides are one term.
const nativeBesideProductProgram = `
import("bits")

pub wide: (a: u64, b: u64): u64 = (a * b) + u64(bits.count_ones_u64(a ^ b)) + u64(bits.leading_zeros_u64(b))

pub narrow: (a: u64, b: u64): u64 = (a * b) + u64(bits.count_ones_u8(u8_trunc_u64(a ^ b)))

main: (): i32 {
  assert(wide(u64(3), u64(5)) == u64(15 + 2 + 61))
  assert(narrow(u64(3), u64(5)) == u64(15 + 2))
  42
}
`

// A realization never costs a caller its proof. Where the caller with the
// instruction in place is one term with its Oak body, it holds the
// instruction; where the verifier does not follow that form (a narrow
// operand's masks are spelled differently on the two sides, and the product
// keeps the diagrams from settling it), the caller is lowered again with
// its callees as written and the call left a call, and is proven as it was
// before any realization.
func TestNativeRealizationKeepsCallersProven(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/bits-beside-product\noak 0.1.0\n",
		"main.oak": "package main\n" + nativeBesideProductProgram,
	})
	var infos []string
	comp := New().WithPackageDir(root).WithTarget(target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}).WithNativeBodies().WithNativeAsm().
		WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
			if d.Source == "native" {
				infos = append(infos, d.Message)
			}
		})
	model, err := comp.SemanticModel().Get()
	if err != nil {
		t.Fatalf("native lowering: %v\n%s", err, strings.Join(infos, "\n"))
	}
	joined := strings.Join(infos, "\n")
	units := map[string]*asm.Function{}
	for _, fn := range model.AsmFunctions {
		units[fn.Name] = fn
	}
	for _, name := range []string{"wide", "narrow"} {
		if units[name] == nil {
			t.Fatalf("%s was not lowered natively\n%s", name, joined)
		}
		if verdict := model.NativeVerdicts[name]; verdict.Kind != asm.VerdictProven {
			t.Errorf("%s is not proven: %s", name, verdict.Message)
		}
	}
	count := func(name, mnemonic string) int {
		n := 0
		for _, got := range nativeMnemonics(units[name]) {
			if got == mnemonic {
				n++
			}
		}
		return n
	}
	if count("wide", "cnt") != 1 || count("wide", "clz") != 1 || count("wide", "bl") != 0 {
		t.Errorf("wide must hold its callees' instructions and no call: %v", nativeMnemonics(units["wide"]))
	}
	if count("narrow", "bl") != 1 || count("narrow", "cnt") != 0 {
		t.Errorf("narrow must keep its call: %v", nativeMnemonics(units["narrow"]))
	}
	if !strings.Contains(joined, "native backend: narrow keeps its calls (with its callees' instructions in place it was judged witnessed") {
		t.Errorf("narrow's fallback is not reported\n%s", joined)
	}
	if strings.Contains(joined, "native backend: wide keeps its calls") {
		t.Errorf("wide fell back")
	}
	if runtime.GOARCH != "arm64" {
		return
	}
	if _, code, abnormal := buildAndRunFrom(t, "native_beside_product", New().WithPackageDir(root).WithNativeBodies().WithNativeAsm()); abnormal || code != 42 {
		t.Fatalf("natively lowered program exited (%d, abnormal=%v)", code, abnormal)
	}
}

// The boundary assertions, every u8 and u16 operand at every rotation
// count, and the random stream of the differential tests, with the bits
// bodies and their callers lowered natively: the checksums are still the Go
// reference's.
func TestE2EStdlibBitsPackageNativeDifferential(t *testing.T) {
	requireArm64Host(t)
	var infos []string
	comp := bitsModule(t, true, []int{8, 16}, 20000).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			infos = append(infos, d.Message)
		}
	})
	_, code, abnormal := buildAndRunFrom(t, "bits_native_differential", comp)
	joined := strings.Join(infos, "\n")
	if abnormal || code != 42 {
		t.Fatalf("natively lowered differential program exited (%d, abnormal=%v)\n%s", code, abnormal, joined)
	}
	// A unit that shares its spelling with another of the build has its
	// internal name in parentheses after the spelling.
	unit := regexp.MustCompile(`asm unit (\w+)(?: \(\w+\))?: (.*)`)
	lowered := 0
	for _, info := range infos {
		match := unit.FindStringSubmatch(info)
		if match == nil {
			continue
		}
		lowered++
		if strings.HasPrefix(match[1], "bits__") && !strings.HasPrefix(match[2], "proven equal to its Oak body") {
			t.Errorf("%s is not proven: %s", match[1], match[2])
		}
	}
	if lowered < 45 {
		t.Errorf("%d bodies were lowered natively, want the 45 bits bodies at least\n%s", lowered, joined)
	}
}
