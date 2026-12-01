package compiler

import (
	"fmt"
	"path/filepath"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/target"
)

func scaledAddendCertificate(word uint32, width string, subtract bool, rd, rn, rm, shift int) string {
	return fmt.Sprintf("example (s : Oak.AArch64SpillMemory.State) := checked ⟨.%s, %t, %d, %d, %d, %d⟩ 0x%08x (by decide) s",
		width, subtract, rd, rn, rm, shift, word)
}

func TestAArch64ScaledAddendSourceObjectLean(t *testing.T) {
	const code = `
add_word: (a: u32, i: u32): u32 = a + i * u32(16)
sub_word: (a: i32, i: i32): i32 = a - i32(4) * i
add_wide: (a: i64, i: i64): i64 = a + i64(0x100000000) * i
sub_wide: (a: u64, i: u64): u64 = a - i * u64(0x8000000000000000)
`
	comp := New().WithSource("scale.oak", code).
		WithTarget(target.Target{OS: target.OSFreestanding, Arch: target.ArchArm64}).WithNativeBodies().WithNativeAsm()
	obj, err := comp.EmitNativeObject(asm.ELF).Get()
	if err != nil {
		t.Fatal(err)
	}
	var examples []string
	for _, test := range []struct {
		name, width string
		subtract    bool
		shift       int
	}{
		{"add_word", "w32", false, 4}, {"sub_word", "w32", true, 2},
		{"add_wide", "x64", false, 32}, {"sub_wide", "x64", true, 63},
	} {
		words := aarch64ObjectFunctionWords(t, obj, "oak_"+test.name)
		if len(words) != 2 || words[1] != 0xd65f03c0 {
			t.Fatalf("%s: expected one calculation and RET; got %08x", test.name, words)
		}
		examples = append(examples, scaledAddendCertificate(words[0], test.width, test.subtract, 0, 0, 1, test.shift))
	}
	checkAArch64SourceLean(t, "AArch64ScaledAddend", examples)
}

// The six nonzero W-ADD strides in the BDD worker address four frame slots
// and two operation-cache slots. Check each fetched word in program order
// against the independent register roles and frame/cache stride from assembly.
func TestAArch64ScaledAddendBDDObjectLean(t *testing.T) {
	t.Setenv("OAK_NATIVE_ONLY", "bdd_apply")
	comp := New().WithPackageDir(filepath.Join("..", "prove", "solver")).
		WithTarget(target.Target{OS: target.OSLinux, Arch: target.ArchArm64}).WithNativeBodies().WithNativeAsm()
	comp.options.InlineHelpers = true
	obj, err := comp.EmitAsmObject(asm.ELF).Get()
	if err != nil {
		t.Fatal(err)
	}
	var scaled []uint32
	for _, word := range aarch64ObjectFunctionWords(t, obj, "oak_bdd_apply") {
		if word&0xffe00000 == 0x0b000000 && (word>>10)&63 != 0 {
			scaled = append(scaled, word)
		}
	}
	regs := [...]struct{ dst, base, index, shift int }{
		{27, 9, 16, 4}, {27, 9, 11, 4}, {13, 9, 10, 2},
		{5, 10, 26, 4}, {15, 9, 26, 4}, {14, 11, 9, 2},
	}
	if len(scaled) != len(regs) {
		t.Fatalf("want %d frame/cache adds in bdd_apply, got %08x", len(regs), scaled)
	}
	var examples []string
	for i, r := range regs {
		examples = append(examples, scaledAddendCertificate(scaled[i], "w32", false, r.dst, r.base, r.index, r.shift))
	}
	checkAArch64SourceLean(t, "AArch64ScaledAddend", examples)
}
