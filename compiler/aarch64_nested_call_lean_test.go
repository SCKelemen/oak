package compiler

import (
	"bytes"
	"debug/macho"
	"encoding/binary"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
)

// Feed the complete linked bodies (including both patched BL instructions)
// through the Lean decoder. A full image comes through the verified public API.
func TestAArch64NestedWideCallMatchesLean(t *testing.T) {
	const source = `mix: (a: u32,b: u32,c: u32,d: u32,e: u32,f: u32,g: u32,h: u32,i: u32,j: u32): u32 {
 n := i + j
 n = n ^ u32(0)
 n
}
outer: (x: u32): u32 {
 zero: u32 = 0
 mix(0,0,0,0,0,0,0,0,x + 3,mix(0,0,0,0,0,0,0,0,x + 20,zero))
}
main: (): i32 = i32_bits_u32(outer(5))
`
	image, err := New().WithSource("nested.oak", source).
		WithTarget(target.Target{OS: target.OSDarwin, Arch: target.ArchArm64}).
		WithVerifiedProfile().EmitExecutable().Get()
	if err != nil {
		t.Fatal(err)
	}
	file, err := macho.NewFile(bytes.NewReader(image))
	if err != nil {
		t.Fatal(err)
	}
	defer file.Close()
	if file.Magic != macho.Magic64 || file.Cpu != macho.CpuArm64 || file.Type != macho.TypeExec || file.ByteOrder != binary.LittleEndian || file.Symtab == nil {
		t.Fatalf("unexpected linked ARM64 executable: %+v", file.FileHeader)
	}
	section := file.Section("__text")
	if section == nil || section.Seg != "__TEXT" || len(section.Relocs) != 0 {
		t.Fatal("missing linked __TEXT,__text")
	}
	code, err := section.Data()
	if err != nil {
		t.Fatal(err)
	}
	var addresses []uint64
	for _, name := range []string{"_oak_mix", "_oak_outer", "_oak_main"} {
		var matches []uint64
		for _, sym := range file.Symtab.Syms {
			if sym.Name == name && sym.Sect != 0 && int(sym.Sect) <= len(file.Sections) && file.Sections[sym.Sect-1] == section {
				matches = append(matches, sym.Value)
			}
		}
		if len(matches) != 1 {
			t.Fatalf("symbol %s has %d text definitions", name, len(matches))
		}
		addresses = append(addresses, matches[0])
	}
	mix, outer, main := addresses[0], addresses[1], addresses[2]
	if mix < section.Addr || mix%4 != 0 || outer != mix+24 || main != outer+132 || main-section.Addr > uint64(len(code)) {
		t.Fatalf("unexpected text bounds: section %#x, mix %#x, outer %#x, main %#x", section.Addr, mix, outer, main)
	}
	if _, err := exec.LookPath("lake"); err != nil {
		if os.Getenv("OAK_REQUIRE_ARM64_LEAN") == "1" {
			t.Fatal(err)
		}
		t.Skip("linked ARM64 text extents verified; lake unavailable")
	}
	var byteList []string
	for _, b := range code[mix-section.Addr : main-section.Addr] {
		byteList = append(byteList, fmt.Sprint(b))
	}
	lean := fmt.Sprintf(`import Oak.AArch64NestedCall
open Oak.AArch64NestedCall
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
def emitted : List UInt8 := [%s]
theorem compiledNested : CorrectAt emitted %d := correctAt emitted _ (by decide +kernel) (by decide +kernel)
/-- info: 'compiledNested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compiledNested
`, strings.Join(byteList, ","), mix)
	path := filepath.Join(t.TempDir(), "CompiledNestedCall.lean")
	if err := os.WriteFile(path, []byte(lean), 0600); err != nil {
		t.Fatal(err)
	}
	leanDir := filepath.Join("..", "spec", "lean")
	build := exec.Command("lake", "build", "Oak.AArch64NestedCall")
	build.Dir = leanDir
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("building the linked-call model: %v\n%s", err, out)
	}
	cmd := exec.Command("lake", "env", "lean", "--tstack=200000", path)
	cmd.Dir = leanDir
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("Lean linked-call proof: %v\n%s", err, out)
	}
}
