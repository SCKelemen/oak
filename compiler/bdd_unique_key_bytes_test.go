package compiler

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/target"
)

// Bind the Lean decoder to the chosen mk in the native assembler's object,
// using the same private helper inlining as the hosted native build. No host
// assembler or ARM64 CPU is needed to emit or inspect this ELF object.
func TestBDDUniqueARM64KeyWords(t *testing.T) {
	t.Setenv("OAK_NATIVE_ONLY", "mk")
	comp := New().WithPackageDir(filepath.Join("..", "prove", "solver")).
		WithNativeBodies().WithNativeAsm().WithTarget(target.Target{OS: target.OSLinux, Arch: target.ArchArm64})
	comp.options.InlineHelpers = true
	obj, err := comp.EmitAsmObject(asm.ELF).Get()
	if err != nil {
		t.Fatal(err)
	}
	f, err := elf.NewFile(bytes.NewReader(obj))
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	if f.Machine != elf.EM_AARCH64 || f.Type != elf.ET_REL {
		t.Fatalf("unexpected object: %s %s", f.Machine, f.Type)
	}
	syms, err := f.Symbols()
	if err != nil {
		t.Fatal(err)
	}
	var code []byte
	for _, s := range syms {
		if s.Name != "oak_mk" {
			continue
		}
		if elf.ST_TYPE(s.Info) != elf.STT_FUNC || s.Section == elf.SHN_UNDEF || int(s.Section) >= len(f.Sections) {
			t.Fatal("missing mk section")
		}
		sec := f.Sections[s.Section]
		if sec.Flags&elf.SHF_EXECINSTR == 0 {
			t.Fatal("mk is outside executable code")
		}
		data, err := sec.Data()
		if err != nil {
			t.Fatal(err)
		}
		if s.Value < sec.Addr || s.Size%4 != 0 || s.Value-sec.Addr > uint64(len(data)) || s.Size > uint64(len(data))-(s.Value-sec.Addr) {
			t.Fatal("invalid mk symbol extent")
		}
		code = data[s.Value-sec.Addr : s.Value-sec.Addr+s.Size]
	}
	// The guarded arm starts at the taken B.NE from CMP W4,W5 and ends at
	// the mask load/use before the first probing iteration.
	branchTarget := func(pc int, word uint32) int {
		// Sign-extend imm19, then scale the word displacement to bytes.
		return pc + int(int32(word<<8)>>13)*4
	}
	var entry, block, probe, loop []uint32
	for pc := 0; pc+8 <= len(code); pc += 4 {
		if binary.LittleEndian.Uint32(code[pc:]) != 0x6b05009f {
			continue
		}
		branch := binary.LittleEndian.Uint32(code[pc+4:])
		if branch&0xff00001f != 0x54000001 {
			continue
		}
		start := branchTarget(pc+4, branch)
		if start <= pc+4 || start+8 > len(code) {
			t.Fatal("invalid unequal-cofactor destination")
		}
		for end := start; end+8 <= len(code); end += 4 {
			if binary.LittleEndian.Uint32(code[end:]) == 0xb940166a && binary.LittleEndian.Uint32(code[end+4:]) == 0x0a0a0317 {
				if block != nil {
					t.Fatal("ambiguous mk key region")
				}
				if end+11*4 > len(code) {
					t.Fatal("truncated first mk probe")
				}
				bounds := end + 9*4
				guard := binary.LittleEndian.Uint32(code[bounds:])
				trap := branchTarget(bounds, guard)
				if guard&0xff00001f != 0x54000002 || trap < 0 || trap+4 > len(code) || binary.LittleEndian.Uint32(code[trap:]) != 0xd4200020 {
					t.Fatal("mk first probe must branch HS to BRK #1 on an out-of-range word index")
				}
				// Include the complete guard-to-trap extent so Lean resolves
				// every taken branch and backward edge in the same word image.
				header := end + 3*4
				if trap < end+11*4 {
					t.Fatal("mk loop image ends before the bucket dispatch")
				}
				// Entry through the unequal destination, then key, three setup
				// words and the loop through its final trap cover the symbol.
				if trap+4 != len(code) {
					t.Fatal("mk loop image must reach the end of the function")
				}
				for at := 0; at < start; at += 4 {
					entry = append(entry, binary.LittleEndian.Uint32(code[at:]))
				}
				for at := header; at <= trap; at += 4 {
					loop = append(loop, binary.LittleEndian.Uint32(code[at:]))
				}
				for at := end; at < end+11*4; at += 4 {
					probe = append(probe, binary.LittleEndian.Uint32(code[at:]))
				}
				for at := start; at < end; at += 4 {
					block = append(block, binary.LittleEndian.Uint32(code[at:]))
				}
				break
			}
		}
	}
	if len(block) == 0 {
		t.Fatal("missing mk key computation between the unequal-edge branch and masked home slot")
	}
	var b strings.Builder
	b.WriteString("-- Generated from the selected AArch64 mk in TestBDDUniqueARM64KeyWords.\nnamespace Oak.BDDUnique.ARM64Key\n")
	writeWords := func(name string, words []uint32) {
		fmt.Fprintf(&b, "\ndef %s : List (BitVec 32) :=\n  [", name)
		for i, w := range words {
			if i != 0 {
				if i%6 == 0 {
					b.WriteString(",\n   ")
				} else {
					b.WriteString(", ")
				}
			}
			fmt.Fprintf(&b, "0x%08x", w)
		}
		b.WriteString("]\n")
	}
	writeWords("entryWords", entry)
	writeWords("words", block)
	writeWords("probeWords", probe)
	writeWords("loopWords", loop)
	b.WriteString("\nend Oak.BDDUnique.ARM64Key\n")
	path := filepath.Join("..", "spec", "lean", "Oak", "BDDUniqueARM64Words.lean")
	if os.Getenv("OAK_LEAN_EXTRACT_UPDATE") == "1" {
		if err := os.WriteFile(path, []byte(b.String()), 0644); err != nil {
			t.Fatal(err)
		}
	}
	want, err := os.ReadFile(path)
	if err != nil || string(want) != b.String() {
		t.Fatalf("native mk key bytes drifted; regenerate after reviewing the new sequence: %v\n%s", err, b.String())
	}
}
