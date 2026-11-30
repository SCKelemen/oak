package toolchain

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/target"
)

// Every driver the host has builds the same target (docs/spec/90-backend.md
// section 2a; review: targets-rv64-cross F3). For a target and a processor,
// each of zig, clang and a GNU cross compiler found on PATH compiles one C
// file with the arguments Resolve gives it, and the object is read: its
// class and machine, and for RISC-V the header's float ABI and RVC flags
// and the single-letter extensions of its arch attribute; for Cortex-M the
// architecture, and that single-precision arithmetic is a library call and
// no FPU is recorded. Each must be the target's profile, stated below, so
// the object does not depend on which driver PATH holds.
//
// A driver that is absent, or whose build lacks the target's backend
// (Apple's clang has none for RISC-V), is skipped for that target and said
// so. The cross-targets job has zig and clang; no job has all three.

const conformanceSource = `#include <stdint.h>
uint32_t product(uint32_t a, uint32_t b) { return a * b; }
float sum_single(float a, float b) { return a + b; }
double sum_double(double a, double b) { return a + b; }
`

// conformanceProfile is what an object for a target and processor is.
type conformanceProfile struct {
	class   elf.Class
	machine elf.Machine
	// RISC-V: e_flags (EF_RISCV_RVC 0x1, the float ABI in 0x6) and the
	// single-letter extensions of Tag_RISCV_arch, in the attribute's order.
	riscvFlags   uint32
	riscvLetters string
	// Cortex-M: Tag_CPU_arch.
	armArch uint64
}

func TestCrossDriversBuildOneTarget(t *testing.T) {
	rv64 := target.Target{OS: target.OSFreestanding, Arch: target.ArchRiscv64}
	rv32 := target.Target{OS: target.OSFreestanding, Arch: target.ArchRiscv32}
	mcu := target.Target{OS: target.OSFreestanding, Arch: target.ArchArm}
	arm64 := target.Target{OS: target.OSFreestanding, Arch: target.ArchArm64}
	amd64 := target.Target{OS: target.OSFreestanding, Arch: target.ArchAmd64}
	const (
		rvc    = 0x1
		single = 0x2
		double = 0x4
	)
	cases := []struct {
		tgt  target.Target
		cpu  string
		want conformanceProfile
	}{
		{rv64, "", conformanceProfile{elf.ELFCLASS64, elf.EM_RISCV, 0, "im", 0}},
		{rv64, "generic_rv64+m+a+c", conformanceProfile{elf.ELFCLASS64, elf.EM_RISCV, rvc, "imac", 0}},
		{rv64, "generic_rv64+m+f", conformanceProfile{elf.ELFCLASS64, elf.EM_RISCV, single, "imf", 0}},
		// V implies D and F, and with them the double-float ABI.
		{rv64, "generic_rv64+m+v", conformanceProfile{elf.ELFCLASS64, elf.EM_RISCV, double, "imfdv", 0}},
		{rv64, "rv64gc", conformanceProfile{elf.ELFCLASS64, elf.EM_RISCV, double | rvc, "imafdc", 0}},
		{rv64, "rv64gcv", conformanceProfile{elf.ELFCLASS64, elf.EM_RISCV, double | rvc, "imafdcv", 0}},
		{rv32, "", conformanceProfile{elf.ELFCLASS32, elf.EM_RISCV, 0, "im", 0}},
		{rv32, "rv32imafc", conformanceProfile{elf.ELFCLASS32, elf.EM_RISCV, single | rvc, "imafc", 0}},
		// Tag_CPU_arch: 13 is v7E-M, 12 v6S-M, 17 v8-M Mainline.
		{mcu, "", conformanceProfile{elf.ELFCLASS32, elf.EM_ARM, 0, "", 13}},
		{mcu, "cortex_m0", conformanceProfile{elf.ELFCLASS32, elf.EM_ARM, 0, "", 12}},
		{mcu, "cortex_m33", conformanceProfile{elf.ELFCLASS32, elf.EM_ARM, 0, "", 17}},
		{arm64, "cortex_a53", conformanceProfile{elf.ELFCLASS64, elf.EM_AARCH64, 0, "", 0}},
		{amd64, "x86_64_v3", conformanceProfile{elf.ELFCLASS64, elf.EM_X86_64, 0, "", 0}},
	}
	dir := t.TempDir()
	source := filepath.Join(dir, "conformance.c")
	if err := os.WriteFile(source, []byte(conformanceSource), 0o644); err != nil {
		t.Fatal(err)
	}
	built := map[string]int{}
	for index, c := range cases {
		name := c.cpu
		if name == "" {
			name = "default"
		}
		t.Run(c.tgt.String()+"/"+name, func(t *testing.T) {
			candidates := []string{"zig", "clang"}
			for _, prefix := range c.tgt.GNUPrefixes() {
				candidates = append(candidates, prefix+"gcc")
			}
			for _, executable := range candidates {
				path, err := exec.LookPath(executable)
				if err != nil {
					continue
				}
				only := func(name string) (string, error) {
					if name == executable {
						return path, nil
					}
					return "", exec.ErrNotFound
				}
				drv, err := Resolve(c.tgt, Options{CPU: c.cpu}, only, func(string) string { return "" })
				if err != nil {
					t.Errorf("%s: %v", executable, err)
					continue
				}
				object := filepath.Join(dir, fmt.Sprintf("%d-%s.o", index, drv.Kind))
				args := append(append([]string{}, drv.Args...), SemanticFlags()...)
				args = append(args, "-O1", "-c", "-o", object, source)
				if out, err := exec.Command(drv.Path, args...).CombinedOutput(); err != nil {
					if strings.Contains(string(out), "No available targets") || strings.Contains(string(out), "unknown target triple") {
						t.Logf("%s has no backend for %s; not built", path, c.tgt)
						continue
					}
					t.Errorf("%s %s: %v\n%s", drv.Path, strings.Join(args, " "), err, out)
					continue
				}
				if got := readConformance(t, object); got != c.want {
					t.Errorf("%s (%s) built %+v, want %+v", drv.Kind, strings.Join(drv.Args, " "), got, c.want)
				}
				built[drv.Kind]++
			}
		})
	}
	var kinds []string
	for kind, count := range built {
		kinds = append(kinds, fmt.Sprintf("%s %d", kind, count))
	}
	sort.Strings(kinds)
	if len(kinds) == 0 {
		t.Skip("no cross compiler on PATH: nothing was built")
	}
	t.Logf("objects built and read, by driver: %s", strings.Join(kinds, ", "))
}

// readConformance reads the facts of an object that the profile states.
func readConformance(t *testing.T, path string) conformanceProfile {
	t.Helper()
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	file, err := elf.NewFile(bytes.NewReader(raw))
	if err != nil {
		t.Fatal(err)
	}
	defer file.Close()
	got := conformanceProfile{class: file.Class, machine: file.Machine}
	// e_flags follows e_entry, e_phoff and e_shoff, each a word of the class.
	flagsAt := 36
	if file.Class == elf.ELFCLASS64 {
		flagsAt = 48
	}
	flags := file.ByteOrder.Uint32(raw[flagsAt : flagsAt+4])
	switch file.Machine {
	case elf.EM_RISCV:
		got.riscvFlags = flags
		arch, _ := buildAttribute(t, file, ".riscv.attributes", "riscv", 5).(string)
		// rv64i2p1_m2p0_zmmul1p0: the single letters are the names of one
		// letter before a version; what they imply (zmmul, zicsr) differs
		// between compiler versions and is not compared.
		for _, extension := range strings.Split(strings.TrimLeft(strings.TrimPrefix(strings.TrimPrefix(arch, "rv64"), "rv32"), "_"), "_") {
			name := strings.TrimRight(extension, "0123456789p")
			if len(name) == 1 {
				got.riscvLetters += name
			}
		}
	case elf.EM_ARM:
		got.armArch, _ = buildAttribute(t, file, ".ARM.attributes", "aeabi", 6).(uint64)
		// Tag_FP_arch 10 and Tag_ABI_VFP_args 28: no FPU, and
		// floating-point arguments in core registers. Either one set is an
		// object for another machine or another calling convention.
		for _, tag := range []uint64{10, 28} {
			if value, _ := buildAttribute(t, file, ".ARM.attributes", "aeabi", tag).(uint64); value != 0 {
				t.Errorf("%s: build attribute %d is %d: the object uses an FPU or passes floats in its registers", path, tag, value)
			}
		}
		symbols, err := file.Symbols()
		if err != nil {
			t.Fatal(err)
		}
		soft := false
		for _, symbol := range symbols {
			soft = soft || symbol.Name == "__aeabi_fadd"
		}
		if !soft {
			t.Errorf("%s: single-precision addition is not the library call __aeabi_fadd: the object uses the FPU", path)
		}
		// The EABI version; the float bits of e_flags are the linker's to
		// set in an image, and zig alone sets the soft one in an object.
		if flags&0xff000000 != 0x05000000 {
			t.Errorf("%s: e_flags %#x is not EABI version 5", path, flags)
		}
	}
	return got
}

// buildAttribute reads one tag of the file scope of an ELF build-attributes
// section (the vendor's subsection, its Tag_File 1 part): a string for the
// tags that hold one, a number otherwise, nil when the tag is absent.
func buildAttribute(t *testing.T, file *elf.File, section, vendor string, tag uint64) any {
	t.Helper()
	sec := file.Section(section)
	if sec == nil {
		return nil
	}
	data, err := sec.Data()
	if err != nil || len(data) == 0 || data[0] != 'A' {
		t.Fatalf("%s: not a build-attributes section (%v)", section, err)
	}
	uleb := func(at *int) uint64 {
		var value uint64
		for shift := uint(0); *at < len(data); shift += 7 {
			b := data[*at]
			*at++
			value |= uint64(b&0x7f) << shift
			if b&0x80 == 0 {
				break
			}
		}
		return value
	}
	text := func(at *int) string {
		end := *at
		for end < len(data) && data[end] != 0 {
			end++
		}
		s := string(data[*at:end])
		*at = end + 1
		return s
	}
	// The riscv tags hold a string when odd; the aeabi ones in 4, 5, 65 and
	// 67, and Tag_compatibility 32 holds a number and then a string.
	holdsText := func(tag uint64) bool {
		if vendor == "riscv" {
			return tag%2 == 1
		}
		return tag == 4 || tag == 5 || tag == 65 || tag == 67
	}
	for at := 1; at+4 <= len(data); {
		end := at + int(binary.LittleEndian.Uint32(data[at:]))
		cursor := at + 4
		if text(&cursor) == vendor {
			for cursor < end {
				part := cursor
				scope := uleb(&cursor)
				partEnd := part + int(binary.LittleEndian.Uint32(data[cursor:]))
				cursor += 4
				for scope == 1 && cursor < partEnd {
					found := uleb(&cursor)
					var value any
					switch {
					case holdsText(found):
						value = text(&cursor)
					case vendor == "aeabi" && found == 32:
						value = uleb(&cursor)
						text(&cursor)
					default:
						value = uleb(&cursor)
					}
					if found == tag {
						return value
					}
				}
				cursor = partEnd
			}
		}
		at = end
	}
	return nil
}
