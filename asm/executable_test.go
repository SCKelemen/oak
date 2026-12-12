package asm

import (
	"bytes"
	"debug/elf"
	"encoding/binary"
	"testing"
)

// The executable writer (docs/spec/94-assembler.md §9): a static ELF64
// with the start stub at the entry, every function a symbol, one
// read-and-execute segment, and the calls between functions resolved.
func TestWriteExecutableRV64(t *testing.T) {
	main, errs := rv64Unit(t, "oak_main: () -> i32", "  li a0, 42\n  ret")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	helper, errs := rv64Unit(t, "oak_twice: (x: u32) -> u32", "  bind a0 = x\n  frame 16\n  addi sp, sp, -16\n  sd ra, 8(sp)\n  call oak_main\n  addw a0, a0, a0\n  ld ra, 8(sp)\n  addi sp, sp, 16\n  ret")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	encoded, err := EncodeFunctions([]*Function{main, helper}, func(s string) string { return s })
	if err != nil {
		t.Fatal(err)
	}
	for _, o := range []ExecutableOptions{
		{OS: OSLinux, Arch: ArchRV64, Entry: "oak_main", RV64FloatABI: "double"},
		{OS: OSFreestanding, Arch: ArchRV64, Entry: "oak_main"},
	} {
		image, err := WriteExecutable(encoded, o)
		if err != nil {
			t.Fatalf("%s: %v", o.OS, err)
		}
		file, err := elf.NewFile(bytes.NewReader(image))
		if err != nil {
			t.Fatalf("%s: %v", o.OS, err)
		}
		if file.Machine != elf.EM_RISCV || file.Type != elf.ET_EXEC {
			t.Fatalf("%s: machine %v type %v", o.OS, file.Machine, file.Type)
		}
		if len(file.Progs) != 1 || file.Progs[0].Type != elf.PT_LOAD || file.Progs[0].Flags != elf.PF_R|elf.PF_X || file.Progs[0].Vaddr != o.base() {
			t.Fatalf("%s: program headers %+v", o.OS, file.Progs)
		}
		symbols, err := file.Symbols()
		if err != nil {
			t.Fatal(err)
		}
		addr := map[string]uint64{}
		for _, s := range symbols {
			addr[s.Name] = s.Value
		}
		if addr["_start"] != file.Entry || addr["oak_main"] == 0 || addr["oak_twice"] == 0 {
			t.Fatalf("%s: symbols %v, entry %#x", o.OS, addr, file.Entry)
		}
		// The stub's call reaches oak_main: decode the auipc/jalr pair (the
		// first auipc into ra in the text).
		text := file.Section(".text")
		data, err := text.Data()
		if err != nil {
			t.Fatal(err)
		}
		callAt := -1
		for i := 0; i+8 <= len(data); i += 4 {
			if word := binary.LittleEndian.Uint32(data[i : i+4]); word&0xfff == 0x097 {
				callAt = i
				break
			}
		}
		if callAt < 0 {
			t.Fatalf("%s: no auipc ra in the stub", o.OS)
		}
		auipc, jalr := binary.LittleEndian.Uint32(data[callAt:callAt+4]), binary.LittleEndian.Uint32(data[callAt+4:callAt+8])
		hi := int64(int32(auipc&0xfffff000)) >> 12
		lo := int64(int32(jalr) >> 20)
		if got := int64(file.Entry) + int64(callAt) + hi<<12 + lo; got != int64(addr["oak_main"]) {
			t.Fatalf("%s: the start stub calls %#x, oak_main is at %#x", o.OS, got, addr["oak_main"])
		}
		if file.Entry != o.base() {
			t.Fatalf("%s: entry %#x is not the load address %#x", o.OS, file.Entry, o.base())
		}
		if eflags := binary.LittleEndian.Uint32(image[48:52]); o.OS == OSLinux && eflags&0x6 != 0x4 {
			t.Fatalf("linux executable e_flags %#x, want lp64d", eflags)
		}
	}
	// An undefined callee is refused.
	if _, err := WriteExecutable(encoded[1:], ExecutableOptions{OS: OSLinux, Arch: ArchRV64, Entry: "oak_main"}); err == nil {
		t.Fatal("an executable with an undefined symbol was written")
	}
}

func TestWriteExecutableArm64(t *testing.T) {
	unit, errs := ParseUnit("main.arm64.oakasm", "oak_main: () -> i32 = {\n  movz w0, #42\n  ret\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	encoded, err := EncodeFunctions(unit.Functions, func(s string) string { return s })
	if err != nil {
		t.Fatal(err)
	}
	for _, o := range []ExecutableOptions{{OS: OSLinux, Arch: ArchArm64, Entry: "oak_main"}, {OS: OSFreestanding, Arch: ArchArm64, Entry: "oak_main"}} {
		image, err := WriteExecutable(encoded, o)
		if err != nil {
			t.Fatalf("%s: %v", o.OS, err)
		}
		file, err := elf.NewFile(bytes.NewReader(image))
		if err != nil {
			t.Fatal(err)
		}
		if file.Machine != elf.EM_AARCH64 || file.Type != elf.ET_EXEC {
			t.Fatalf("%s: machine %v type %v", o.OS, file.Machine, file.Type)
		}
		symbols, err := file.Symbols()
		if err != nil {
			t.Fatal(err)
		}
		symbolByName := map[string]elf.Symbol{}
		for _, s := range symbols {
			symbolByName[s.Name] = s
		}
		start, hasStart := symbolByName["_start"]
		mainSymbol, hasMain := symbolByName["oak_main"]
		if !hasStart || !hasMain {
			t.Fatalf("%s: symbols lack _start or oak_main: %v", o.OS, symbolByName)
		}
		if file.Entry != start.Value {
			t.Fatalf("%s: ELF entry %#x is not _start at %#x", o.OS, file.Entry, start.Value)
		}
		textSection := file.Section(".text")
		if textSection == nil {
			t.Fatalf("%s: executable has no .text section", o.OS)
		}
		text, err := textSection.Data()
		if err != nil {
			t.Fatal(err)
		}
		if start.Value < textSection.Addr || start.Value-textSection.Addr > uint64(len(text)) || start.Size > uint64(len(text))-uint64(start.Value-textSection.Addr) {
			t.Fatalf("%s: _start [%#x,%#x) is outside .text [%#x,%#x)", o.OS,
				start.Value, start.Value+start.Size, textSection.Addr, textSection.Addr+uint64(len(text)))
		}
		startOffset := start.Value - textSection.Addr
		type linkedCall struct {
			offset uint64
			word   uint32
		}
		var calls []linkedCall
		for offset := startOffset; offset+4 <= startOffset+start.Size; offset += 4 {
			word := binary.LittleEndian.Uint32(text[offset : offset+4])
			if word&0xfc000000 != 0x94000000 {
				continue
			}
			place := textSection.Addr + offset
			if target, ok := decodeAArch64Branch26TargetForTest(word, place); ok && target == mainSymbol.Value {
				calls = append(calls, linkedCall{offset: offset, word: word})
			}
		}
		if len(calls) != 1 {
			t.Fatalf("%s: _start has %d BL instructions reaching oak_main, want one", o.OS, len(calls))
		}
		call := calls[0]
		place := textSection.Addr + call.offset
		expected, err := patchAArch64Branch26("call26", 0x94000000, place, mainSymbol.Value)
		if err != nil {
			t.Fatalf("%s: recomputing final _start call: %v", o.OS, err)
		}
		if call.word != expected {
			t.Fatalf("%s: linked BL at .text+%#x is %#08x, want %#08x for %#x -> %#x",
				o.OS, call.offset, call.word, expected, place, mainSymbol.Value)
		}
		if o.OS == OSLinux && call.word != 0x94000003 {
			t.Fatalf("linux: final _start BL is %#08x, want the proved +12 word 0x94000003", call.word)
		}
		var expectedBytes [4]byte
		binary.LittleEndian.PutUint32(expectedBytes[:], expected)
		if !bytes.Equal(text[call.offset:call.offset+4], expectedBytes[:]) {
			t.Fatalf("%s: linked BL bytes at .text+%#x are %x, want %x",
				o.OS, call.offset, text[call.offset:call.offset+4], expectedBytes)
		}
	}
}

func TestWriteExecutableAdmission(t *testing.T) {
	for _, arch := range []string{ArchArm64, ArchRV64} {
		ret := uint32(0xd65f03c0)
		if arch == ArchRV64 {
			ret = 0x8067
		}
		fn := EncodedFunction{Symbol: "main", Arch: arch, Bytes: binary.LittleEndian.AppendUint32(nil, ret)}
		for _, tc := range []struct {
			name   string
			change func(*EncodedFunction, *ExecutableOptions)
		}{
			{"data entry", func(f *EncodedFunction, o *ExecutableOptions) {
				o.Entry = "data"
				o.Data = []DataSymbol{{Name: "data", Bytes: []byte{0, 0, 0, 0}}}
			}},
			{"empty entry", func(f *EncodedFunction, o *ExecutableOptions) { f.Bytes = nil }},
			{"truncated instruction", func(f *EncodedFunction, o *ExecutableOptions) { f.Bytes = f.Bytes[:3] }},
			{"small alignment", func(f *EncodedFunction, o *ExecutableOptions) { f.Align = 1 }},
			{"negative alignment", func(f *EncodedFunction, o *ExecutableOptions) { f.Align = -4 }},
			{"load address overflow", func(f *EncodedFunction, o *ExecutableOptions) {
				o.Base = ^uint64(0) - 4095
				f.Bytes = make([]byte, 4096)
			}},
			{"default stack overflow", func(f *EncodedFunction, o *ExecutableOptions) { o.OS = OSFreestanding; o.Base = ^uint64(0) - 4095 }},
			{"data over page", func(f *EncodedFunction, o *ExecutableOptions) {
				o.Data = []DataSymbol{{Name: "data", Bytes: []byte{1}, Align: 8192}}
			}},
		} {
			t.Run(arch+"/"+tc.name, func(t *testing.T) {
				f := fn
				o := ExecutableOptions{Arch: arch, OS: OSLinux, Entry: "main"}
				tc.change(&f, &o)
				if image, err := WriteExecutable([]EncodedFunction{f}, o); err == nil || image != nil {
					t.Fatalf("accepted: bytes %d, error %v", len(image), err)
				}
			})
		}
	}
	// The ELF declaration must retain the input's C extension and float ABI.
	f := EncodedFunction{Symbol: "main", Arch: ArchRV64, Compressed: true, Bytes: []byte{0x82, 0x80}, Align: 2} // c.jr ra
	image, err := WriteExecutable([]EncodedFunction{f}, ExecutableOptions{Arch: ArchRV64, OS: OSLinux, Entry: "main", RV64FloatABI: "double"})
	if err != nil {
		t.Fatal(err)
	}
	if got := binary.LittleEndian.Uint32(image[48:52]); got != 5 {
		t.Fatalf("e_flags=%#x, want RVC|DOUBLE", got)
	}
}

// Linux ARM64 and RV64 kernels run with 4 KiB, 16 KiB, or 64 KiB pages. Every
// PT_LOAD segment must declare at least 64 KiB alignment, preserve
// p_offset ≡ p_vaddr (mod p_align) without underflowing p_offset - (p_vaddr %
// PAGE_SIZE), and keep R-X and RW- segments on disjoint 64 KiB virtual pages.
func TestWriteExecutableLinux64KAlignment(t *testing.T) {
	const maxPage = uint64(0x10000)
	for _, arch := range []string{ArchArm64, ArchRV64} {
		ret := uint32(0xd65f03c0)
		if arch == ArchRV64 {
			ret = 0x8067
		}
		fn := EncodedFunction{Symbol: "oak_main", Arch: arch, Bytes: binary.LittleEndian.AppendUint32(nil, ret)}
		cases := []struct {
			name string
			base uint64
			data []DataSymbol
		}{
			{name: "code_only_default"},
			{name: "code_and_data_default", data: []DataSymbol{{Name: "oak_ro", Bytes: []byte{1, 2, 3, 4, 5, 6, 7, 8}, Align: 16}}},
			{name: "code_only_64k_base", base: 0x200000},
			{name: "code_and_data_4k_offset_base", base: 0x201000, data: []DataSymbol{{Name: "oak_ro", Bytes: make([]byte, 64), Align: 64}}},
		}
		for _, tc := range cases {
			t.Run(arch+"/"+tc.name, func(t *testing.T) {
				image, err := WriteExecutable([]EncodedFunction{fn}, ExecutableOptions{
					OS:    OSLinux,
					Arch:  arch,
					Entry: "oak_main",
					Base:  tc.base,
					Data:  tc.data,
				})
				if err != nil {
					t.Fatal(err)
				}
				file, err := elf.NewFile(bytes.NewReader(image))
				if err != nil {
					t.Fatal(err)
				}
				defer file.Close()
				var loads []*elf.Prog
				for _, p := range file.Progs {
					if p.Type != elf.PT_LOAD {
						continue
					}
					loads = append(loads, p)
					if p.Align < maxPage {
						t.Fatalf("PT_LOAD align %#x < %#x", p.Align, maxPage)
					}
					if p.Off%p.Align != p.Vaddr%p.Align {
						t.Fatalf("PT_LOAD off %#x != vaddr %#x (mod %#x)", p.Off, p.Vaddr, p.Align)
					}
					for _, pageSize := range []uint64{0x1000, 0x4000, 0x10000} {
						if p.Off%pageSize != p.Vaddr%pageSize {
							t.Fatalf("PT_LOAD off %#x != vaddr %#x (mod %#x)", p.Off, p.Vaddr, pageSize)
						}
						if p.Off < p.Vaddr%pageSize {
							t.Fatalf("PT_LOAD off %#x < page offset %#x for page size %#x", p.Off, p.Vaddr%pageSize, pageSize)
						}
					}
				}
				if len(loads) == 0 {
					t.Fatal("expected at least one PT_LOAD segment")
				}
				for i, a := range loads {
					if a.Memsz == 0 {
						continue
					}
					aStartPage := a.Vaddr / maxPage
					aEndPage := (a.Vaddr + a.Memsz - 1) / maxPage
					for j := i + 1; j < len(loads); j++ {
						b := loads[j]
						if b.Memsz == 0 {
							continue
						}
						// If segment permissions differ (e.g. R-X vs RW-), they
						// must not share any 64 KiB virtual page.
						if a.Flags == b.Flags {
							continue
						}
						bStartPage := b.Vaddr / maxPage
						bEndPage := (b.Vaddr + b.Memsz - 1) / maxPage
						if aStartPage <= bEndPage && bStartPage <= aEndPage {
							t.Fatalf("segments %d (flags=%v [%#x,%#x)) and %d (flags=%v [%#x,%#x)) overlap on a 64 KiB page",
								i, a.Flags, a.Vaddr, a.Vaddr+a.Memsz, j, b.Flags, b.Vaddr, b.Vaddr+b.Memsz)
						}
					}
				}
			})
		}
	}
}
