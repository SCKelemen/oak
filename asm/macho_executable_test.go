package asm

import (
	"bytes"
	"crypto/sha256"
	"debug/macho"
	"encoding/binary"
	"encoding/hex"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// The darwin/arm64 executable writer (docs/spec/94-assembler.md §9,
// "Executables linked by the Oak assembler"). The program exercises every
// relocation kind the resolver patches on AArch64 — a BL (call26) into a
// helper, an ADRP+ADD pair (adrl21) into a constant table, a B.cond
// (condbr19) and a B (jump26) to other functions — and its result, 42,
// depends on each of them.
const machoTestUnit = `oak_helper: () -> i32 = {
  adrl x9, oak_data_T
  ldr w0, [x9, #4]
  ret
}

oak_main: () -> i32 = {
  sub sp, sp, #16
  stp x29, x30, [sp]
  bl oak_helper
  ldp x29, x30, [sp]
  add sp, sp, #16
  cmp w0, #40
  b.ne oak_fail
  add w0, w0, #2
  ret
}

oak_fail: () -> i32 = {
  b oak_one
}

oak_one: () -> i32 = {
  movz w0, #1
  ret
}
`

func machoTestImage(t *testing.T, table []byte, identifier string) ([]byte, ExecutableOptions) {
	t.Helper()
	unit, errs := ParseUnit("main.arm64.oakasm", machoTestUnit)
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	encoded, err := EncodeFunctions(unit.Functions, func(s string) string { return s })
	if err != nil {
		t.Fatal(err)
	}
	for i := range encoded {
		encoded[i].Arch = ArchArm64
	}
	o := ExecutableOptions{OS: OSDarwin, Arch: ArchArm64, Entry: "oak_main", Identifier: identifier,
		Data: []DataSymbol{{Name: "oak_data_T", Bytes: table, Align: 4}}}
	image, err := WriteExecutable(encoded, o)
	if err != nil {
		t.Fatal(err)
	}
	return image, o
}

// machoTestTable is [4]u32{7, 40, 9, 11}: the helper reads 40.
var machoTestTable = []byte{7, 0, 0, 0, 40, 0, 0, 0, 9, 0, 0, 0, 11, 0, 0, 0}

// machoLoad finds the one load command of a kind.
func machoLoad(t *testing.T, file *macho.File, cmd uint32) []byte {
	t.Helper()
	var found []byte
	for _, load := range file.Loads {
		raw := load.Raw()
		if binary.LittleEndian.Uint32(raw) == cmd {
			if found != nil {
				t.Fatalf("load command %#x appears twice", cmd)
			}
			found = raw
		}
	}
	if found == nil {
		t.Fatalf("no load command %#x", cmd)
	}
	return found
}

func TestWriteExecutableDarwin(t *testing.T) {
	image, _ := machoTestImage(t, machoTestTable, "")
	file, err := macho.NewFile(bytes.NewReader(image))
	if err != nil {
		t.Fatalf("debug/macho refuses the image: %v", err)
	}
	defer file.Close()
	le := binary.LittleEndian

	// mach_header_64: a position-independent arm64 executable for dyld.
	wantFlags := macho.FlagNoUndefs | macho.FlagDyldLink | macho.FlagTwoLevel | macho.FlagPIE
	if file.Magic != macho.Magic64 || file.ByteOrder != binary.LittleEndian || file.Cpu != macho.CpuArm64 ||
		file.SubCpu != 0 || file.Type != macho.TypeExec || file.Flags != wantFlags {
		t.Fatalf("header %+v, want a little-endian ARM64_ALL MH_EXECUTE with flags %#x", file.FileHeader, wantFlags)
	}
	// The load commands: thirteen, each a multiple of 8 bytes, summing to
	// sizeofcmds, in the system linker's order.
	wantCommands := []uint32{0x19, 0x19, 0x19, 0x80000034, 0x80000033, 0x2, 0xb, 0xe, 0x1b, 0x32, 0x80000028, 0xc, 0x1d}
	if int(file.Ncmd) != len(file.Loads) || len(file.Loads) != len(wantCommands) {
		t.Fatalf("%d load commands (ncmds %d), want %d", len(file.Loads), file.Ncmd, len(wantCommands))
	}
	sum := 0
	for i, load := range file.Loads {
		raw := load.Raw()
		if got := le.Uint32(raw); got != wantCommands[i] {
			t.Fatalf("load command %d is %#x, want %#x", i, got, wantCommands[i])
		}
		if int(le.Uint32(raw[4:])) != len(raw) || len(raw)%8 != 0 {
			t.Fatalf("load command %d: cmdsize %d over %d bytes", i, le.Uint32(raw[4:]), len(raw))
		}
		sum += len(raw)
	}
	if uint32(sum) != file.Cmdsz {
		t.Fatalf("load commands span %d bytes, sizeofcmds %d", sum, file.Cmdsz)
	}

	// Segments: __PAGEZERO, __TEXT and __LINKEDIT, adjacent, page-aligned,
	// in address and file order, __LINKEDIT ending the file.
	var segments []*macho.Segment
	for _, load := range file.Loads {
		if s, ok := load.(*macho.Segment); ok {
			segments = append(segments, s)
		}
	}
	if len(segments) != 3 {
		t.Fatalf("%d segments, want 3", len(segments))
	}
	zero, text, linkedit := segments[0], segments[1], segments[2]
	if zero.Name != "__PAGEZERO" || zero.Addr != 0 || zero.Memsz != 1<<32 || zero.Offset != 0 || zero.Filesz != 0 ||
		zero.Maxprot != 0 || zero.Prot != 0 || zero.Nsect != 0 {
		t.Fatalf("__PAGEZERO %+v", zero.SegmentHeader)
	}
	if text.Name != "__TEXT" || text.Addr != 1<<32 || text.Offset != 0 || text.Filesz != text.Memsz ||
		text.Filesz%0x4000 != 0 || text.Maxprot != 5 || text.Prot != 5 || text.Nsect != 2 {
		t.Fatalf("__TEXT %+v", text.SegmentHeader)
	}
	if linkedit.Name != "__LINKEDIT" || linkedit.Addr != text.Addr+text.Memsz || linkedit.Offset != text.Filesz ||
		linkedit.Offset+linkedit.Filesz != uint64(len(image)) || linkedit.Memsz < linkedit.Filesz ||
		linkedit.Memsz%0x4000 != 0 || linkedit.Maxprot != 1 || linkedit.Prot != 1 || linkedit.Nsect != 0 {
		t.Fatalf("__LINKEDIT %+v (file %d bytes)", linkedit.SegmentHeader, len(image))
	}
	// Sections: __text after the load commands, __const after it, both
	// inside __TEXT with file offset and address in step.
	if len(file.Sections) != 2 {
		t.Fatalf("%d sections, want __text and __const", len(file.Sections))
	}
	textSect, constSect := file.Sections[0], file.Sections[1]
	for _, s := range file.Sections {
		if s.Seg != "__TEXT" || s.Addr-text.Addr != uint64(s.Offset) || uint64(s.Offset)+s.Size > text.Filesz ||
			s.Nreloc != 0 || uint64(s.Offset) < uint64(32+file.Cmdsz) {
			t.Fatalf("section %+v outside __TEXT", s.SectionHeader)
		}
	}
	if textSect.Name != "__text" || textSect.Flags != 0x80000400 || textSect.Size%4 != 0 ||
		constSect.Name != "__const" || constSect.Flags != 0 || constSect.Addr < textSect.Addr+textSect.Size {
		t.Fatalf("sections %+v, %+v", textSect.SectionHeader, constSect.SectionHeader)
	}
	if data, err := constSect.Data(); err != nil || !bytes.Equal(data, machoTestTable) {
		t.Fatalf("__const holds %x (%v), want the table %x", data, err, machoTestTable)
	}
	code, err := textSect.Data()
	if err != nil {
		t.Fatal(err)
	}

	// Symbols: the functions and the table local, __mh_execute_header the
	// one external definition; LC_DYSYMTAB partitions them so.
	if file.Symtab == nil || file.Dysymtab == nil {
		t.Fatal("no LC_SYMTAB or LC_DYSYMTAB")
	}
	addr := map[string]uint64{}
	for i, s := range file.Symtab.Syms {
		addr[s.Name] = s.Value
		external := s.Name == "__mh_execute_header"
		if wantType := uint8(0x0e); external && s.Type != wantType|1 || !external && s.Type != wantType || (i == len(file.Symtab.Syms)-1) != external {
			t.Fatalf("symbol %d %+v: want local N_SECT symbols, then the external __mh_execute_header", i, s)
		}
	}
	for _, name := range []string{"_oak_helper", "_oak_main", "_oak_fail", "_oak_one"} {
		if a, ok := addr[name]; !ok || a < textSect.Addr || a >= textSect.Addr+textSect.Size {
			t.Fatalf("%s at %#x is not in __text [%#x, %#x)", name, a, textSect.Addr, textSect.Addr+textSect.Size)
		}
	}
	if addr["_oak_data_T"] != constSect.Addr || addr["__mh_execute_header"] != text.Addr {
		t.Fatalf("symbols %v", addr)
	}
	dy := file.Dysymtab
	if dy.Ilocalsym != 0 || dy.Nlocalsym != 5 || dy.Iextdefsym != 5 || dy.Nextdefsym != 1 || dy.Iundefsym != 6 ||
		dy.Nundefsym != 0 || dy.Nindirectsyms != 0 || dy.Nextrel != 0 || dy.Nlocrel != 0 {
		t.Fatalf("LC_DYSYMTAB %+v", dy.DysymtabCmd)
	}

	// LC_MAIN enters oak_main; LC_LOAD_DYLINKER names dyld and
	// LC_LOAD_DYLIB libSystem, the only dependency.
	entry := machoLoad(t, file, 0x80000028)
	if len(entry) != 24 || le.Uint64(entry[8:]) != addr["_oak_main"]-text.Addr || le.Uint64(entry[16:]) != 0 {
		t.Fatalf("LC_MAIN %x, want entryoff %#x", entry, addr["_oak_main"]-text.Addr)
	}
	dylinker := machoLoad(t, file, 0xe)
	if nameOff := le.Uint32(dylinker[8:]); nameOff != 12 || string(bytes.TrimRight(dylinker[nameOff:], "\x00")) != "/usr/lib/dyld" {
		t.Fatalf("LC_LOAD_DYLINKER %q", dylinker)
	}
	libs, err := file.ImportedLibraries()
	if err != nil || len(libs) != 1 || libs[0] != "/usr/lib/libSystem.B.dylib" {
		t.Fatalf("imported libraries %v (%v), want libSystem alone", libs, err)
	}
	if syms, err := file.ImportedSymbols(); err != nil || len(syms) != 0 {
		t.Fatalf("imported symbols %v (%v), want none", syms, err)
	}
	build := machoLoad(t, file, 0x32)
	if len(build) != 24 || le.Uint32(build[8:]) != 1 || le.Uint32(build[12:]) != 12<<16 || le.Uint32(build[20:]) != 0 {
		t.Fatalf("LC_BUILD_VERSION %x, want macOS 12.0 with no tools", build)
	}

	// The relocations are resolved in the final text: decode each patched
	// word and check where it lands.
	word := func(sym string, at uint64) (uint32, uint64) {
		place := addr[sym] + at
		return le.Uint32(code[place-textSect.Addr:]), place
	}
	findWord := func(sym string, mask, match uint32) (uint32, uint64) {
		for at := uint64(0); addr[sym]+at < textSect.Addr+textSect.Size; at += 4 {
			if w, place := word(sym, at); w&mask == match {
				return w, place
			}
		}
		t.Fatalf("%s has no word matching %#x/%#x", sym, match, mask)
		return 0, 0
	}
	if w, place := findWord("_oak_main", 0xfc000000, 0x94000000); true {
		if target, ok := decodeAArch64Branch26TargetForTest(w, place); !ok || target != addr["_oak_helper"] {
			t.Fatalf("oak_main's BL %#08x at %#x reaches %#x, want oak_helper at %#x", w, place, target, addr["_oak_helper"])
		}
	}
	if w, place := word("_oak_fail", 0); w&0xfc000000 != 0x14000000 {
		t.Fatalf("oak_fail does not start with B: %#08x", w)
	} else if target, ok := decodeAArch64Branch26TargetForTest(w|0x80000000, place); !ok || target != addr["_oak_one"] {
		t.Fatalf("oak_fail's B %#08x reaches %#x, want oak_one at %#x", w, target, addr["_oak_one"])
	}
	if w, place := findWord("_oak_main", 0xff000010, 0x54000000); true {
		imm19 := int64(int32(w<<8) >> 13)
		if target := uint64(int64(place) + imm19*4); target != addr["_oak_fail"] || w&0xf != 1 {
			t.Fatalf("oak_main's B.cond %#08x reaches %#x (cond %d), want B.NE to oak_fail at %#x", w, target, w&0xf, addr["_oak_fail"])
		}
	}
	adrp, place := word("_oak_helper", 0)
	add, _ := word("_oak_helper", 4)
	if adrp&0x9f000000 != 0x90000000 || add&0xffc00000 != 0x91000000 {
		t.Fatalf("oak_helper does not start with ADRP+ADD: %#08x %#08x", adrp, add)
	}
	pages := int64(int32((adrp>>29&3|adrp>>5&0x7ffff<<2)<<11) >> 11)
	if target := uint64(int64(place&^0xfff)+pages<<12) + uint64(add>>10&0xfff); target != addr["_oak_data_T"] {
		t.Fatalf("oak_helper's ADRP+ADD reaches %#x, want the table at %#x", target, addr["_oak_data_T"])
	}

	// LC_DYLD_CHAINED_FIXUPS: a version-0 header, starts for each of the
	// three segments with no chain in any, and no imports.
	fixupsCmd := machoLoad(t, file, 0x80000034)
	fixupsOff, fixupsLen := le.Uint32(fixupsCmd[8:]), le.Uint32(fixupsCmd[12:])
	if uint64(fixupsOff) != linkedit.Offset || fixupsLen < 28 {
		t.Fatalf("chained fixups at %#x+%d, want the start of __LINKEDIT %#x", fixupsOff, fixupsLen, linkedit.Offset)
	}
	fixups := image[fixupsOff : fixupsOff+fixupsLen]
	startsOff := le.Uint32(fixups[4:])
	if le.Uint32(fixups[0:]) != 0 || le.Uint32(fixups[16:]) != 0 || le.Uint32(fixups[20:]) != 1 || le.Uint32(fixups[24:]) != 0 ||
		startsOff+16 > fixupsLen || le.Uint32(fixups[startsOff:]) != 3 ||
		le.Uint32(fixups[startsOff+4:])|le.Uint32(fixups[startsOff+8:])|le.Uint32(fixups[startsOff+12:]) != 0 ||
		le.Uint32(fixups[8:]) != startsOff+16 || le.Uint32(fixups[12:]) != startsOff+16 {
		t.Fatalf("chained fixups %x", fixups)
	}
	// LC_DYLD_EXPORTS_TRIE: the root's one edge exports
	// __mh_execute_header, a regular symbol at offset 0.
	trieCmd := machoLoad(t, file, 0x80000033)
	trieOff, trieLen := le.Uint32(trieCmd[8:]), le.Uint32(trieCmd[12:])
	trie := image[trieOff : trieOff+trieLen]
	edge := "__mh_execute_header\x00"
	if trieOff != fixupsOff+fixupsLen || trie[0] != 0 || trie[1] != 1 || string(trie[2:2+len(edge)]) != edge {
		t.Fatalf("export trie %x", trie)
	}
	child := trie[trie[2+len(edge)]:]
	if child[0] != 2 || child[1] != 0 || child[2] != 0 || child[3] != 0 {
		t.Fatalf("export trie terminal %x, want regular __mh_execute_header at 0", child[:4])
	}

	// LC_CODE_SIGNATURE: last, 16-aligned, ending the file; an
	// embedded-signature SuperBlob with one ad-hoc, linker-signed
	// CodeDirectory whose page hashes this test recomputes.
	sigCmd := machoLoad(t, file, 0x1d)
	sigOff, sigLen := le.Uint32(sigCmd[8:]), le.Uint32(sigCmd[12:])
	if sigOff%16 != 0 || uint64(sigOff)+uint64(sigLen) != uint64(len(image)) || uint64(sigOff) < uint64(file.Symtab.Stroff) {
		t.Fatalf("code signature at %#x+%d in a %d-byte file", sigOff, sigLen, len(image))
	}
	be := binary.BigEndian
	sig := image[sigOff:]
	if be.Uint32(sig[0:]) != 0xfade0cc0 || be.Uint32(sig[4:]) != sigLen || be.Uint32(sig[8:]) != 1 ||
		be.Uint32(sig[12:]) != 0 || be.Uint32(sig[16:]) != 20 {
		t.Fatalf("SuperBlob header %x", sig[:20])
	}
	cd := sig[20:]
	hashOff, identOff := be.Uint32(cd[16:]), be.Uint32(cd[20:])
	slots, codeLimit := be.Uint32(cd[28:]), be.Uint32(cd[32:])
	if be.Uint32(cd[0:]) != 0xfade0c02 || be.Uint32(cd[4:]) != sigLen-20 || be.Uint32(cd[8:]) != 0x20400 ||
		be.Uint32(cd[12:]) != 0x20002 || identOff != 88 || be.Uint32(cd[24:]) != 0 || codeLimit != sigOff ||
		slots != (sigOff+4095)/4096 || cd[36] != 32 || cd[37] != 2 || cd[38] != 0 || cd[39] != 12 ||
		be.Uint64(cd[64:]) != 0 || be.Uint64(cd[72:]) != text.Filesz || be.Uint64(cd[80:]) != 1 ||
		hashOff+32*slots != sigLen-20 {
		t.Fatalf("CodeDirectory header %x", cd[:88])
	}
	for i := uint32(0); i < slots; i++ {
		page := sha256.Sum256(image[i*4096 : min((i+1)*4096, sigOff)])
		if got := cd[hashOff+32*i : hashOff+32*(i+1)]; !bytes.Equal(got, page[:]) {
			t.Fatalf("code slot %d is %x, want %x", i, got, page)
		}
	}
	// LC_UUID: SHA-256 of the signed bytes with the UUID zero, as a
	// version-8 UUID; the derived identifier names its first 8 bytes.
	uuidCmd := machoLoad(t, file, 0x1b)
	uuidAt := bytes.Index(image, uuidCmd) + 8
	unsigned := append([]byte(nil), image[:sigOff]...)
	copy(unsigned[uuidAt:uuidAt+16], make([]byte, 16))
	digest := sha256.Sum256(unsigned)
	want := digest[:16]
	want[6], want[8] = want[6]&0x0f|0x80, want[8]&0x3f|0x80
	if !bytes.Equal(uuidCmd[8:24], want) {
		t.Fatalf("LC_UUID %x, want %x", uuidCmd[8:24], want)
	}
	if ident := string(cd[identOff : identOff+20]); ident != "oak-"+hex.EncodeToString(want[:8]) || cd[identOff+20] != 0 {
		t.Fatalf("identifier %q, want oak-%x", cd[identOff:identOff+21], want[:8])
	}

	// The image is a function of the program: the same program yields the
	// same bytes, another table another UUID; an explicit identifier is
	// the CodeDirectory's.
	again, _ := machoTestImage(t, machoTestTable, "")
	if !bytes.Equal(again, image) {
		t.Fatal("the same program linked to different bytes")
	}
	other, _ := machoTestImage(t, []byte{7, 0, 0, 0, 41, 0, 0, 0, 9, 0, 0, 0, 11, 0, 0, 0}, "")
	if bytes.Equal(other[uuidAt:uuidAt+16], image[uuidAt:uuidAt+16]) {
		t.Fatal("a different program kept the UUID")
	}
	named, _ := machoTestImage(t, machoTestTable, "demo")
	namedSig := named[le.Uint32(machoLoadRaw(t, named, 0x1d)[8:]):]
	if !bytes.Equal(namedSig[20+88:20+88+5], []byte("demo\x00")) {
		t.Fatalf("explicit identifier not written: %q", namedSig[20+88:20+88+5])
	}
}

// machoLoadRaw finds a load command in an image debug/macho has not opened.
func machoLoadRaw(t *testing.T, image []byte, cmd uint32) []byte {
	t.Helper()
	file, err := macho.NewFile(bytes.NewReader(image))
	if err != nil {
		t.Fatal(err)
	}
	defer file.Close()
	return machoLoad(t, file, cmd)
}

// A program without constant tables has no __const, and the smallest one
// still fills the whole Mach-O structure.
func TestWriteExecutableDarwinTextOnly(t *testing.T) {
	unit, errs := ParseUnit("main.arm64.oakasm", "oak_main: () -> i32 = {\n  movz w0, #42\n  ret\n}\n")
	if len(errs) != 0 {
		t.Fatal(errs)
	}
	encoded, err := EncodeFunctions(unit.Functions, func(s string) string { return s })
	if err != nil {
		t.Fatal(err)
	}
	image, err := WriteExecutable(encoded, ExecutableOptions{OS: OSDarwin, Arch: ArchArm64, Entry: "oak_main"})
	if err != nil {
		t.Fatal(err)
	}
	file, err := macho.NewFile(bytes.NewReader(image))
	if err != nil {
		t.Fatal(err)
	}
	defer file.Close()
	if len(file.Sections) != 1 || file.Sections[0].Name != "__text" || file.Sections[0].Size != 8 {
		t.Fatalf("sections %v, want __text alone", file.Sections)
	}
	if text := file.Segment("__TEXT"); text == nil || text.Nsect != 1 {
		t.Fatalf("__TEXT %+v", text)
	}
	if entry := machoLoad(t, file, 0x80000028); binary.LittleEndian.Uint64(entry[8:]) != uint64(file.Sections[0].Offset) {
		t.Fatalf("LC_MAIN %x does not enter __text at %#x", entry, file.Sections[0].Offset)
	}
}

// A table of no bytes still has the __const section its symbol names.
func TestWriteExecutableDarwinEmptyTable(t *testing.T) {
	ret := binary.LittleEndian.AppendUint32(nil, 0xd65f03c0)
	image, err := WriteExecutable([]EncodedFunction{{Symbol: "oak_main", Arch: ArchArm64, Bytes: ret}},
		ExecutableOptions{OS: OSDarwin, Arch: ArchArm64, Entry: "oak_main", Data: []DataSymbol{{Name: "oak_data_E"}}})
	if err != nil {
		t.Fatal(err)
	}
	file, err := macho.NewFile(bytes.NewReader(image))
	if err != nil {
		t.Fatal(err)
	}
	defer file.Close()
	if len(file.Sections) != 2 || file.Sections[1].Name != "__const" || file.Sections[1].Size != 0 {
		t.Fatalf("sections %v, want __text and an empty __const", file.Sections)
	}
	for _, s := range file.Symtab.Syms {
		if s.Name == "_oak_data_E" && (s.Sect != 2 || s.Value != file.Sections[1].Addr) {
			t.Fatalf("empty table symbol %+v, want section 2 at %#x", s, file.Sections[1].Addr)
		}
	}
}

// What the darwin writer refuses, beside what every executable refuses.
func TestWriteExecutableDarwinAdmission(t *testing.T) {
	ret := binary.LittleEndian.AppendUint32(nil, 0xd65f03c0)
	call := binary.LittleEndian.AppendUint32(nil, 0x94000000) // bl, relocated
	for _, tc := range []struct {
		name   string
		fns    []EncodedFunction
		change func(*ExecutableOptions)
		want   string
	}{
		{"rv64 lane", []EncodedFunction{{Symbol: "main", Arch: ArchRV64, Bytes: []byte{0x67, 0x80, 0, 0}}}, func(o *ExecutableOptions) { o.Arch = ArchRV64 }, "darwin executables are arm64"},
		{"no entry", []EncodedFunction{{Symbol: "main", Arch: ArchArm64, Bytes: ret}}, func(o *ExecutableOptions) { o.Entry = "" }, "no entry symbol"},
		{"missing entry", []EncodedFunction{{Symbol: "other", Arch: ArchArm64, Bytes: ret}}, nil, "not a nonempty function"},
		{"empty entry", []EncodedFunction{{Symbol: "main", Arch: ArchArm64}}, nil, "not a nonempty function"},
		{"data entry", []EncodedFunction{{Symbol: "f", Arch: ArchArm64, Bytes: ret}}, func(o *ExecutableOptions) {
			o.Data = []DataSymbol{{Name: "main", Bytes: []byte{1, 2, 3, 4}}}
		}, "not a nonempty function"},
		{"truncated instruction", []EncodedFunction{{Symbol: "main", Arch: ArchArm64, Bytes: ret[:3]}}, nil, "instruction extent"},
		{"compressed arm64", []EncodedFunction{{Symbol: "main", Arch: ArchArm64, Bytes: ret, Compressed: true}}, nil, "instruction extent"},
		{"small alignment", []EncodedFunction{{Symbol: "main", Arch: ArchArm64, Bytes: ret, Align: 2}}, nil, "alignment"},
		{"page alignment exceeded", []EncodedFunction{{Symbol: "main", Arch: ArchArm64, Bytes: ret, Align: 8192}}, nil, "alignment"},
		{"data over page", []EncodedFunction{{Symbol: "main", Arch: ArchArm64, Bytes: ret}}, func(o *ExecutableOptions) {
			o.Data = []DataSymbol{{Name: "d", Bytes: []byte{1}, Align: 8192}}
		}, "page profile"},
		{"wrong-lane code", []EncodedFunction{{Symbol: "main", Arch: ArchArm64, Bytes: ret}, {Symbol: "g", Arch: ArchRV64, Bytes: []byte{0x67, 0x80, 0, 0}}}, nil, "rv64 code"},
		{"undefined callee", []EncodedFunction{{Symbol: "main", Arch: ArchArm64, Bytes: append(append([]byte{}, call...), ret...),
			Relocs: []Relocation{{Offset: 0, Kind: "call26", Symbol: "elsewhere"}}}}, nil, "undefined symbols [elsewhere]"},
		{"unresolvable relocation", []EncodedFunction{{Symbol: "main", Arch: ArchArm64, Bytes: append(append([]byte{}, call...), ret...),
			Relocs: []Relocation{{Offset: 0, Kind: "adr21", Symbol: "main"}}}}, nil, "cannot be resolved"},
		{"moved load address", []EncodedFunction{{Symbol: "main", Arch: ArchArm64, Bytes: ret}}, func(o *ExecutableOptions) { o.Base = 0x10000 }, "load address"},
		{"identifier with a space", []EncodedFunction{{Symbol: "main", Arch: ArchArm64, Bytes: ret}}, func(o *ExecutableOptions) { o.Identifier = "my tool" }, "identifier"},
		{"identifier too long", []EncodedFunction{{Symbol: "main", Arch: ArchArm64, Bytes: ret}}, func(o *ExecutableOptions) { o.Identifier = strings.Repeat("a", 129) }, "identifier"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			o := ExecutableOptions{OS: OSDarwin, Arch: ArchArm64, Entry: "main"}
			if tc.change != nil {
				tc.change(&o)
			}
			image, err := WriteExecutable(tc.fns, o)
			if err == nil || image != nil {
				t.Fatalf("accepted: %d bytes, error %v", len(image), err)
			}
			if !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("refusal %q does not say %q", err, tc.want)
			}
		})
	}
}

// On an arm64 Mac the image runs: the kernel accepts the ad-hoc signature,
// dyld enters oak_main, and the process exits with its result through
// libSystem. codesign and dyld_info, where present, judge the file with
// Apple's own validators. Elsewhere the test is skipped: the structure is
// checked above on every host.
func TestWriteExecutableDarwinRuns(t *testing.T) {
	if runtime.GOOS != "darwin" || runtime.GOARCH != "arm64" {
		t.Skipf("runs on darwin/arm64 only, not %s/%s", runtime.GOOS, runtime.GOARCH)
	}
	image, _ := machoTestImage(t, machoTestTable, "")
	path := filepath.Join(t.TempDir(), "oak_macho")
	if err := os.WriteFile(path, image, 0o755); err != nil {
		t.Fatal(err)
	}
	err := exec.Command(path).Run()
	exit, ok := err.(*exec.ExitError)
	if !ok || exit.ExitCode() != 42 {
		t.Fatalf("the executable exited with %v, want status 42", err)
	}
	if codesign, err := exec.LookPath("codesign"); err == nil {
		if out, err := exec.Command(codesign, "--verify", "--strict", path).CombinedOutput(); err != nil {
			t.Fatalf("codesign --verify --strict: %v\n%s", err, out)
		}
	}
	if dyldInfo, err := exec.LookPath("dyld_info"); err == nil {
		out, err := exec.Command(dyldInfo, "-validate_only", path).CombinedOutput()
		if err != nil || strings.TrimSpace(string(out)) != path+" [arm64]:" {
			t.Fatalf("dyld_info -validate_only: %v\n%s", err, out)
		}
	}
	// The signature is load-bearing: one flipped bit in __text and the
	// kernel refuses to run the program.
	file, err := macho.NewFile(bytes.NewReader(image))
	if err != nil {
		t.Fatal(err)
	}
	tampered := append([]byte(nil), image...)
	tampered[file.Sections[0].Offset] ^= 1
	file.Close()
	bad := filepath.Join(t.TempDir(), "oak_macho_tampered")
	if err := os.WriteFile(bad, tampered, 0o755); err != nil {
		t.Fatal(err)
	}
	err = exec.Command(bad).Run()
	if exit, ok := err.(*exec.ExitError); ok && exit.ExitCode() == -1 {
		return // killed: the kernel enforced the signature
	}
	// The image ran. Whether the kernel enforces code signatures is the
	// host's policy, not the image's: GitHub's macOS runners are virtual
	// machines that run a tampered image (the flipped bit turns `mov w0,
	// #42` into `mov w1, #42`, so it exits with argc, 1). What the image
	// owes is a signature that covers __text, which codesign checks on any
	// host.
	codesign, lookErr := exec.LookPath("codesign")
	if lookErr != nil {
		t.Fatalf("a tampered image ended with %v instead of death by signal, and there is no codesign to tell a relaxed host from an unbound signature", err)
	}
	if out, verifyErr := exec.Command(codesign, "--verify", "--strict", bad).CombinedOutput(); verifyErr == nil {
		t.Fatalf("a tampered image ended with %v and codesign accepts it: the signature does not cover __text\n%s", err, out)
	}
	t.Logf("this host's kernel ran a tampered image (%v); codesign rejects it, so the signature covers __text", err)
}
