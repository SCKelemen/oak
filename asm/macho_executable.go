package asm

import (
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"fmt"
)

// Mach-O executable emission (docs/spec/94-assembler.md §9, "Executables
// linked by the Oak assembler"): on darwin/arm64 a program whose every body
// the native backend lowered links here into an MH_EXECUTE image, still with
// no system linker and no C toolchain. The functions, their admission, the
// text and data layout and the PC-relative relocation patches are the ELF
// writer's (WriteExecutable); only the container differs.
//
// There is no start stub. LC_MAIN names the program's main itself: dyld
// calls it as C's main(argc, argv, envp, apple) and passes its i32 result to
// exit(), which is what the Linux stub does with the exit system call
// (Darwin's system call numbers are not a stable interface; libSystem's
// exit is). arm64 macOS runs only dyld-loaded, position-independent,
// code-signed executables, so the image carries:
//
//	__PAGEZERO  4 GiB, no access: the hard page zero the kernel requires
//	            of a 64-bit process
//	__TEXT      r-x at 0x100000000 from file offset 0: the header, the
//	            load commands, __text (the functions) and __const (the
//	            constant tables), padded to the 16 KiB arm64 page — the
//	            ELF writer's one read-and-execute segment
//	__LINKEDIT  r--: the chained-fixups header (no fixups), the export trie
//	            (__mh_execute_header alone), the symbol table and its
//	            strings, and last the code signature
//
// and the load commands LC_DYLD_CHAINED_FIXUPS, LC_DYLD_EXPORTS_TRIE,
// LC_SYMTAB, LC_DYSYMTAB, LC_LOAD_DYLINKER (/usr/lib/dyld), LC_UUID,
// LC_BUILD_VERSION (macOS 12.0), LC_MAIN, LC_LOAD_DYLIB
// (/usr/lib/libSystem.B.dylib, from which nothing is imported: dyld
// refuses a main executable that links no dylib — "missing LC_LOAD_DYLIB
// (must link with at least libSystem.dylib)" — and Apple's linker will not
// write one) and LC_CODE_SIGNATURE. No __DATA: a natively linked program
// has no writable globals, and the tables are constant.
//
// Every reference in the text is PC-relative — the B/BL/B.cond immediates
// and the ADRP+ADD pairs resolveRelocations patches — so the image needs no
// rebase and no bind: the kernel slides it (MH_PIE) by a multiple of the
// 16 KiB page, which leaves every displacement and ADRP's 4 KiB page
// difference unchanged. The code signature is ad hoc: a linker-signed
// CodeDirectory of SHA-256 hashes of every 4 KiB page before it, in an
// embedded-signature SuperBlob (kern/cs_blobs.h). The image is a function
// of the program alone: no timestamps; LC_UUID is a hash of the bytes the
// signature covers, and the default signing identifier is derived from it.
//
// Outside this writer, and outside the proof boundary: XNU's Mach-O loader,
// dyld, libSystem's exit, and the kernel's acceptance of an ad-hoc
// signature. Every offset and count is still computed from the bytes and
// checked against the field that carries it; a relocation the writer
// cannot resolve, an undefined symbol, or a layout the format cannot carry
// is an error, never a silently wrong image.

const (
	// machoTextAddress is the address of __TEXT, just above __PAGEZERO.
	machoTextAddress = 0x1_0000_0000
	// machoSegmentAlign is the arm64 VM page: every segment's address and
	// file offset are multiples of it.
	machoSegmentAlign = 0x4000
	// machoSignPageShift is log2 of the CodeDirectory's page: 4 KiB, which
	// the kernel accepts beside its own 16 KiB page.
	machoSignPageShift = 12
	// machoMinOS is LC_BUILD_VERSION's minos and sdk, macOS 12.0.0, X.Y.Z
	// in nibbles xxxx.yy.zz: the deployment target from which Apple's
	// linker writes LC_DYLD_CHAINED_FIXUPS by default. No older release is
	// claimed.
	machoMinOS = 12 << 16
	// The dynamic linker the kernel starts, and the one dylib dyld requires
	// a main executable to link.
	machoDylinker  = "/usr/lib/dyld"
	machoLibSystem = "/usr/lib/libSystem.B.dylib"
)

// mach-o/loader.h, mach/machine.h, mach/vm_prot.h, mach-o/nlist.h.
const (
	machoMagic64          = 0xfeedfacf // MH_MAGIC_64
	machoCPUTypeARM64     = 0x0100000c // CPU_TYPE_ARM64: CPU_TYPE_ARM (12) | CPU_ARCH_ABI64
	machoCPUSubtypeAll    = 0          // CPU_SUBTYPE_ARM64_ALL
	machoFileExecute      = 0x2        // MH_EXECUTE
	machoNoUndefs         = 0x1        // MH_NOUNDEFS
	machoDyldLink         = 0x4        // MH_DYLDLINK
	machoTwoLevel         = 0x80       // MH_TWOLEVEL
	machoPIE              = 0x200000   // MH_PIE
	machoLCSymtab         = 0x2        // LC_SYMTAB
	machoLCDysymtab       = 0xb        // LC_DYSYMTAB
	machoLCLoadDylib      = 0xc        // LC_LOAD_DYLIB
	machoLCLoadDylinker   = 0xe        // LC_LOAD_DYLINKER
	machoLCSegment64      = 0x19       // LC_SEGMENT_64
	machoLCUUID           = 0x1b       // LC_UUID
	machoLCCodeSignature  = 0x1d       // LC_CODE_SIGNATURE
	machoLCMain           = 0x80000028 // LC_MAIN: 0x28 | LC_REQ_DYLD
	machoLCBuildVersion   = 0x32       // LC_BUILD_VERSION
	machoLCExportsTrie    = 0x80000033 // LC_DYLD_EXPORTS_TRIE: 0x33 | LC_REQ_DYLD
	machoLCChainedFixups  = 0x80000034 // LC_DYLD_CHAINED_FIXUPS: 0x34 | LC_REQ_DYLD
	machoPlatformMacOS    = 1          // PLATFORM_MACOS
	machoProtRead         = 0x1        // VM_PROT_READ
	machoProtExecute      = 0x4        // VM_PROT_EXECUTE
	machoSectionText      = 0x80000400 // S_REGULAR | S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS
	machoNSect            = 0x0e       // N_SECT
	machoNExt             = 0x01       // N_EXT
	machoRefDynamically   = 0x0010     // REFERENCED_DYNAMICALLY (n_desc)
	machoHeaderSize       = 32         // struct mach_header_64
	machoSegmentSize      = 72         // struct segment_command_64
	machoSectionSize      = 80         // struct section_64
	machoNlistSize        = 16         // struct nlist_64
	machoLinkeditDataSize = 16         // struct linkedit_data_command
	machoSymtabSize       = 24         // struct symtab_command
	machoDysymtabSize     = 80         // struct dysymtab_command
	machoUUIDSize         = 24         // struct uuid_command
	machoBuildVersionSize = 24         // struct build_version_command, ntools = 0
	machoEntryPointSize   = 24         // struct entry_point_command
	machoDylinkerSize     = 12         // struct dylinker_command, before the path
	machoDylibSize        = 24         // struct dylib_command, before the path
	machoSegments         = 3          // __PAGEZERO, __TEXT, __LINKEDIT
	machoLoadCommands     = 13
)

// kern/cs_blobs.h.
const (
	csMagicEmbeddedSignature = 0xfade0cc0 // CSMAGIC_EMBEDDED_SIGNATURE
	csMagicCodeDirectory     = 0xfade0c02 // CSMAGIC_CODEDIRECTORY
	csSlotCodeDirectory      = 0          // CSSLOT_CODEDIRECTORY
	csSupportsExecSeg        = 0x20400    // CS_SUPPORTSEXECSEG: the version this CodeDirectory has
	csAdhoc                  = 0x2        // CS_ADHOC
	csLinkerSigned           = 0x20000    // CS_LINKER_SIGNED
	csHashTypeSHA256         = 2          // CS_HASHTYPE_SHA256
	csSHA256Len              = 32         // CS_SHA256_LEN
	csExecSegMainBinary      = 0x1        // CS_EXECSEG_MAIN_BINARY
	csSuperBlobHeader        = 12         // struct __SC_SuperBlob, before its index
	csBlobIndexSize          = 8          // struct __BlobIndex
	csCodeDirectoryHeader    = 88         // struct __CodeDirectory through end_withExecSeg
)

// machoIdentifierOK reports a code-signing identifier the writer admits.
func machoIdentifierOK(id string) bool {
	if id == "" || len(id) > 128 {
		return false
	}
	for _, c := range []byte(id) {
		switch {
		case 'a' <= c && c <= 'z', 'A' <= c && c <= 'Z', '0' <= c && c <= '9', c == '.', c == '-', c == '_':
		default:
			return false
		}
	}
	return true
}

// writeMachOExecutable links the encoded functions into a darwin/arm64
// Mach-O executable whose LC_MAIN entry is o.Entry.
func writeMachOExecutable(functions []EncodedFunction, o ExecutableOptions) ([]byte, error) {
	if o.Arch != ArchArm64 {
		return nil, fmt.Errorf("executable: no darwin executable for the %q lane (darwin executables are arm64)", o.Arch)
	}
	if o.Base != 0 && o.Base != machoTextAddress {
		return nil, fmt.Errorf("executable: the darwin load address is %#x, above the 4 GiB __PAGEZERO, not %#x", uint64(machoTextAddress), o.Base)
	}
	if o.Entry == "" {
		return nil, fmt.Errorf("executable: no entry symbol")
	}
	entryFound := false
	for _, fn := range functions {
		if fn.Symbol == o.Entry && len(fn.Bytes) != 0 {
			entryFound = true
		}
	}
	if !entryFound {
		return nil, fmt.Errorf("executable: entry %q is not a nonempty function", o.Entry)
	}
	for _, d := range o.Data {
		if d.Align > 4096 || d.Align < 0 {
			return nil, fmt.Errorf("executable: data alignment %d is outside the page profile", d.Align)
		}
	}
	// The identifier's length fixes the signature's; a derived one is
	// "oak-" and 8 bytes of the UUID in hex, known only once the image is.
	identifier := o.Identifier
	derivedIdentifier := identifier == ""
	identifierLen := int64(len(identifier))
	if derivedIdentifier {
		identifierLen = int64(len("oak-") + 2*8)
	} else if !machoIdentifierOK(identifier) {
		return nil, fmt.Errorf("executable: code-signing identifier %q (letters, digits, '.', '-', '_'; 1 to 128 bytes)", identifier)
	}
	if err := admitExecutableFunctions(functions, o); err != nil {
		return nil, err
	}
	layout, err := layOut(functions)
	if err != nil {
		return nil, err
	}
	if err := layout.addData(o.Data); err != nil {
		return nil, err
	}
	if len(layout.undefined) != 0 {
		return nil, fmt.Errorf("executable: undefined symbols %v (every function the program reaches must be lowered natively)", layout.undefined)
	}
	if layout.align > 4096 {
		return nil, fmt.Errorf("executable: a function alignment of %d exceeds the page", layout.align)
	}
	dataAlign := max(layout.dataAlign, 1)
	if dataAlign > 4096 {
		return nil, fmt.Errorf("executable: data alignment %d exceeds the page", dataAlign)
	}

	// The load commands, in the order the system linker writes them.
	// __const exists when the program has a table (of any length): its
	// symbols name section 2.
	nsects := int64(1)
	if len(layout.dataSyms) != 0 {
		nsects = 2 // __text, then __const
	}
	dylinkerCmd := alignUp(machoDylinkerSize+int64(len(machoDylinker))+1, 8)
	dylibCmd := alignUp(machoDylibSize+int64(len(machoLibSystem))+1, 8)
	textCmd := machoSegmentSize + machoSectionSize*nsects
	sizeofcmds := machoSegmentSize + textCmd + machoSegmentSize + // __PAGEZERO, __TEXT, __LINKEDIT
		machoLinkeditDataSize + machoLinkeditDataSize + // LC_DYLD_CHAINED_FIXUPS, LC_DYLD_EXPORTS_TRIE
		machoSymtabSize + machoDysymtabSize + dylinkerCmd + machoUUIDSize +
		machoBuildVersionSize + machoEntryPointSize + dylibCmd +
		machoLinkeditDataSize // LC_CODE_SIGNATURE

	// __TEXT: the headers, then the text at its alignment, then the data at
	// its own; file offset and address differ by machoTextAddress throughout.
	textOff := alignUp(machoHeaderSize+sizeofcmds, layout.align)
	dataOff := alignUp(textOff+int64(len(layout.text)), dataAlign)
	textEnd := textOff + int64(len(layout.text))
	if nsects == 2 {
		textEnd = dataOff + int64(len(layout.data))
	}
	textSegSize := alignUp(textEnd, machoSegmentAlign)
	textAddr := uint64(machoTextAddress) + uint64(textOff)
	dataAddr := uint64(machoTextAddress) + uint64(dataOff)
	symbolAddr := map[string]uint64{}
	for _, d := range layout.defined {
		symbolAddr[d.name] = textAddr + uint64(d.offset)
	}
	for _, d := range layout.dataSyms {
		symbolAddr[d.name] = dataAddr + uint64(d.offset)
	}
	if err := resolveRelocations(layout, textAddr, symbolAddr); err != nil {
		return nil, err
	}
	entryOff := symbolAddr[o.Entry] - machoTextAddress
	if entryOff < uint64(textOff) || entryOff >= uint64(textOff)+uint64(len(layout.text)) {
		return nil, fmt.Errorf("executable: entry %q at __TEXT+%#x is outside __text", o.Entry, entryOff)
	}

	// __LINKEDIT: every blob at an 8-byte boundary, the signature at 16 and
	// last, ending the segment and the file.
	fixups := machoChainedFixups(machoSegments)
	trie := machoExportTrie()
	linkeditOff := textSegSize
	fixupsOff := linkeditOff
	trieOff := fixupsOff + int64(len(fixups))
	symOff := trieOff + int64(len(trie))
	// Symbols: the functions and tables as local N_SECT symbols (for tools;
	// nothing resolves against them), then __mh_execute_header, the one
	// external definition, as every linked executable defines it.
	type nlist struct {
		name  string
		typ   uint8
		sect  uint8
		desc  uint16
		value uint64
	}
	var symbols []nlist
	for _, d := range layout.defined {
		symbols = append(symbols, nlist{name: "_" + d.name, typ: machoNSect, sect: 1, value: textAddr + uint64(d.offset)})
	}
	for _, d := range layout.dataSyms {
		symbols = append(symbols, nlist{name: "_" + d.name, typ: machoNSect, sect: 2, value: dataAddr + uint64(d.offset)})
	}
	locals := len(symbols)
	symbols = append(symbols, nlist{name: "__mh_execute_header", typ: machoNSect | machoNExt, sect: 1, desc: machoRefDynamically, value: machoTextAddress})
	strtab := []byte{0} // n_strx 0 is the empty name
	strIndex := make([]uint32, len(symbols))
	for i, s := range symbols {
		strIndex[i] = uint32(len(strtab))
		strtab = append(strtab, s.name...)
		strtab = append(strtab, 0)
	}
	for len(strtab)%8 != 0 {
		strtab = append(strtab, 0)
	}
	strOff := symOff + machoNlistSize*int64(len(symbols))
	sigOff := alignUp(strOff+int64(len(strtab)), 16)
	pageSize := int64(1) << machoSignPageShift
	codeSlots := (sigOff + pageSize - 1) / pageSize
	cdLen := csCodeDirectoryHeader + identifierLen + 1 + csSHA256Len*codeSlots
	sigLen := csSuperBlobHeader + csBlobIndexSize + cdLen
	total := sigOff + sigLen
	if total > 1<<31 {
		return nil, fmt.Errorf("executable: %d bytes exceed the writer's reach", total)
	}
	linkeditSize := total - linkeditOff

	out := make([]byte, 0, total)
	le := binary.LittleEndian
	put32 := func(v uint32) { out = le.AppendUint32(out, v) }
	put64 := func(v uint64) { out = le.AppendUint64(out, v) }
	name16 := func(name string) {
		var field [16]byte
		copy(field[:], name)
		out = append(out, field[:]...)
	}
	pad := func(to int64) {
		for int64(len(out)) < to {
			out = append(out, 0)
		}
	}
	// mach-o/loader.h: struct mach_header_64.
	put32(machoMagic64)
	put32(machoCPUTypeARM64)
	put32(machoCPUSubtypeAll)
	put32(machoFileExecute)
	put32(machoLoadCommands)
	put32(uint32(sizeofcmds))
	put32(machoNoUndefs | machoDyldLink | machoTwoLevel | machoPIE)
	put32(0) // reserved
	segment := func(name string, cmdsize int64, vmaddr, vmsize, fileoff, filesize uint64, prot uint32, sects int64) {
		// struct segment_command_64: maxprot = initprot.
		put32(machoLCSegment64)
		put32(uint32(cmdsize))
		name16(name)
		put64(vmaddr)
		put64(vmsize)
		put64(fileoff)
		put64(filesize)
		put32(prot)
		put32(prot)
		put32(uint32(sects))
		put32(0) // flags
	}
	section := func(sect, seg string, addr, size uint64, offset int64, align int64, flags uint32) {
		// struct section_64: no relocations remain in an executable.
		name16(sect)
		name16(seg)
		put64(addr)
		put64(size)
		put32(uint32(offset))
		put32(log2Align(align))
		put32(0) // reloff
		put32(0) // nreloc
		put32(flags)
		put32(0) // reserved1
		put32(0) // reserved2
		put32(0) // reserved3
	}
	linkeditData := func(cmd uint32, off, size int64) {
		// struct linkedit_data_command.
		put32(cmd)
		put32(machoLinkeditDataSize)
		put32(uint32(off))
		put32(uint32(size))
	}
	segment("__PAGEZERO", machoSegmentSize, 0, machoTextAddress, 0, 0, 0, 0)
	segment("__TEXT", textCmd, machoTextAddress, uint64(textSegSize), 0, uint64(textSegSize), machoProtRead|machoProtExecute, nsects)
	section("__text", "__TEXT", textAddr, uint64(len(layout.text)), textOff, layout.align, machoSectionText)
	if nsects == 2 {
		section("__const", "__TEXT", dataAddr, uint64(len(layout.data)), dataOff, dataAlign, 0 /* S_REGULAR */)
	}
	segment("__LINKEDIT", machoSegmentSize, machoTextAddress+uint64(textSegSize), uint64(alignUp(linkeditSize, machoSegmentAlign)), uint64(linkeditOff), uint64(linkeditSize), machoProtRead, 0)
	linkeditData(machoLCChainedFixups, fixupsOff, int64(len(fixups)))
	linkeditData(machoLCExportsTrie, trieOff, int64(len(trie)))
	// struct symtab_command.
	put32(machoLCSymtab)
	put32(machoSymtabSize)
	put32(uint32(symOff))
	put32(uint32(len(symbols)))
	put32(uint32(strOff))
	put32(uint32(len(strtab)))
	// struct dysymtab_command: the locals, then the one external
	// definition, no undefined symbols; no tables of contents, modules,
	// indirect symbols, or relocations.
	put32(machoLCDysymtab)
	put32(machoDysymtabSize)
	put32(0)              // ilocalsym
	put32(uint32(locals)) // nlocalsym
	put32(uint32(locals)) // iextdefsym
	put32(1)              // nextdefsym
	put32(uint32(len(symbols)))
	put32(0) // nundefsym
	for i := 0; i < 12; i++ {
		put32(0) // tocoff … nlocrel
	}
	// struct dylinker_command: the path at offset 12, NUL-padded to the
	// command's size.
	dylinkerStart := int64(len(out))
	put32(machoLCLoadDylinker)
	put32(uint32(dylinkerCmd))
	put32(machoDylinkerSize)
	out = append(out, machoDylinker...)
	pad(dylinkerStart + dylinkerCmd)
	// struct uuid_command: zero until the image is complete.
	put32(machoLCUUID)
	put32(machoUUIDSize)
	uuidOff := int64(len(out))
	out = append(out, make([]byte, 16)...)
	// struct build_version_command: macOS, no tool entries.
	put32(machoLCBuildVersion)
	put32(machoBuildVersionSize)
	put32(machoPlatformMacOS)
	put32(machoMinOS) // minos
	put32(machoMinOS) // sdk
	put32(0)          // ntools
	// struct entry_point_command: main's offset in __TEXT, the default stack.
	put32(machoLCMain)
	put32(machoEntryPointSize)
	put64(entryOff)
	put64(0) // stacksize
	// struct dylib_command: the path at offset 24, NUL-padded to the
	// command's size; compatibility 1.0.0, which every libSystem
	// satisfies; the timestamp the system linker writes (2), not a clock.
	dylibStart := int64(len(out))
	put32(machoLCLoadDylib)
	put32(uint32(dylibCmd))
	put32(machoDylibSize)
	put32(2)       // timestamp
	put32(1 << 16) // current_version 1.0.0
	put32(1 << 16) // compatibility_version 1.0.0
	out = append(out, machoLibSystem...)
	pad(dylibStart + dylibCmd)
	linkeditData(machoLCCodeSignature, sigOff, sigLen)
	if int64(len(out)) != machoHeaderSize+sizeofcmds {
		return nil, fmt.Errorf("executable: Mach-O load commands wrote %d bytes, planned %d", int64(len(out))-machoHeaderSize, sizeofcmds)
	}
	pad(textOff)
	out = append(out, layout.text...)
	if nsects == 2 {
		pad(dataOff)
		out = append(out, layout.data...)
	}
	pad(textSegSize)
	out = append(out, fixups...)
	out = append(out, trie...)
	for i, s := range symbols {
		// struct nlist_64.
		put32(strIndex[i])
		out = append(out, s.typ, s.sect)
		out = le.AppendUint16(out, s.desc)
		put64(s.value)
	}
	out = append(out, strtab...)
	pad(sigOff)
	if int64(len(out)) != sigOff {
		return nil, fmt.Errorf("executable: Mach-O image wrote %d bytes before the signature, planned %d", len(out), sigOff)
	}

	// The content identity: SHA-256 over every byte the signature covers,
	// with the UUID itself zero, as an RFC 9562 version 8 UUID (§5.8; the
	// name-based example of Appendix B.2 hashes with SHA-256 likewise).
	digest := sha256.Sum256(out)
	var uuid [16]byte
	copy(uuid[:], digest[:16])
	uuid[6] = uuid[6]&0x0f | 0x80 // version 8
	uuid[8] = uuid[8]&0x3f | 0x80 // variant 10
	copy(out[uuidOff:], uuid[:])
	if derivedIdentifier {
		identifier = "oak-" + hex.EncodeToString(uuid[:8])
	}
	signature, err := machoAdhocSignature(out, identifier, uint64(textSegSize))
	if err != nil {
		return nil, err
	}
	if int64(len(signature)) != sigLen {
		return nil, fmt.Errorf("executable: code signature of %d bytes, planned %d", len(signature), sigLen)
	}
	out = append(out, signature...)
	if int64(len(out)) != total {
		return nil, fmt.Errorf("executable: wrote %d bytes, laid out %d", len(out), total)
	}
	return out, nil
}

// machoChainedFixups is the LC_DYLD_CHAINED_FIXUPS payload of an image with
// no fixups (mach-o/fixup-chains.h): struct dyld_chained_fixups_header, then
// struct dyld_chained_starts_in_image with one seg_info_offset per segment,
// each 0 (no chain starts in the segment), an empty imports table, and a
// symbol pool holding the empty string. dyld requires seg_count to match
// the image's segments.
func machoChainedFixups(segments int) []byte {
	const header = 28 // struct dyld_chained_fixups_header
	le := binary.LittleEndian
	startsOff := uint32(alignUp(header, 8))
	importsOff := startsOff + 4 + 4*uint32(segments)
	out := make([]byte, 0, 64)
	out = le.AppendUint32(out, 0)          // fixups_version
	out = le.AppendUint32(out, startsOff)  // starts_offset
	out = le.AppendUint32(out, importsOff) // imports_offset
	out = le.AppendUint32(out, importsOff) // symbols_offset: imports_count is 0
	out = le.AppendUint32(out, 0)          // imports_count
	out = le.AppendUint32(out, 1)          // imports_format: DYLD_CHAINED_IMPORT
	out = le.AppendUint32(out, 0)          // symbols_format: uncompressed
	for len(out) < int(startsOff) {
		out = append(out, 0)
	}
	out = le.AppendUint32(out, uint32(segments)) // seg_count
	for i := 0; i < segments; i++ {
		out = le.AppendUint32(out, 0) // seg_info_offset: no fixups
	}
	out = append(out, 0) // the symbol pool: the empty string
	for len(out)%8 != 0 {
		out = append(out, 0)
	}
	return out
}

// machoExportTrie is the LC_DYLD_EXPORTS_TRIE payload (mach-o/loader.h,
// struct dyld_info_command's description of the export trie): a root node
// with no terminal information and one edge, "__mh_execute_header", to a
// terminal node — two bytes of information: flags
// EXPORT_SYMBOL_FLAGS_KIND_REGULAR, then the offset 0 from the image's
// header, each a one-byte ULEB128 — with no edges.
func machoExportTrie() []byte {
	const name = "__mh_execute_header"
	out := []byte{0x00, 0x01} // root: no terminal information, one edge
	out = append(out, name...)
	out = append(out, 0)
	out = append(out, byte(len(out)+1))       // the child's offset, < 0x80: one ULEB128 byte
	out = append(out, 0x02, 0x00, 0x00, 0x00) // terminal size 2, flags, offset, no edges
	for len(out)%8 != 0 {
		out = append(out, 0)
	}
	return out
}

// machoAdhocSignature is the embedded code signature of image, whose bytes
// are everything before the signature (kern/cs_blobs.h): a SuperBlob
// (CSMAGIC_EMBEDDED_SIGNATURE) indexing one CodeDirectory
// (CSMAGIC_CODEDIRECTORY, version CS_SUPPORTSEXECSEG) flagged CS_ADHOC |
// CS_LINKER_SIGNED, with no special slots, the SHA-256 hash of each 4 KiB
// page of image (the last one short) as its code slots, codeLimit the
// image's length, and the executable segment [0, execSegLimit) marked
// CS_EXECSEG_MAIN_BINARY. Every field is big-endian.
func machoAdhocSignature(image []byte, identifier string, execSegLimit uint64) ([]byte, error) {
	if len(image) == 0 || int64(len(image)) > 1<<31 {
		return nil, fmt.Errorf("executable: %d bytes to sign", len(image))
	}
	pageSize := 1 << machoSignPageShift
	slots := (len(image) + pageSize - 1) / pageSize
	hashOffset := csCodeDirectoryHeader + len(identifier) + 1
	cdLen := hashOffset + csSHA256Len*slots
	be := binary.BigEndian
	out := make([]byte, 0, csSuperBlobHeader+csBlobIndexSize+cdLen)
	// struct __SC_SuperBlob with its one struct __BlobIndex.
	out = be.AppendUint32(out, csMagicEmbeddedSignature)
	out = be.AppendUint32(out, uint32(csSuperBlobHeader+csBlobIndexSize+cdLen))
	out = be.AppendUint32(out, 1) // count
	out = be.AppendUint32(out, csSlotCodeDirectory)
	out = be.AppendUint32(out, csSuperBlobHeader+csBlobIndexSize)
	// struct __CodeDirectory through end_withExecSeg.
	out = be.AppendUint32(out, csMagicCodeDirectory)
	out = be.AppendUint32(out, uint32(cdLen))
	out = be.AppendUint32(out, csSupportsExecSeg)                           // version
	out = be.AppendUint32(out, csAdhoc|csLinkerSigned)                      // flags
	out = be.AppendUint32(out, uint32(hashOffset))                          // hashOffset: code slot 0
	out = be.AppendUint32(out, csCodeDirectoryHeader)                       // identOffset
	out = be.AppendUint32(out, 0)                                           // nSpecialSlots
	out = be.AppendUint32(out, uint32(slots))                               // nCodeSlots
	out = be.AppendUint32(out, uint32(len(image)))                          // codeLimit
	out = append(out, csSHA256Len, csHashTypeSHA256, 0, machoSignPageShift) // hashSize, hashType, platform, pageSize
	out = be.AppendUint32(out, 0)                                           // spare2
	out = be.AppendUint32(out, 0)                                           // scatterOffset
	out = be.AppendUint32(out, 0)                                           // teamOffset
	out = be.AppendUint32(out, 0)                                           // spare3
	out = be.AppendUint64(out, 0)                                           // codeLimit64: codeLimit holds it
	out = be.AppendUint64(out, 0)                                           // execSegBase: __TEXT's file offset
	out = be.AppendUint64(out, execSegLimit)                                // execSegLimit: __TEXT's file size
	out = be.AppendUint64(out, csExecSegMainBinary)                         // execSegFlags
	out = append(out, identifier...)
	out = append(out, 0)
	for start := 0; start < len(image); start += pageSize {
		page := sha256.Sum256(image[start:min(start+pageSize, len(image))])
		out = append(out, page[:]...)
	}
	return out, nil
}
