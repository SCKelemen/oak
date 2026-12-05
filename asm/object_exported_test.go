package asm

import (
	"bytes"
	"debug/elf"
	"debug/macho"
	"testing"
)

// ObjectOptions.Exported (docs/spec/90-backend.md section 9a): a symbol the
// object defines and does not export is local, the local symbols come
// before the global ones as ELF requires, and a relocation still names the
// symbol it named, whichever side of that line the symbol is on.
func TestObjectExportedSymbolsAreTheGlobalOnes(t *testing.T) {
	bl := []byte{0x00, 0x00, 0x00, 0x94} // bl <target>, the target a relocation
	ret := []byte{0xc0, 0x03, 0x5f, 0xd6}
	functions := []EncodedFunction{
		{Symbol: "oak_once", Bytes: append(append([]byte{}, bl...), bl...), Relocs: []Relocation{
			{Offset: 0, Kind: "call26", Symbol: "oak_helper"},
			{Offset: 4, Kind: "call26", Symbol: "memcpy"},
		}},
		{Symbol: "oak_helper", Bytes: append(append([]byte{}, bl...), ret...), Relocs: []Relocation{
			{Offset: 0, Kind: "call26", Symbol: "oak_once"},
		}},
	}
	data := []DataSymbol{{Name: "oak_data_table", Bytes: []byte{1, 2, 3, 4}}}
	for _, tc := range []struct {
		name     string
		exported map[string]bool
		binding  map[string]elf.SymBind
	}{
		{"every symbol global without the option", nil, map[string]elf.SymBind{"oak_once": elf.STB_GLOBAL, "oak_helper": elf.STB_GLOBAL, "oak_data_table": elf.STB_GLOBAL, "memcpy": elf.STB_GLOBAL}},
		{"only the exports global with it", map[string]bool{"oak_once": true}, map[string]elf.SymBind{"oak_once": elf.STB_GLOBAL, "oak_helper": elf.STB_LOCAL, "oak_data_table": elf.STB_LOCAL, "memcpy": elf.STB_GLOBAL}},
		{"nothing exported", map[string]bool{}, map[string]elf.SymBind{"oak_once": elf.STB_LOCAL, "oak_helper": elf.STB_LOCAL, "oak_data_table": elf.STB_LOCAL, "memcpy": elf.STB_GLOBAL}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			object, err := WriteObjectWith(ELF, functions, ObjectOptions{Data: data, Exported: tc.exported})
			if err != nil {
				t.Fatal(err)
			}
			file, err := elf.NewFile(bytes.NewReader(object))
			if err != nil {
				t.Fatal(err)
			}
			symbols, err := file.Symbols()
			if err != nil {
				t.Fatal(err)
			}
			// debug/elf drops the null symbol: symbols[i] is entry i+1.
			seenGlobal := false
			locals := 1
			for _, s := range symbols {
				bind := elf.ST_BIND(s.Info)
				if bind == elf.STB_LOCAL {
					if seenGlobal {
						t.Errorf("the local symbol %q follows a global one", s.Name)
					}
					locals++
				} else {
					seenGlobal = true
				}
				if want, named := tc.binding[s.Name]; named && bind != want {
					t.Errorf("%s is %v, want %v", s.Name, bind, want)
				}
			}
			// sh_info of the symbol table is the index of the first
			// global symbol: a linker rejects an object that says otherwise.
			if table := file.Section(".symtab"); table == nil || int(table.Info) != locals {
				t.Fatalf("the symbol table says its first global symbol is %d; it is %d", table.Info, locals)
			}
			// Each relocation of .text names the symbol it was given.
			section := file.Section(".rela.text")
			if section == nil {
				t.Fatal("the object has no .rela.text")
			}
			raw, err := section.Data()
			if err != nil {
				t.Fatal(err)
			}
			want := map[uint64]string{0: "oak_helper", 4: "memcpy", 8: "oak_once"}
			if len(raw) != 24*len(want) {
				t.Fatalf("%d bytes of relocations, want %d entries", len(raw), len(want))
			}
			for at := 0; at < len(raw); at += 24 {
				offset := file.ByteOrder.Uint64(raw[at:])
				index := file.ByteOrder.Uint64(raw[at+8:]) >> 32
				if index == 0 || int(index) > len(symbols) {
					t.Fatalf("the relocation at %d names symbol %d of %d", offset, index, len(symbols))
				}
				if got := symbols[index-1].Name; got != want[offset] {
					t.Errorf("the relocation at %d names %s, want %s", offset, got, want[offset])
				}
			}
		})
	}
}

func TestMachOObjectExportedSymbolsAreExternal(t *testing.T) {
	bl := []byte{0x00, 0x00, 0x00, 0x94} // bl <target>, the target a relocation
	ret := []byte{0xc0, 0x03, 0x5f, 0xd6}
	functions := []EncodedFunction{
		{Symbol: "oak_once", Bytes: append(append([]byte{}, bl...), bl...), Relocs: []Relocation{
			{Offset: 0, Kind: "call26", Symbol: "oak_helper"},
			{Offset: 4, Kind: "call26", Symbol: "memcpy"},
		}},
		{Symbol: "oak_helper", Bytes: append(append([]byte{}, bl...), ret...), Relocs: []Relocation{
			{Offset: 0, Kind: "call26", Symbol: "oak_once"},
		}},
	}
	data := []DataSymbol{{Name: "oak_data_table", Bytes: []byte{1, 2, 3, 4}}}
	const (
		nSectLocal  = 0x0e // N_SECT
		nSectExtern = 0x0f // N_SECT | N_EXT
		nUndfExtern = 0x01 // N_UNDF | N_EXT
	)
	for _, tc := range []struct {
		name     string
		exported map[string]bool
		wantType map[string]uint8
	}{
		{"every symbol external without the option", nil, map[string]uint8{"_oak_once": nSectExtern, "_oak_helper": nSectExtern, "_oak_data_table": nSectExtern, "_memcpy": nUndfExtern}},
		{"only the exports external with it", map[string]bool{"oak_once": true}, map[string]uint8{"_oak_once": nSectExtern, "_oak_helper": nSectLocal, "_oak_data_table": nSectLocal, "_memcpy": nUndfExtern}},
		{"nothing exported", map[string]bool{}, map[string]uint8{"_oak_once": nSectLocal, "_oak_helper": nSectLocal, "_oak_data_table": nSectLocal, "_memcpy": nUndfExtern}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			object, err := WriteObjectWith(MachO, functions, ObjectOptions{Data: data, Exported: tc.exported})
			if err != nil {
				t.Fatal(err)
			}
			file, err := macho.NewFile(bytes.NewReader(object))
			if err != nil {
				t.Fatal(err)
			}
			if file.Symtab == nil {
				t.Fatal("missing Mach-O symtab")
			}
			seenExt := false
			got := map[string]uint8{}
			for _, s := range file.Symtab.Syms {
				if s.Type&0x01 != 0 {
					seenExt = true
				} else if seenExt {
					t.Errorf("local symbol %q follows an external symbol", s.Name)
				}
				got[s.Name] = s.Type
			}
			for name, want := range tc.wantType {
				if got[name] != want {
					t.Errorf("%s n_type = %#02x, want %#02x", name, got[name], want)
				}
			}
			text := file.Section("__text")
			if text == nil {
				t.Fatal("missing __text section")
			}
			wantRelocs := map[uint32]string{0: "_oak_helper", 4: "_memcpy", 8: "_oak_once"}
			if len(text.Relocs) != len(wantRelocs) {
				t.Fatalf("got %d relocations, want %d", len(text.Relocs), len(wantRelocs))
			}
			for _, r := range text.Relocs {
				if !r.Extern || int(r.Value) >= len(file.Symtab.Syms) {
					t.Fatalf("invalid relocation %+v", r)
				}
				if sym := file.Symtab.Syms[r.Value].Name; sym != wantRelocs[r.Addr] {
					t.Errorf("relocation at %d names %s, want %s", r.Addr, sym, wantRelocs[r.Addr])
				}
			}
		})
	}
}
