package main

import (
	"debug/elf"
	"debug/macho"
	"encoding/binary"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// The acquire-load gate on the build path
// (docs/spec/69-aarch64-memory-refinement.md §2, §3a): Oak's acquire and
// seq-cst loads are LDAR on AArch64, and LDAPR — the RCpc acquire load a C
// compiler chooses for a C11 acquire load on any processor with FEAT_LRCPC,
// which is the default processor of a darwin/arm64 build — is not admitted
// (Oak.AArch64Memory.ldapr_does_not_satisfy_oak_acquire).
//
// The assembly gate of package codegen compiles the emitted C itself. This
// test runs `oak build` as a user does — the host's default build at every
// optimization level, the native lane, and the freestanding target for
// processors with FEAT_LRCPC — and reads the instruction words of what was
// built. It needs no disassembler: the two RCpc load classes are fixed
// encodings.
const acquireGateProgram = `package main

import("atomic")
import("rings")
import("sync")

Cell: type = struct { flag: Atomic[u32], wide: Atomic[u64] }

pub load_acquire: (c: [*]Cell): u32 { atomic_load_acquire(c[0].flag) }
pub load_acquire_wide: (c: [*]Cell): u64 { atomic_load_acquire(c[0].wide) }
pub load_acquire_qualified: (c: [*]Cell): u32 { atomic.load_acquire(c[0].flag) }
pub load_seq_cst: (c: [*]Cell): u32 { atomic_load_seq_cst(c[0].flag) }
pub load_relaxed: (c: [*]Cell): u32 { atomic_load_relaxed(c[0].flag) }
pub publish: (c: [*]Cell, v: u32): () { atomic_store_release(c[0].flag, v) }

main: (): i32 {
  cells: [1]Cell
  c: [*]Cell = span(&cells)
  publish(c, u32(7))
  state: [1]rings.SpscCursor
  data: [4]u32
  cursor: [*]rings.SpscCursor = span(&state)
  storage: [*]u32 = span(&data)
  assert(rings.spsc_push[u32](cursor, storage, u32(5)))
  assert(rings.spsc_count(cursor) == u32(1))
  got: u32 = option_or[u32](rings.spsc_pop[u32](cursor, storage), u32(0))
  ms: [1]sync.Mutex
  m: [*]sync.Mutex = span(&ms)
  assert(!sync.mutex_is_locked(m))
  os: [1]sync.Once
  o: [*]sync.Once = span(&os)
  done: u32 = sync.once_is_done(o) ? u32(1) | u32(0)
  total: u32 = load_acquire(c) + load_acquire_qualified(c) + load_seq_cst(c) + load_relaxed(c) + u32_trunc_u64(load_acquire_wide(c)) + got + done
  i32_bits_u32(total)
}
`

// aarch64OrderedLoads counts the ordered-load instruction words of an
// AArch64 text section.
//
// LDAR/LDARB/LDARH: size 001000 1 1 0 11111 1 11111 Rn Rt.
// LDAPR/LDAPRB/LDAPRH (FEAT_LRCPC): size 111000 1 0 1 11111 1 100 00 Rn Rt.
// LDAPUR and its sign-extending forms (FEAT_LRCPC2): size 011001 opc 0
// imm9 00 Rn Rt with opc != 00 (opc 00 is the store STLUR).
// Arm Architecture Reference Manual for A-profile, C6.2 (LDAR, LDAPR,
// LDAPUR): https://developer.arm.com/documentation/ddi0487/latest
type aarch64OrderedLoads struct {
	ldar, ldapr, ldapur int
}

func scanAArch64OrderedLoads(text []byte) aarch64OrderedLoads {
	var found aarch64OrderedLoads
	for at := 0; at+4 <= len(text); at += 4 {
		word := binary.LittleEndian.Uint32(text[at:])
		switch {
		case word&0x3ffffc00 == 0x08dffc00:
			found.ldar++
		case word&0x3ffffc00 == 0x38bfc000:
			found.ldapr++
		case word&0x3f200c00 == 0x19000000 && word&0x00c00000 != 0:
			found.ldapur++
		}
	}
	return found
}

func TestScanAArch64OrderedLoads(t *testing.T) {
	words := []uint32{
		0x88dffd00, // ldar w0, [x8]
		0xc8dffd00, // ldar x0, [x8]
		0xb8bfc100, // ldapr w0, [x8]
		0xf8bfc100, // ldapr x0, [x8]
		0x38bfc100, // ldaprb w0, [x8]
		0x99404100, // ldapur w0, [x8, #4]
		0xd9408100, // ldapur x0, [x8, #8]
		0x99004100, // stlur w0, [x8, #4]: a store, not counted
		0x889ffd00, // stlr w0, [x8]: not counted
		0xb9400100, // ldr w0, [x8]: not counted
	}
	text := make([]byte, 4*len(words))
	for i, word := range words {
		binary.LittleEndian.PutUint32(text[4*i:], word)
	}
	if got, want := scanAArch64OrderedLoads(text), (aarch64OrderedLoads{ldar: 2, ldapr: 3, ldapur: 2}); got != want {
		t.Fatalf("scan = %+v, want %+v", got, want)
	}
}

// aarch64Text reads the executable sections of a Mach-O or ELF AArch64
// image or object.
func aarch64Text(path string) ([]byte, error) {
	if file, err := macho.Open(path); err == nil {
		defer file.Close()
		if file.Cpu != macho.CpuArm64 {
			return nil, fmt.Errorf("%s: Mach-O for %v, not arm64", path, file.Cpu)
		}
		var text []byte
		for _, section := range file.Sections {
			// S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS
			if section.Flags&0x80000400 == 0 {
				continue
			}
			data, err := section.Data()
			if err != nil {
				return nil, err
			}
			text = append(text, data...)
		}
		return text, nil
	}
	file, err := elf.Open(path)
	if err != nil {
		return nil, fmt.Errorf("%s is neither Mach-O nor ELF: %v", path, err)
	}
	defer file.Close()
	if file.Machine != elf.EM_AARCH64 {
		return nil, fmt.Errorf("%s: ELF for %v, not AArch64", path, file.Machine)
	}
	var text []byte
	for _, section := range file.Sections {
		if section.Type != elf.SHT_PROGBITS || section.Flags&elf.SHF_EXECINSTR == 0 {
			continue
		}
		data, err := section.Data()
		if err != nil {
			return nil, err
		}
		text = append(text, data...)
	}
	return text, nil
}

func TestBuildAArch64AcquireLoadsAreLDAR(t *testing.T) {
	required := os.Getenv("OAK_REQUIRE_AARCH64_CLANG") == "1"
	module := t.TempDir()
	for name, content := range map[string]string{
		"oak.mod":  "module example.com/acquire_gate\noak 0.1.0\n",
		"main.oak": acquireGateProgram,
	} {
		if err := os.WriteFile(filepath.Join(module, name), []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	type build struct {
		name string
		args []string
	}
	var builds []build
	if runtime.GOARCH == "arm64" {
		// The host's default build: no --cpu, so the C compiler's default
		// processor (apple-m1 on darwin/arm64, which has FEAT_LRCPC).
		builds = append(builds,
			build{"host default", nil},
			build{"host --opt 0", []string{"--opt", "0"}},
			build{"host --opt 2", []string{"--opt", "2"}},
			build{"host --opt 3", []string{"--opt", "3"}},
			build{"host --native", []string{"--native"}},
		)
	}
	for _, cpu := range []string{"", "apple_m1", "cortex_a76", "neoverse_n1"} {
		args := []string{"--target", "freestanding/arm64"}
		name := "freestanding/arm64"
		if cpu != "" {
			args = append(args, "--cpu", cpu)
			name += " --cpu " + cpu
		}
		builds = append(builds, build{name, args}, build{name + " --opt 2", append(append([]string{}, args...), "--opt", "2")})
	}
	defer func() { cOptLevel = defaultOptLevel() }()
	checked := 0
	for _, b := range builds {
		out := filepath.Join(t.TempDir(), "acquire_gate")
		args := append(append([]string{"build"}, b.args...), "-o", out, module)
		code, log := oak(t, args...)
		if code != 0 && strings.Contains(log, "unsupported argument") {
			// `--cpu` reaches the driver as written: zig spells processors
			// with underscores (`apple_m1`), clang with hyphens
			// (`apple-m1`).
			for i, arg := range args {
				if i > 0 && args[i-1] == "--cpu" {
					args[i] = strings.ReplaceAll(arg, "_", "-")
				}
			}
			code, log = oak(t, args...)
		}
		if code != 0 {
			if !required && strings.Contains(log, "no C compiler") {
				t.Logf("%s: skipped, no C compiler for the target:\n%s", b.name, log)
				continue
			}
			t.Fatalf("%s: oak %s: exit %d\n%s", b.name, strings.Join(args, " "), code, log)
		}
		text, err := aarch64Text(out)
		if err != nil {
			t.Fatalf("%s: %v", b.name, err)
		}
		found := scanAArch64OrderedLoads(text)
		if found.ldapr != 0 || found.ldapur != 0 {
			t.Errorf("%s: the build contains %d LDAPR and %d LDAPUR instructions; chapter 69 §2 admits only LDAR for an Oak acquire or seq-cst load", b.name, found.ldapr, found.ldapur)
		}
		if found.ldar == 0 {
			t.Errorf("%s: the build contains no LDAR, so the scan did not see the acquire loads it is meant to check", b.name)
		}
		checked++
	}
	if checked == 0 {
		t.Skip("no AArch64 build was possible on this host")
	}
}
