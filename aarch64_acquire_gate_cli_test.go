package main

import (
	"debug/elf"
	"debug/macho"
	"encoding/binary"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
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
//
// The loads must survive the optimizer for a reason that does not depend on
// what it chooses to inline or strip. An executable is dead-stripped at
// link, and atomics on storage that never leaves `main` can be folded away
// whole; a program that only called its own functions on its own locals
// was reduced to a `main` with no ordered load at all. So the cells here
// are really shared: a C driver in a separately compiled object
// (acquireGateDriver, linked through the manifest's `link` line) owns the
// storage, hands it to the exported Oak functions as spans, and runs them
// on two threads — an SPSC transfer, a counter under a `sync` mutex, a
// once, and each load order on a plain cell. The driver's references keep
// every exported function as an external symbol, and neither compiler sees
// both sides, so every load is of memory the optimizer must assume another
// thread writes. `main` also calls the same functions on its own storage,
// which is what the native lane lowers.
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
// Only the driver calls this one: main does not reach it, so under --native
// it is a body the C backend keeps beside the ones Oak's emitter lowers.
pub load_acquire_unreached: (c: [*]Cell): u32 { atomic_load_acquire(c[0].flag) }
pub publish: (c: [*]Cell, v: u32): () {
  atomic_store_release(c[0].flag, v)
  atomic_store_release(c[0].wide, u64(v))
}

pub spsc_produce: (cursor: [*]rings.SpscCursor, storage: [*]u32, n: u32): u32 {
  i: u32 = 0
  spins: u32 = 0
  while i < n {
    rings.spsc_push[u32](cursor, storage, i + u32(1)) ? { i = i + 1 } | { spins = spins + 1 }
  }
  spins
}

pub spsc_consume: (cursor: [*]rings.SpscCursor, storage: [*]u32, n: u32): u64 {
  taken: u32 = 0
  sum: u64 = 0
  while taken < n {
    v: u32 = option_or[u32](rings.spsc_pop[u32](cursor, storage), u32(0))
    v == u32(0) ? { sum = sum } | { sum = sum + u64(v)
      taken = taken + 1 }
  }
  sum
}

pub spsc_count: (cursor: [*]rings.SpscCursor): u32 { rings.spsc_count(cursor) }

pub locked_add: (m: [*]sync.Mutex, total: [*]u64, n: u32): u32 {
  i: u32 = 0
  spins: u32 = 0
  while i < n {
    sync.mutex_try_lock(m) ? {
      total[0] = total[0] + u64(1)
      woke: Bool = sync.mutex_unlock(m)
      i = i + 1
    } | { spins = spins + 1 }
  }
  spins
}

pub once_done: (o: [*]sync.Once): u32 { sync.once_is_done(o) ? u32(1) | u32(0) }

gate_run: (): c.Int = c.extern("oak_acquire_gate_run")

main: (): i32 {
  cells: [1]Cell
  c: [*]Cell = span(&cells)
  publish(c, u32(7))
  state: [1]rings.SpscCursor
  data: [4]u32
  cursor: [*]rings.SpscCursor = span(&state)
  storage: [*]u32 = span(&data)
  spins: u32 = spsc_produce(cursor, storage, u32(3))
  assert(spsc_count(cursor) == u32(3))
  got: u64 = spsc_consume(cursor, storage, u32(3))
  ms: [1]sync.Mutex
  m: [*]sync.Mutex = span(&ms)
  totals: [1]u64
  waited: u32 = locked_add(m, span(&totals), u32(2))
  os: [1]sync.Once
  o: [*]sync.Once = span(&os)
  local: u32 = load_acquire(c) + load_acquire_qualified(c) + load_seq_cst(c) + load_relaxed(c) + u32_trunc_u64(load_acquire_wide(c)) + u32_trunc_u64(got) + u32_trunc_u64(totals[0]) + once_done(o) + spins + waited
  // 7 * 5 + 6 + 2 = 43 from the local storage; the driver answers 42 when
  // every shared result is the expected one.
  local == u32(43) ? i32(gate_run()) | i32(1)
}
`

// acquireGateDriver is the other side of the gate program: compiled by the
// host C compiler into its own object, it owns the shared storage and
// calls the Oak functions through spans (a base pointer and a u32 length,
// the layout the C backend gives every span). It knows no Oak record: the
// storage is zeroed bytes of the documented sizes and alignments
// (stdlib/rings.oak, stdlib/sync.oak), which is each record's initial
// state.
const acquireGateDriver = `#include <pthread.h>
#include <stdint.h>
typedef struct { void *base; uint32_t len; } span;
uint32_t oak_load_acquire(span);
uint64_t oak_load_acquire_wide(span);
uint32_t oak_load_acquire_qualified(span);
uint32_t oak_load_seq_cst(span);
uint32_t oak_load_relaxed(span);
uint32_t oak_load_acquire_unreached(span);
void oak_publish(span, uint32_t);
uint32_t oak_spsc_produce(span, span, uint32_t);
uint64_t oak_spsc_consume(span, span, uint32_t);
uint32_t oak_spsc_count(span);
uint32_t oak_locked_add(span, span, uint32_t);
uint32_t oak_once_done(span);
#define N 20000u
static _Alignas(128) unsigned char cursor[256];
static uint32_t slots[64];
static _Alignas(16) unsigned char cell[16];
static _Alignas(16) unsigned char mutex[16];
static _Alignas(16) unsigned char once[16];
static uint64_t total[1];
#define RING (span){ cursor, 1 }, (span){ slots, 64 }
static void *producer(void *unused) {
  (void)unused;
  oak_spsc_produce(RING, N);
  oak_locked_add((span){ mutex, 1 }, (span){ total, 1 }, N);
  oak_publish((span){ cell, 1 }, 9);
  return 0;
}
int oak_acquire_gate_run(void) {
  pthread_t thread;
  span c = { cell, 1 };
  if (oak_load_acquire(c) != 0 || oak_load_seq_cst(c) != 0 || oak_once_done((span){ once, 1 }) != 0) return 2;
  if (pthread_create(&thread, 0, producer, 0) != 0) return 3;
  uint64_t sum = oak_spsc_consume(RING, N);
  oak_locked_add((span){ mutex, 1 }, (span){ total, 1 }, N);
  pthread_join(thread, 0);
  if (sum != (uint64_t)N * (N + 1) / 2) return 4;
  if (total[0] != 2 * (uint64_t)N) return 5;
  if (oak_spsc_count((span){ cursor, 1 }) != 0) return 6;
  if (oak_load_acquire(c) != 9 || oak_load_acquire_qualified(c) != 9 || oak_load_seq_cst(c) != 9 || oak_load_relaxed(c) != 9 || oak_load_acquire_wide(c) != 9 || oak_load_acquire_unreached(c) != 9) return 7;
  return 42;
}
`

// What the program's ordered loads are, by source: the functions that must
// each contain LDAR at every optimization level because the load is in
// their own body, and the fewest LDAR instructions any complete build
// holds — those five, the acquire of the opposite index in spsc_push and
// in spsc_pop, the two acquires of spsc_count, and the acquire of
// once_is_done. Inlining copies loads and never removes one, so the count
// is a floor at every level.
var acquireGateDirectLoads = []string{"oak_load_acquire", "oak_load_acquire_wide", "oak_load_acquire_qualified", "oak_load_seq_cst", "oak_load_acquire_unreached"}

// acquireGateExported are the entry points the driver calls: each must be
// present as a symbol in an executable.
var acquireGateExported = append([]string{"oak_load_relaxed", "oak_publish", "oak_spsc_produce", "oak_spsc_consume", "oak_spsc_count", "oak_locked_add", "oak_once_done"}, acquireGateDirectLoads...)

const acquireGateMinimumLDAR = 10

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

// aarch64Image is the executable code of a Mach-O or ELF AArch64 image or
// object: every executable section's bytes, and each function symbol's own
// bytes under its C name (no Mach-O underscore).
type aarch64Image struct {
	text      []byte
	functions map[string][]byte
}

func readAArch64Image(path string) (aarch64Image, error) {
	image := aarch64Image{functions: map[string][]byte{}}
	if file, err := macho.Open(path); err == nil {
		defer file.Close()
		if file.Cpu != macho.CpuArm64 {
			return image, fmt.Errorf("%s: Mach-O for %v, not arm64", path, file.Cpu)
		}
		type placed struct {
			name string
			addr uint64
		}
		bySection := map[int][]placed{}
		if file.Symtab != nil {
			for _, symbol := range file.Symtab.Syms {
				// N_STAB entries (type & 0xe0) are debug records, not symbols.
				if symbol.Sect == 0 || symbol.Type&0xe0 != 0 {
					continue
				}
				bySection[int(symbol.Sect)] = append(bySection[int(symbol.Sect)], placed{strings.TrimPrefix(symbol.Name, "_"), symbol.Value})
			}
		}
		for index, section := range file.Sections {
			// S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS
			if section.Flags&0x80000400 == 0 {
				continue
			}
			data, err := section.Data()
			if err != nil {
				return image, err
			}
			image.text = append(image.text, data...)
			symbols := bySection[index+1]
			sort.Slice(symbols, func(i, j int) bool { return symbols[i].addr < symbols[j].addr })
			for i, symbol := range symbols {
				end := section.Addr + uint64(len(data))
				for _, next := range symbols[i+1:] {
					if next.addr > symbol.addr {
						end = next.addr
						break
					}
				}
				if symbol.addr < section.Addr || end > section.Addr+uint64(len(data)) {
					continue
				}
				image.functions[symbol.name] = data[symbol.addr-section.Addr : end-section.Addr]
			}
		}
		return image, nil
	}
	file, err := elf.Open(path)
	if err != nil {
		return image, fmt.Errorf("%s is neither Mach-O nor ELF: %v", path, err)
	}
	defer file.Close()
	if file.Machine != elf.EM_AARCH64 {
		return image, fmt.Errorf("%s: ELF for %v, not AArch64", path, file.Machine)
	}
	sections := map[int][]byte{}
	for index, section := range file.Sections {
		if section.Type != elf.SHT_PROGBITS || section.Flags&elf.SHF_EXECINSTR == 0 {
			continue
		}
		data, err := section.Data()
		if err != nil {
			return image, err
		}
		sections[index] = data
		image.text = append(image.text, data...)
	}
	symbols, _ := file.Symbols()
	for _, symbol := range symbols {
		data, executable := sections[int(symbol.Section)]
		if !executable || elf.ST_TYPE(symbol.Info) != elf.STT_FUNC || symbol.Size == 0 {
			continue
		}
		start := symbol.Value
		if file.Type != elf.ET_REL {
			start -= file.Sections[symbol.Section].Addr
		}
		if start+symbol.Size <= uint64(len(data)) {
			image.functions[symbol.Name] = data[start : start+symbol.Size]
		}
	}
	return image, nil
}

func TestBuildAArch64AcquireLoadsAreLDAR(t *testing.T) {
	required := os.Getenv("OAK_REQUIRE_AARCH64_CLANG") == "1"
	// The freestanding rows build a relocatable object: nothing is linked,
	// so the manifest names no native input and the driver stays an
	// undefined symbol. The host rows link the driver and run the result.
	bare := writeTree(t, map[string]string{
		"oak.mod":  "module example.com/acquire_gate\noak 0.1.0\n",
		"main.oak": acquireGateProgram,
	})
	type build struct {
		name     string
		module   string
		args     []string
		linked   bool // an executable: symbols for every exported function, and it runs
		symbols  bool // the exported functions keep their own symbols and bodies
		minimum  int
		expected int // the exit status of a linked build
	}
	var builds []build
	if runtime.GOARCH == "arm64" {
		cc, err := exec.LookPath("cc")
		if err != nil {
			if required {
				t.Fatal("the host rows need a C compiler for the driver object")
			}
			t.Log("host rows skipped: no C compiler for the driver object")
		} else {
			hosted := writeTree(t, map[string]string{
				"oak.mod":         "module example.com/acquire_gate\noak 0.1.0\nlink native/driver.o\n",
				"main.oak":        acquireGateProgram,
				"native/driver.c": acquireGateDriver,
			})
			driver := filepath.Join(hosted, "native", "driver")
			if out, err := exec.Command(cc, "-std=c11", "-O2", "-c", "-o", driver+".o", driver+".c").CombinedOutput(); err != nil {
				t.Fatalf("cc -c driver.c: %v\n%s", err, out)
			}
			// The host's default build: no --cpu, so the C compiler's default
			// processor (apple-m1 on darwin/arm64, which has FEAT_LRCPC).
			for _, row := range []struct {
				name string
				args []string
			}{
				{"host default", nil},
				{"host --opt 0", []string{"--opt", "0"}},
				{"host --opt 2", []string{"--opt", "2"}},
				{"host --opt 3", []string{"--opt", "3"}},
				{"host --native", []string{"--native"}},
			} {
				builds = append(builds, build{name: row.name, module: hosted, args: row.args, linked: true, symbols: true, minimum: acquireGateMinimumLDAR, expected: 42})
			}
		}
	}
	for _, cpu := range []string{"", "apple_m1", "cortex_a76", "neoverse_n1"} {
		args := []string{"--target", "freestanding/arm64"}
		name := "freestanding/arm64"
		if cpu != "" {
			args = append(args, "--cpu", cpu)
			name += " --cpu " + cpu
		}
		builds = append(builds,
			build{name: name, module: bare, args: args, symbols: true, minimum: acquireGateMinimumLDAR},
			build{name: name + " --opt 2", module: bare, args: append(append([]string{}, args...), "--opt", "2"), symbols: true, minimum: acquireGateMinimumLDAR})
	}
	defer func() { cOptLevel = defaultOptLevel() }()
	checked := 0
	for _, b := range builds {
		out := filepath.Join(t.TempDir(), "acquire_gate")
		args := append(append([]string{"build"}, b.args...), "-o", out, b.module)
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
		image, err := readAArch64Image(out)
		if err != nil {
			t.Fatalf("%s: %v", b.name, err)
		}
		found := scanAArch64OrderedLoads(image.text)
		t.Logf("%s: %d LDAR, %d LDAPR, %d LDAPUR; %d function symbols", b.name, found.ldar, found.ldapr, found.ldapur, len(image.functions))
		if found.ldapr != 0 || found.ldapur != 0 {
			t.Errorf("%s: the build contains %d LDAPR and %d LDAPUR instructions; chapter 69 §2 admits only LDAR for an Oak acquire or seq-cst load", b.name, found.ldapr, found.ldapur)
		}
		// The floor counts acquire and seq-cst loads in either admitted or
		// unadmitted form, so a build with the old mapping fails for its
		// LDAPR above and not for looking folded.
		if ordered := found.ldar + found.ldapr + found.ldapur; ordered < b.minimum {
			t.Errorf("%s: the build contains %d ordered loads, and the program's source has at least %d: the optimizer folded or stripped the loads this gate is meant to check", b.name, ordered, b.minimum)
		}
		if b.symbols {
			for _, name := range acquireGateExported {
				if _, present := image.functions[name]; !present {
					t.Errorf("%s: the exported function %s is not in the build", b.name, name)
				}
			}
			for _, name := range acquireGateDirectLoads {
				body, present := image.functions[name]
				if !present {
					continue
				}
				own := scanAArch64OrderedLoads(body)
				if own.ldar != 1 || own.ldapr != 0 || own.ldapur != 0 {
					t.Errorf("%s: %s holds %d LDAR, %d LDAPR, %d LDAPUR; its one load must be one LDAR", b.name, name, own.ldar, own.ldapr, own.ldapur)
				}
			}
			if body, present := image.functions["oak_load_relaxed"]; present {
				if own := scanAArch64OrderedLoads(body); own != (aarch64OrderedLoads{}) {
					t.Errorf("%s: the relaxed load holds an ordered load: %+v", b.name, own)
				}
			}
		}
		if b.linked {
			// The two-thread run: the transfer, the locked counter and the
			// published cell all arrive.
			if status := exitCode(t, exec.Command(out).Run()); status != b.expected {
				t.Errorf("%s: the program exited %d, want %d", b.name, status, b.expected)
			}
		}
		checked++
	}
	if checked == 0 {
		t.Skip("no AArch64 build was possible on this host")
	}
}
