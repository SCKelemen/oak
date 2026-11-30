package compiler

import (
	"os/exec"
	"testing"

	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// What the emitted C calls in the C library, on every Linux target
// (docs/spec/90-backend.md section 2a, docs/spec/93-simd.md section 6.1;
// review: targets-rv64-cross F2). The C is compiled under -std=c99 with no
// feature-test macro, where a C library's headers declare the ISO C
// functions and little else. The linux/riscv64 feature probe called
// `syscall` through <unistd.h>, which declares it under neither glibc nor
// musl there, so a program with a dispatched function did not compile for
// that target: "call to undeclared function 'syscall'". Nothing built it:
// the dispatch and vector tests target freestanding/riscv64.
//
// These tests build for the three Linux targets with the resolved cross
// compiler and run the result under the target's user-mode emulator where
// the host has one. A macOS host has none: there the programs are compiled
// and linked and not run. The cross-targets job has zig and
// qemu-user-static and runs them.

// crossDispatchProgram is the review's program: sha256 is a dispatched
// function, so the unit carries the probe.
const crossDispatchProgram = `package main
import("hash")
main: (): i32 {
  digest: [32]u8
  done: Bool = hash.sha256(text_literal("abc"), span(&digest))
  done && digest[0] == u8(186) ? 0 | 1
}
`

// crossClockDispatchProgram adds the native clocks, for which the unit
// defines _POSIX_C_SOURCE before its first header: the probe is declared
// whatever feature-test macro another part of the unit needs.
const crossClockDispatchProgram = `package main
import("hash")
import("time")
import("timenative")
main: (): i32 {
  store: [1]time.TimeSource
  source: [*]time.TimeSource = span(&store)
  timenative.timenative_source(source)
  digest: [32]u8
  done: Bool = hash.sha256(text_literal("abc"), span(&digest))
  done && digest[0] == u8(186) && time.time_now(source).nanos > i64(0) ? 0 | 1
}
`

// crossEveryLibraryCallProgram reaches every C library function the emitter
// itself calls for a hosted target: write and read, the argument vector and
// getenv, getentropy, clock_gettime, mmap and munmap, the probe's syscall
// or getauxval, the measured constant's getenv and strtoll, the assertion's
// fprintf and abort, the atomics header and the math library.
const crossEveryLibraryCallProgram = `package main
import("host")
import("hash")
import("time")
import("timenative")
import("pagesnative")
import("entropynative")
import("process")
import("processnative")
import("buffer")
import("streamnative")

KNOB: u32 (measured: 1, 8) = 4
flag: Atomic[u32]

main: (): i32 {
  text: [3]u8 = [3]u8{ u8(111), u8(107), u8(10) }
  wrote: Bool = host.host_write_all(host.host_stdout(), view(&text))
  ic: [1]buffer.Cursor
  input: [*]buffer.Cursor = span(&ic)
  buffer.reset(input)
  in_store: [8]u8
  got: i64 = streamnative.streamnative_fill(input, span(&in_store), streamnative.streamnative_stdin())
  rec: [1]process.Inputs
  inputs: [*]process.Inputs = span(&rec)
  inputs[0] = process.inputs_empty()
  store: [4096]u8
  args: Bool = processnative.processnative_args(inputs, span(&store))
  name: [4]u8 = [4]u8{ u8(72), u8(79), u8(77), u8(69) }
  present: Bool = processnative.processnative_env(inputs, span(&store), view(&name))
  okb: [1]Bool
  v: u64 = entropynative.entropynative_u64(span(&okb))
  clock: [1]time.TimeSource
  source: [*]time.TimeSource = span(&clock)
  timenative.timenative_source(source)
  ok: [1]Bool
  p: c.Ptr = pagesnative.pagesnative_map(u32(65536), span(&ok))
  unmapped: Bool = ok[0] && pagesnative.pagesnative_unmap(p, u32(65536))
  digest: [32]u8
  done: Bool = hash.sha256(text_literal("abc"), span(&digest))
  atomic_store_release(flag, u32(1))
  two: f64 = 2.0
  r: f64 = sqrt(two)
  assert_eq(KNOB, u32(4))
  wrote && got >= i64(0) && args && okb[0] && unmapped && done && digest[0] == u8(186) && atomic_load_acquire(flag) == u32(1) && r > 1.41 && time.time_now(source).nanos > i64(0) ? (present ? 0 | 0) | 1
}
`

// crossModule is a compilation of one program in a module of its own, which
// is what lets it import the library packages.
func crossModule(t *testing.T, source string) Compilation {
	t.Helper()
	return New().WithPackageDir(writeModule(t, map[string]string{
		"oak.mod":  "module example.com/cross_libc\noak 0.1.0\n",
		"main.oak": source,
	}))
}

// runCrossBuilt runs a cross-built executable under the target's user-mode
// emulator, where the host has one, and wants it to exit 0.
func runCrossBuilt(t *testing.T, tgt target.Target, bin string) {
	t.Helper()
	emulator, err := toolchain.ResolveEmulator(tgt, nil, nil)
	if err != nil {
		t.Logf("%s: compiled and linked, not run: %v", tgt, err)
		return
	}
	argv := []string{bin}
	if emulator != nil {
		argv = append(append([]string{emulator.Path}, emulator.Args...), bin)
	}
	if out, err := exec.Command(argv[0], argv[1:]...).CombinedOutput(); err != nil {
		t.Fatalf("%s: %v: %v\n%s", tgt, argv, err, out)
	}
}

// The review's program builds for linux/riscv64, and its probe runs: the
// kernel answers riscv_hwprobe, or refuses a call it does not have, and
// either way the digest is the body's or a realization's.
func TestCrossDispatchProbeLinuxRISCV64(t *testing.T) {
	tgt := target.Target{OS: target.OSLinux, Arch: target.ArchRiscv64}
	runCrossBuilt(t, tgt, crossLink(t, tgt, crossModule(t, crossDispatchProgram)))
}

// Every C library function the emitter calls is declared for every Linux
// target, alone and beside the feature-test macros other parts of the unit
// define.
func TestCrossEmitterLibraryCalls(t *testing.T) {
	programs := []struct{ name, source string }{
		{"dispatch", crossDispatchProgram},
		{"dispatch beside the clocks", crossClockDispatchProgram},
		{"every library call", crossEveryLibraryCallProgram},
	}
	for _, tgt := range []target.Target{
		{OS: target.OSLinux, Arch: target.ArchRiscv64},
		{OS: target.OSLinux, Arch: target.ArchArm64},
		{OS: target.OSLinux, Arch: target.ArchAmd64},
	} {
		for _, program := range programs {
			t.Run(tgt.String()+"/"+program.name, func(t *testing.T) {
				runCrossBuilt(t, tgt, crossLink(t, tgt, crossModule(t, program.source)))
			})
		}
	}
}
