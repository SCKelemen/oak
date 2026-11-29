# targets-rv64-cross: target matrix, cross-compilation, RV64, freestanding

Snapshot `6152059b`. Every reproduction below was re-run with `$OAK_HEAD`
(`40d236d3`): **all reproduce at head; none is fixed** (`repro.sh` output is
byte-identical for both compilers: `$WORK/repro-snap.txt`, `$WORK/repro-head.txt`).
Head changes in my area are `f1f963e1` (outgoing stack arguments; it sets
`OutgoingArgs` in `nativegen/rv64.go` but its regression test covers ARM64 only)
and `40d236d3` (test-only). `target/`, `toolchain/`, `cbuild.go`, `run_cmd.go`,
`codegen/`, `.github/` and the documents I cite are unchanged between the
snapshot and head, so the findings marked "code read" hold at head too.

`$WORK` = `probes/targets-rv64-cross`.
Probe sources are in `$WORK/p/`, the reproduction script is `$WORK/repro.sh <oak> <tag>`.

## 1. Scope covered

**Read:** `target/` (all), `toolchain/` (all), `run_cmd.go`, `cbuild.go`, the build
path of `build_cmd.go`, `clock_targets_cli_test.go`, `docs/targets.md`, README
target section, `docs/RELEASING.md`, the production plan, `docs/spec/90-backend.md`
§2–§3, `92-ffi.md` §2.4, the freestanding and atomics paragraphs of
`94-assembler.md` §9, the openings of the seven `94-rv64-*.md` chapters and of
`69-riscv-memory-refinement.md`, both target notes; `codegen/dispatch.go`,
`codegen/codegen.go` (prelude, host boundary, clocks, pages, asserts, type-name
mapping), `asm/executable.go`, `compiler/compilation.go` (`WithTarget`,
`EmitExecutable`), `compiler/verdict_cache.go`; tests `e2e_cross_test.go`,
`e2e_mcu_test.go`, `e2e_rvv_test.go`, `e2e_native_exec_test.go`,
`testrunner/emulator_test.go`; `ci.yml` (test and cross jobs),
`arm64-hosts.yml`, `release.yml`, the header of `formal-sail.yml`, the cross
suites of `required_backend_tests.py`, `spec/lean/Oak/Target.lean` (by grep).

**Ran (darwin/arm64 host, zig 0.16.0; CI pins zig 0.15.1):**

- Three programs (hello; a hosted program using `host`, `time`, `timenative`,
  `entropynative`, `pagesnative`, `process`, `processnative`, `hash`; a portable
  one using `std`, `hash`, `sort`, `float`, `host`) built for all 12 targets.
- Executed: darwin/arm64 directly; darwin/amd64 under Rosetta 2; linux/arm64
  natively and linux/amd64, linux/riscv64 through binfmt user-mode emulation,
  all inside the already-running Docker Desktop VM (existing local image
  `redis:7.4-alpine`, `--rm --network none`, read-only mount of my scratch
  directory; nothing pulled or installed); wasip1 under Deno's `node:wasi`;
  freestanding riscv64, riscv32 and arm (Cortex-M4 on `mps2-an386`, M3 and
  M0 code on `mps2-an385`) under `qemu-system-*` with my own 10-line startup
  and linker script; `--link oak` and `--link oak-image` outputs.
- The 82-program lane corpus (`golden/*_0_source.oak`, `examples/*.oak`,
  syntax programs with `main`) through the C lane and `--link oak` for
  linux/arm64 and linux/riscv64, then `--verified` for both; all binaries run.
- Toolchain fallback with restricted `PATH`: none, clang only (Homebrew LLVM
  23.1.1), GNU only (`riscv64-elf-gcc` 16.2.0).
- Data-model probes (machine-sized integers, `u128`, atomics, signedness).
- `GOOS=windows GOARCH=amd64 go build` of the CLI (output in `$WORK`).

**Not done:** no Go test suites; no glibc cross toolchain and no clang+sysroot
hosted build; `freestanding/amd64` built but not executed; no RISC-V or MCU
hardware; `nativegen/rv64.go` and the Lean proofs not read line by line; file
I/O (`ionative`) not exercised on any target; Windows run-time behavior unknown.

**Environment notes for the coordinator.** (a) An untracked 0-byte
`$REPO/a.o` appeared at 2026-11-29 00:10:52. My only process alive then was an
`oak build --link oak` with an absolute `-o` under `$WORK` and cwd `$WORK`,
which runs no C compiler; several other reviewers were writing objects in that
same 15-second window. I did not create it as far as I can determine and did
not touch it; it was gone again when I finished (`git status` clean in both
worktrees). (b) The native verdict cache is `$TMPDIR/oak-verify-cache`
(19,874 entries), not under `OAKCACHE`, so all reviewers share it; cold/warm
build timings are not comparable across runs. (c) My Windows cross-build added
objects to the shared Go build cache.

## 2. What is solid

- **zig route.** With zig on `PATH` and no environment variable, hello and both
  stdlib programs build for every C target (11 of 12) in 0–5 s each. The same
  hosted program prints `clock ok / entropy ok / pages ok / args ok / sha256 ok`
  and exits 0 on darwin/arm64, darwin/amd64, linux/arm64, linux/amd64,
  linux/riscv64 and wasip1/wasm32.
- **Freestanding C objects run** on Cortex-M4/M3, RV32 and RV64 under QEMU
  (`portable ok`, `0000002a`), built by the real `oak build --target` CLI
  rather than the test's direct `EmitC` path. `--cpu cortex_m0|m3|m7|m33` build.
- **Lane agreement on the corpus (my run, not CI):** C lane 81/81 agree with
  the reference on linux/arm64 and on linux/riscv64; `--link oak` admits 53 of
  82 on linux/arm64 and 49 on linux/riscv64 and every admitted binary agrees;
  `--verified` admits 47 and 44.
- **Integer semantics are architecture-independent** for what I probed
  (`$WORK/p/dm/sign.oak`: `i8`/`u8` widening, high-bit text bytes, `i16→i64`,
  logical shift, truncating `/` and `%`): exit 63 on all six hosted targets and
  on Cortex-M3. Signed shifts are a type error, which removes the usual
  implementation-defined case. The emitted C (19.8k lines sampled) has no
  integer pointer-punning casts, no `memcpy` reinterpretation and no arithmetic
  on plain `char`.
- **Layouts are ratified per target** by emitted static assertions
  (`oak_layout_size_*`, `oak_layout_off_*`), and they hold on ILP32.
- **Registry and refusals fail closed** (`target.Parse`, `Describe`); unknown
  targets list the supported set and exit 2; a missing toolchain names what to
  install. `--link oak` builds five targets with an empty `PATH`.

## 3. Findings

### F1. `int`, `uint` and `uptr` (and `byte`, `rune`) are accepted by the checker and do not compile
**high · CONFIRMED · reproduces at head**

```oak
main: (): i32 {
  x: int = 5
  x == 5 ? 0 | 1
}
```
```
$ $OAK build -o $WORK/out/dm-mini-int $WORK/p/dm/mini-int.oak
program.c:484:5: error: use of undeclared identifier 'oak_int'
  484 |     oak_int x   = 5  ;
oak build: C compilation for darwin/arm64 failed (/usr/bin/cc): exit status 1
```
Same for `uint` (`oak_uint`), `uptr` (`oak_uptr`), `x: byte = byte(5)`
(`oak_byte`), `x: rune = rune(5)` (`oak_rune`), and in parameter position
(`twice: (x: int): int = x + x` → `unknown type name 'oak_int'`).
Cause: `codegen/codegen.go` `parseTypeExpression` (≈3995) knows only the
fixed-width names and falls through to `cTypeName` (3956), the fallback already
listed as open decision (b); the prelude has `typedef u8 byte; typedef u32 rune;`
but nothing for `int`/`uint`/`uptr`. No `.oak` file in the repository declares
a value of these types (`git grep -E ':\s*(int|uint|uptr)\b' -- '*.oak'`: 0).
The subsystems also disagree on widths: `typechecker/mono.go:290-299` and
`target/target.go:61-66` make `int`/`uint` 32-bit and `rune` `u32`, while
`repl/lean.go:1645-1649` maps `int → (.s 64)`, `uint → (.u 64)`,
`rune → (.s 32)` for `:lean` loop proofs (code read; proof impact SUSPECTED,
needs a built Lean tree to demonstrate). README documents `int`/`uint`/`uptr`
as the machine-sized types.
*Why 1.0:* the data model is what gets frozen, and its machine-sized types are
untested and inconsistent.

### F2. linux/riscv64: any program with a dispatched function fails in the C compiler
**high · CONFIRMED · reproduces at head**

```oak
package main
import("hash")
main: (): i32 {
  digest: [32]u8
  done: Bool = hash.sha256(text_literal("abc"), span(&digest))
  done && digest[0] == u8(186) ? 0 | 1
}
```
```
$ $OAK build --target linux/riscv64 -o $WORK/out/rvhash-rv64 $WORK/p/rvhash
program.c:567:7: error: call to undeclared function 'syscall'; ISO C99 and later do not support implicit function declarations
oak build: C compilation for linux/riscv64 failed (zig cc --target=riscv64-linux-musl): exit status 1
```
`codegen/dispatch.go:93-103` includes `<unistd.h>` and calls `syscall(258, …)`
under `-std=c99`, where musl and glibc hide `syscall` without `_GNU_SOURCE` or
`_DEFAULT_SOURCE`. A program that also imports `pagesnative` compiles only
because that import defines `_DEFAULT_SOURCE`. CI never compiles this branch:
the RVV and dispatch tests target `freestanding/riscv64`.

### F3. The clang and GNU fallback drivers do not produce the target the zig driver produces
**high · CONFIRMED · reproduces at head**

`PATH` holding only `clang`:
```
$ PATH=$WORK/path/clangonly $OAK build --target freestanding/arm -o x.o hello.oak
clang: error: unsupported argument 'cortex_m4' to option '-mcpu='
(freestanding/riscv64: 'generic_rv64+m'; freestanding/riscv32: 'generic_rv32+m')
```
`PATH` holding only `riscv64-elf-*`:
```
$ PATH=$WORK/path/gnuonly $OAK build --target freestanding/riscv64 -o gnu.o $WORK/p/portable
$ llvm-readelf -h gnu.o   →  Flags: 0x5, RVC, double-float ABI   (arch rv64imafdc)
zig, same command          →  Flags: 0x0                          (arch rv64im)
```
`toolchain.cpuFlag` (`toolchain/toolchain.go:153-164`) passes zig's CPU
spellings to clang verbatim and passes nothing to a GNU RISC-V compiler, so the
object's ISA and float ABI depend on what is on `PATH`; the GNU object uses F/D
and compressed instructions that an RV64IM core does not have, and cannot link
with Oak's soft-float companion object. Also: the GNU prefixes for
`freestanding/riscv32` (`riscv32-elf-gcc`, …) do not match the usual multilib
`riscv64-unknown-elf-gcc`; and ISA strings that `Target.CPUFeatures` accepts and
that native-lane diagnostics recommend ("an ISA string with v") are rejected by
zig (`--cpu rv64gcv` → `error: unknown CPU: 'rv64gcv'`). `Oak.Target`'s
`resolve_targets` theorem says a resolved driver targets the platform; that is
a fact about the Lean model only.

### F4. A freestanding object needs `memcpy`/`memset`; the spec says libgcc supplies them
**medium · CONFIRMED · reproduces at head**
```
$ llvm-nm -u portable-freestanding-riscv64   →  U memcpy  U memset  w oak_host_write
$ llvm-nm -u portable-freestanding-arm       →  U __aeabi_memclr4/8  U __aeabi_memcpy4/8  U __aeabi_uldivmod  w oak_host_write
$ riscv64-elf-gcc -mcmodel=medany -ffreestanding -nostdlib -nostartfiles -T link_rv.ld start_rv.c gnu.o -lgcc
ld: program.c:(.text+0xc862): undefined reference to `memcpy'
```
`90-backend.md` §2a: "the object needs no libc … `memset`, the builtins every C
compiler emits — which the final link supplies (compiler-rt from zig, libgcc
from a GNU toolchain)". Only zig's compiler-rt carries them.

### F5. Freestanding objects and host executables carry the whole flat `std`
**medium · CONFIRMED · reproduces at head**
The portable program (SHA-256 of 3 bytes, sort 8 integers, format one float)
is a 380,116-byte `.text`+`.rodata` object for Cortex-M: 599 global functions
in a single `.text` section and 243 KB of read-only data, mostly Unicode case,
normalization and grapheme tables. No
`-ffunction-sections`/`-fdata-sections` is passed (`cbuild.go:96`), so the
user's linker cannot discard anything. The same program is 38 KB as a WASI
module and 23 KB for darwin/amd64 (those linkers strip) but 455 KB for
darwin/arm64 and 423 KB of text for linux/arm64. Linux static executables also
keep musl's DWARF (hello: 1.3–1.7 MB, 21–28 KB of text); `--strip-debug` is
applied only for WASI.

### F6. The freestanding object defines a global C `main`
**low · CONFIRMED · reproduces at head**
`llvm-nm --defined-only hello-freestanding-arm` shows `T main` beside
`T oak_main`. Firmware with its own `main` gets a duplicate symbol; the spec
does not say which entry symbols the object exports.

### F7. `--link oak-image`: a trap hangs, and the image is QEMU-`virt` specific
**medium · CONFIRMED · reproduces at head**
```oak
main: (): i32 {
  x: u32 = u32(7)
  assert(x == u32(8))
  0
}
```
```
$ $OAK build --link oak-image --target freestanding/riscv64 -o trap trap.oak
$ gtimeout -s KILL 8 qemu-system-riscv64 -M virt -bios none -nographic -monitor none -kernel trap.elf; echo $?
137        (also 137 for freestanding/arm64 on -M virt with semihosting)
```
The stub installs no trap vector (`asm/executable.go:26-27`), so a failed
assertion is an endless fault loop with no output. Load address and stack are
fixed (0x80000000 or 0x40000000, +1 MiB), exit goes through the `sifive_test`
device or semihosting, and `ExecutableOptions.Base`/`StackTop` are not reachable
from the CLI (`compiler/compilation.go:875-900`); the help text says "for an
emulator or a bare board". `--link oak-image --target linux/arm64|riscv64` is
accepted and writes bytes identical to `--link oak` with `.elf` appended, while
Darwin refuses it.

### F8. ILP32 and MCU limits surface as raw C errors
**medium · CONFIRMED · reproduces at head**
- `u128` on `freestanding/arm` and `freestanding/riscv32`:
  `error: unknown type name 'u128'` (documented in `92-ffi.md` §2.4, but the
  checker accepts the program).
- `Atomic[u64]` fails on every 32-bit MCU, and `Atomic[u32]` and `Atomic[u64]`
  fail on the **default** freestanding RISC-V processors (`generic_rv64+m`,
  `generic_rv32+m` have no A extension):
  `error: 'oak_atomic_lock_free_u32' declared as an array with a negative size`.
  With `--cpu generic_rv64+m+a` they build. The behavior is specified; the
  message is not actionable, and the default RISC-V MCU profile has no atomics.

### F9. Registered targets without CI evidence
**medium · CONFIRMED (code and workflows read)**
- `darwin/amd64` and `freestanding/amd64`: no build or execution test anywhere
  (the only test mention is a `--link oak` refusal). `docs/targets.md` says
  "platform-dependent execution/cross-build tests".
- `freestanding/arm`: the fixture pins `cortex_m3`
  (`compiler/e2e_mcu_test.go:95`); the default `cortex_m4` is never executed.
- `linux/riscv64`: one `pick` program, the rings cross build, a six-program
  native corpus and one `oak test` run; the hosted dispatch path is uncompiled
  (F2). `tools/lanes` has no RV64 lane.
- `TestCrossRunUnderEmulator`, `TestCrossBuildLinuxTargets`,
  `TestE2ENativeExecutableLinuxUnderUserQEMU` and `TestE2EMicrocontroller…`
  skip when a tool is missing and are not in a required (no-skip) suite.
- Outside my scope, for context: 35 of the last 40 `ci.yml` push runs on
  `specification` were cancelled; the newest success is `3b205d17`
  (2026-11-28 20:27Z), where `Cross targets (zig)` and both memory-refinement
  jobs passed. Neither the snapshot nor head has a completed run.

### F10. Hosts are narrower than targets
**medium · CONFIRMED**
`release.yml:55` builds `oak` for darwin/arm64 and linux/arm64 only.
linux/amd64 is the host of all 13 `ci.yml` test shards (`runs-on:
ubuntu-latest`), so it is the most executed platform, yet has no binary. A
linux/amd64 user can install only with `go install github.com/SCKelemen/oak@…`
(public repository; `go 1.27.0`, `toolchain go1.27.1`). The CLI cross-compiles
for windows/amd64 (`rc=0`, 11 s) but there is no Windows target, driver logic
or test.

### F11. `oak run` and documentation inconsistencies
**low · CONFIRMED · reproduces at head**
- `oak run --target darwin/amd64` on Apple silicon: "no user-mode emulator
  exists for it", though the binary runs under Rosetta
  (`OAK_EMULATOR=/usr/bin/arch OAK_EMULATOR_ARGS=-x86_64` works).
- `oak run --target core/wasm32` suggests `OAK_EMULATOR`, which cannot work.
- A missing emulator exits 2 (usage); a missing C compiler exits 1.
- `oak help test` and `90-backend.md` §2a say a foreign target is "built, not
  run"; `testrunner/emulator_test.go` runs foreign tests under QEMU.

### F12. `section(...)` is passed verbatim and is invalid on Mach-O
**low · CONFIRMED · reproduces at head**
`compiler/testdata/syntax/declarations/section.check.oak` builds for Linux and
fails on the darwin/arm64 host: "mach-o section specifier requires a segment
and section separated by a comma".

### F13. Error-text and noise nits
**low · CONFIRMED**
The missing-toolchain message for a freestanding target asks for "a clang with
OAK_SYSROOT pointing at a freestanding/arm sysroot" (none is needed);
`--link oak --target freestanding/arm` says the bodies "stayed with the C
backend (the native backend's diagnostics name why)" when the reason is that
the target has no lane; every non-arm64 build of a `hash` user prints two
`asm: asm unit … is arm64 …` lines; a `timenative` import on a freestanding
target is reported by the C compiler's `#error` plus cascading errors (a test
pins the text).

### F14. RV64 native lane: close in admission, behind in everything else
**medium · CONFIRMED (my corpus run; code read)**
- Admission: 49 vs 53 (`--link oak`) and 44 vs 47 (`--verified`) of 82.
  ARM64-only: `arm64_intrinsics`, `stdlib_ring` (the release qualification
  program; "parameter cursor of type `[*]RingCursor`", "a local without an
  initializer"), `literals.exit2` (needs V), `strings_encoding`, `adt_match`
  (verified only).
- Code quality: `gcd` is 12 instructions and frameless on ARM64, 24
  instructions with a 96-byte frame and five saved registers on RV64; the
  ARM64 loop is bottom-tested, the RV64 one is not.
- No compressed encodings for lowered bodies: 0 of 56 instructions, `e_flags`
  0x4 for every `--cpu` I tried, although the hosted default is `rv64gc`.
- Atomics stay with C on RV64 (`94-assembler.md` §9); floats stay with C on the
  soft-float freestanding target.
- Cold verification is slow on some inputs: `examples/strings_encoding.oak`
  took 142 s for 20 bodies and then refused; `stdlib_strings` 37 s. (No ARM64
  comparison: its verdicts came from the shared cache.)
- CI executes RV64 only under emulation on x86-64 (`qemu-system-riscv64`,
  `qemu-riscv64-static`, the Sail C emulator), never on hardware.

### Outside my scope

- **Verdict cache location (security).** `compiler/verdict_cache.go:55-60`
  puts verdicts in `os.TempDir()/oak-verify-cache`; `storeVerdict` does
  `MkdirAll(dir, 0o700)` and `cachedVerdict` (201-231) accepts any well-formed
  file whose name is the key. On Linux that is `/tmp/oak-verify-cache`: a
  directory pre-created by another local user is used as is, and the key is a
  hash of public inputs. Code CONFIRMED; planting a `proven` verdict that a
  `--verified` build then trusts is SUSPECTED (confirm on a two-user Linux
  host). The cache also ignores `OAKCACHE`.
- **core/wasm32** refuses hello (`wasm: ring_check: type [*]RingCursor is
  outside the scalar and flattened-aggregate OptIR subset`) although the
  program imports only `host`.
- `text_literal` is undefined unless some package is imported.

## 3a. Support matrix from the code

Driver order (`toolchain.Resolve`): `OAK_CC` → host `cc` → `zig cc` → `clang`
(needs `OAK_SYSROOT` unless freestanding) → GNU prefix.

| Target | Routes | Hosted runtime | CI executes on | My run | Gaps |
| --- | --- | --- | --- | --- | --- |
| darwin/arm64 | C; native + C fallback; `--link oak` Mach-O; `--verified` | stdio, args/env, clocks, entropy, `mmap` | `macos-15` hardware (`arm64-hosts`, `checkpoint`, release qualify) | all pass | F5, F12 |
| linux/arm64 | same, static ELF | same | `ubuntu-24.04-arm` hardware; also `qemu-aarch64-static` on x86 | pass (native kernel); corpus 81/81, 53 Oak-linked | host build is glibc dynamic, cross build musl static |
| linux/amd64 | C only | same | `ubuntu-latest` hardware: every `ci.yml` shard | pass (emulated) | no `oak` binary; no native lane |
| linux/riscv64 | C; native RV64; `--link oak`; `--verified` | same | `qemu-riscv64-static` on x86 | pass (emulated); corpus 81/81, 49 Oak-linked | F2, F14 |
| darwin/amd64 | C only (zig) | same | **none** | pass under Rosetta | F9, F11 |
| freestanding/arm64 | C object; native; `--link oak` object; `oak-image` | weak hooks (`oak_host_write/read/entropy/pages_*`), `timehost`; no args/env | `qemu-system-aarch64` | image exits 42 | F4–F7 |
| freestanding/riscv64 | same | same; no atomics by default | `qemu-system-riscv64`, Sail emulator | object and image run | F3, F4–F8 |
| freestanding/arm | C object | hooks; no `u128`; no 64-bit atomics | `qemu-system-arm` M3, two programs | M4, M3, M0 run | F3, F5, F8, F9 |
| freestanding/riscv32 | C object | hooks; no `u128`; no atomics by default | `qemu-system-riscv32`, two programs | runs | F3, F8 |
| freestanding/amd64 | C object | hooks | **none** | built only | F9 |
| wasip1/wasm32 | C + wasi-libc | stdio, args/env, clocks, entropy, `posix_memalign` | Wasmtime (`wasm.yml`), `checkpoint` | pass under Deno | `oak run` needs Wasmtime |
| core/wasm32 | direct emitter | none | Node | hello refused | experimental |

**`docs/targets.md` and other documents versus the code**

1. Header says "Snapshot: 2026-10-06"; rows are dated 2026-11-28.
2. linux/arm64 "cross-build and QEMU coverage": it now runs on hardware.
3. amd64 row "platform-dependent execution/cross-build tests": true only of
   linux/amd64 as CI host.
4. No tier, no host column, no statement of which route is promised.
5. `90-backend.md` §2a: libgcc supplies `memset` (F4); "Not yet: running
   cross-built binaries under an emulator" (F11); `--cpu` names are zig's.
6. `target.go` `CPUFeatures` doc and README: ISA strings and `int`/`uint`/`uptr`
   (F1, F3).
7. `cbuild.go:38-40` says native asm mode is chosen "on AArch64 hosts"; the
   code keys on the target's lane.
8. `TestNativeClockOnEveryHostedTarget` builds two targets.

## 3b. Cross-compilation, hands on

- Out of the box with zig: all 11 C targets. Environment variables needed: none
  to build; `OAK_EMULATOR`/`OAK_EMULATOR_ARGS` to run foreign binaries on this
  host; `--cpu` for a non-default MCU.
- Freestanding output named without `.o` is rejected by zig at link time
  ("unrecognized file extension"); `oak build` adds `.o` only when `-o` is absent.
- Missing toolchain: clear, names zig, clang+sysroot and the GNU prefixes.

## 3c. Proposed tier policy

- **Tier 1:** the full test corpus executes on the target's own hardware or
  engine on every completed `specification` run and nightly; a gated test
  cannot pass by skipping; the lane matrix agrees; the known-failure list is
  empty at release; if the target is also a host, a checksummed `oak` binary is
  built and qualified; the toolchain route and its version are stated.
- **Tier 2:** CI cross-builds with a pinned toolchain and executes a named
  corpus under an emulator in a required suite; failures block merges; a
  release may ship with a listed exception; no binaries, no performance claim.
- **Tier 3:** registered and built at most; may break; no promise.

A tier applies to a (target, route) pair.

| Target | C route | Native / Oak-linked / verified |
| --- | --- | --- |
| darwin/arm64, linux/arm64 | 1 | 1 for `--native` with C fallback; admission set of `--verified` not promised |
| wasip1/wasm32 | 1 | none |
| linux/amd64 | **1**, plus a host binary | none (state it) |
| linux/riscv64 | 2 after F2 | experimental |
| freestanding/arm64, riscv64, arm, riscv32 | 2 (zig driver only until F3 is fixed) | experimental; `oak-image` experimental |
| darwin/amd64 | 3 (2 if a Rosetta smoke job on `macos-15` is added) | none |
| freestanding/amd64 | 3, or remove before 1.0 | none |
| core/wasm32 | experimental | n/a |
| Windows | not a target or supported host in 1.0; adding it later is compatible | |

## 4. Freeze risks

1. **Machine-sized integers and lengths.** `int`/`uint` are 32-bit on LP64;
   `len` and indices are `u32` on every target (`oak_view_u8 { const u8* base;
   u32 len; }`), which caps a span at 4 GiB − 1 elements and
   `pagesnative_map(bytes: u32)` at the same. On LP64 the span is 16 bytes with
   either length width. `STABILITY.md` has no entry for the data model.
   Decide and record it. Recommendation: remove `int`/`uint` from the 1.0
   surface (nothing can depend on them today, F1), keep `uptr`, and either
   widen lengths now or freeze `u32` explicitly with the limit documented.
2. **Byte order.** Every registered target is little-endian
   (`target/description.go:35`); the native lanes fuse little-endian byte packs.
   Nothing in the emitted C asserts it. State "1.x targets are little-endian"
   and emit a `__BYTE_ORDER__` static assertion.
3. **`--cpu`/`OAKCPU` vocabulary** is zig's (`cortex_m4`, `generic_rv64+m`).
   Freeze Oak-owned names and feature syntax, translated per driver.
4. **Target spellings.** `freestanding/arm` means Cortex-M Thumb only; a later
   32-bit A/R profile needs another name. `core` is an OS spelling for "no
   imports". Removing a registered target after 1.0 is a break: prune first.
5. **Freestanding link contract:** `oak_main`, `main`, `oak_cpu_init`, the
   `oak_host_*` and `oak_time_host_*` hooks, mangled `oak_<pkg>__<name>`
   symbols, and the `mem*` requirement. Publish it as "host boundary v1".
6. **Environment variable names** mix two conventions (`OAKOS`, `OAKARCH`,
   `OAKCPU`, `OAKOPT` against `OAK_CC`, `OAK_CFLAGS`, `OAK_SYSROOT`,
   `OAK_EMULATOR`).
7. **Defaults:** `-O1`, `-std=c99`, static musl for cross Linux builds but
   dynamic glibc for host Linux builds, default MCU processors without A or C.
8. **`--link oak-image`** semantics and name (F7), and `oak run` exit codes.

## 5. Gaps against a 1.0 user's expectations

| Gap | Compatible after 1.0? |
| --- | --- |
| `oak` binary for linux/amd64 hosts | yes, but cheap now |
| Windows target or host | yes |
| Buffers above 4 GiB | **no** if `u32` lengths freeze |
| Working `int`/`uint`/`uptr` | **no** (decide now) |
| `oak targets` listing tiers, routes and resolved driver | yes |
| MCU support beyond an object: section GC, image base, startup, trap report | yes |
| Oak diagnostics for `u128`/atomics/`timenative` on targets that lack them | yes |
| clang and GNU drivers that honor the target's ISA and ABI | yes, if 1.0 promises zig only |
| RV64 in the lane matrix; RV64 hardware | yes |
| `--static`/`--dynamic` choice | yes |

## 6. Debt and maintainability

- Processor naming is split across `target.DefaultCPU`, `target.CPUFeatures`
  and `toolchain.cpuFlag`, with three grammars.
- Three copies of RV64 instruction semantics (the Go verifier, `Oak.RiscV`
  in Lean with a drift test, the Sail export), and `Oak.Target` restates
  `target.go` with a `decide`-based sync test that needs a built Lean tree.
- MCU and RVV tests assemble their own harness through `EmitC`, not through
  `oak build`; skip-on-missing-tool tests outside required suites.
- `asm.EncodeFunction` keeps the empty string as an ARM64 alias.
- `f1f963e1` has no RV64 regression test.

## 6a. Verification direction: what a native replacement needs here

- **`Oak.Target` (Lean, 330 lines).** A finite domain (12 targets × driver
  facts). Replace it with an executable conformance matrix: for each target and
  driver kind, build and check `e_machine`, `e_flags`, the RISC-V arch
  attribute and the undefined-symbol set. It runs in seconds and would have
  caught F2–F4, which the model theorems cannot.
- **RV64 encoding and materialization proofs** are fixed-width bit-vector
  statements over instruction fields: decidable by Oak's own solver once the
  encoder tables are Oak data rather than Go, and once quantified 32–64-bit
  goals finish in interactive time (the unrestricted solver build is the
  blocker, open decision (e)).
- **Relaxation and layout proofs** are inductive over unbounded lists. Either
  give `oak prove` list induction with a termination measure, or validate each
  concrete layout per build (every displacement in range and decoding to its
  label), which is linear and matches the per-body validation already used.
- **Sail.** Write the admitted instruction subset once as executable Oak, derive
  the verifier's symbolic semantics and a reference emulator from it, and keep
  the Sail C emulator, QEMU and GNU `as` as nightly differential oracles rather
  than proof dependencies; without an external oracle the model certifies
  itself. The Lean export of the Sail model takes about half an hour to generate.
- **`Oak.RiscVMemory`.** A bounded weak-memory checker for the litmus set plus
  the RVWMO ordering relation in Oak.
- **Speed and trust.** Set a per-body cold verification budget and gate it per
  lane (142 s for 20 RV64 bodies today); make verdicts re-checkable
  certificates instead of trusted cache files.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| T1 | Decide and fix machine-sized integers | F1 | `TestE2EMachineSizedIntegers`: `int`, `uint`, `uptr`, `byte`, `rune` locals and parameters run on the host and compile for `freestanding/arm`, or the checker rejects them with an Oak code; `repl/lean.go` widths equal `FixedWidthName` | S | P0 | decision Q5 |
| T2 | Record the data model in `STABILITY.md` and assert it | Freeze 1–2 | Entry for `int`, `uptr`, length width, byte order, `u128`, atomics; emitted C fails on a big-endian compiler | S | P0 | T1 |
| T3 | Fix the linux/riscv64 feature probe | F2 | `TestCrossDispatchProbeLinuxRISCV64` builds and runs the F2 program under `qemu-riscv64-static` in the required cross suite | S | P0 | – |
| T4 | Tier policy, `oak targets`, regenerated `docs/targets.md` | Q2, §3a | `oak targets --json` lists tier, routes and driver per target; the doc table is generated from it and checked in CI | M | P0 | Q1–Q4 |
| T5 | linux/amd64 `oak` release binary | F10 | `release.yml` builds and qualifies it on `ubuntu-latest` (C mode exits 42) | S | P0 | – |
| T6 | Oak-owned processor names and per-driver translation | F3 | Conformance test: for each target × {zig, clang, GNU} present, the object's `e_flags` and arch attribute equal the target profile; `--cpu rv64gcv` works or is refused by Oak | M | P0 for names, P1 for the matrix | Q7, Q8 |
| T7 | Freestanding link contract | F4, F6, Freeze 5 | Spec lists every symbol; a GNU `-nostdlib -lgcc` link of the portable object succeeds or the spec names `mem*` as required | S | P0 | Q10 |
| T8 | Section-per-function output and dead stripping | F5 | Portable program for Cortex-M links below 40 KB with `--gc-sections`; darwin/arm64 hello below 20 KB | S | P1 | – |
| T9 | Prune or cover every registered target | F9 | `darwin/amd64` Rosetta smoke job; `freestanding/amd64` removed or built in CI; M4, M0 and M33 fixtures; all cross tests in a no-skip suite | M | P0 for the prune decision, P1 for jobs | Q2, Q4 |
| T10 | `oak-image` trap reporting and scope | F7 | A failed assertion exits non-zero within 1 s under QEMU on both lanes; base and stack flags exist or the mode is renamed; Linux targets refuse it | S | P1 (name: P0) | – |
| T11 | Oak diagnostics for target limits | F8, F13 | `u128`, unavailable atomics and `timenative` on a target without them produce an `OAK-` code naming target, processor and remedy | M | P1 | #826 |
| T12 | `oak run` and help fixes | F11 | Rosetta path runs `darwin/amd64`; consistent exit code; `oak help test` and §2a match the emulator behavior | S | P1 | – |
| T13 | RV64 lane in `tools/lanes` and experimental label | F14 | `oak-link-rv64`, `verified-rv64` lanes run under `qemu-riscv64` in CI; README and help mark RV64 native experimental | M | P1 | T3 |
| T14 | Executable target conformance replacing `Oak.Target` | §6a | The matrix test of T6 is the only authority; the Lean file and its sync test are retired | M | P1 | T6 |
| T15 | Per-build layout validator and single RV64 semantics source | §6a | Relaxed layouts are validated on every build; verifier and emulator derive from one definition; Sail runs as a nightly differential | L | P1 | – |
| T16 | Verdict cache hardening | Outside scope | Cache under `OAKCACHE`; directory owner and mode checked; two-user test | S | P0 (owner to confirm) | – |
| T17 | Mach-O `section` mapping | F12 | `section.check.oak` builds on darwin/arm64 | S | P1 | – |
| T18 | Strip debug data from Linux static builds by default | F5 | linux hello below 100 KB; `--debug` keeps it | S | P2 | #828 |

## 8. Open questions for the maintainer

1. **linux/amd64 tier?** Recommend tier 1 for the C route plus a host binary;
   it already has more executed tests than any other target.
2. **darwin/amd64?** Recommend tier 3, or tier 2 with a Rosetta smoke job.
3. **Windows?** Recommend an explicit "not in 1.0"; it is additive later.
4. **`freestanding/amd64`?** Recommend removing it unless a CI build is added.
5. **`int`/`uint` and `u32` lengths?** Recommend dropping `int`/`uint` for 1.0
   and making the length decision explicitly; I lean to freezing `u32` with the
   limit documented, because widening touches every standard-library signature.
6. **RV64 native at 1.0?** Recommend experimental: no promise on admission,
   performance or flags; the C route is tier 2.
7. **Which cross toolchain is promised?** Recommend zig only, with a stated
   version range (0.15.1 in CI and 0.16.0 here both work); clang and GNU best
   effort until T6.
8. **Processor vocabulary?** Recommend Oak-owned names (`cortex-m4`) and a
   feature list, not zig's spellings.
9. **Linux libc:** host builds are dynamic glibc and cross builds static musl.
   Recommend documenting it and adding `--static`.
10. **Does the freestanding object export `main`?** Recommend `oak_main` only.
11. **Is the `oak_host_*` hook set frozen at 1.0?** Recommend yes, as listed in
    `90-backend.md` §2a plus the `mem*` requirement.
