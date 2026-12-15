# Executable Lowering and Backends

Oak's semantics are not defined by C, but the C backend is an important executable projection and cost-model oracle.

## 1. Backend-independent semantics

The typed/Semantic IR defines program meaning before a backend chooses concrete machine representation.

A backend must preserve:

- value semantics;
- control-flow semantics;
- ownership/effect constraints;
- integer behavior;
- ADT constructor distinctions;
- pattern-match selection;
- required layout/ABI constraints;
- safe bounds and pointer rules.

A backend may optimize representation only when those observations remain equivalent.

## 2. C as bootstrap/reference backend

Generated C should be intentionally straightforward and debuggable.

For systems code, a competent C programmer should recognize the expected machine shape:

```text
semantic record constraint -> erased after specialization; no runtime object required
natural struct             -> C struct / ordered fields
closed ADT                 -> tag + payload or proved equivalent compact representation
match                      -> switch/if branches
specialized fn             -> direct C function / inlineable code
view/span                  -> pointer + length representation
raw pointer                -> C pointer
fixed array                -> fixed storage
arena/slab                 -> explicit allocator calls/storage
```

C is not Oak's semantic definition and should not prevent future native/LLVM/etc. backends.

## 2a. Targets and cross builds

The C/native target set below now has an experimental sibling, `core/wasm32`.
It emits Wasm bytes directly, not C or ELF/Mach-O, and is specified separately
in [91-wasm.md](91-wasm.md). `wasip1/wasm32` (2026-11-28) is instead a member
of the C set: the same translation unit compiled against wasi-libc into a WASI
preview 1 command module. Existing C/native target theorems do not yet cover
this extension. See the [target maturity matrix](../targets.md).

`Target.Describe()` now supplies an explicit checked baseline description of
the backend route, environment, container, native ISA and width/byte-order
metadata. C/native translation-unit entry points and external-toolchain
resolution reject unsupported descriptions; Wasm shares the descriptor and
uses a typed materialization/admission DAG. This does not yet generalize native
instruction semantics or extend the `Oak.Target` refinement theorem. Details:
[target pipeline boundary](../notes/target-pipeline-2026-09.md).

Status: implemented (`target`, `toolchain`; `oak build --target os/arch`;
`compiler/e2e_cross_test.go`, `Oak.Target`). Motivated by dbs ask 6
(`docs/notes/dbs-feedback-2026-09.md`): AArch64 and RISC-V are its only
targets, and a build must work from any developer machine.

Every build is a cross build; the host is only the default target. A
**target** is an operating system and an architecture spelled `os/arch`
as Go spells them: `linux/arm64`, `linux/amd64`, `linux/riscv64`,
`darwin/arm64`, `darwin/amd64`, the operating-system-less
`freestanding/{arm64,amd64,riscv64}` (a kernel, a hypervisor, a 64-bit
microcontroller), the 32-bit microcontroller members
`freestanding/arm` (Cortex-M, Thumb) and `freestanding/riscv32`, and
`wasip1/wasm32`, a WASI preview 1 module (spelled as Go's `GOOS=wasip1`). The
set is closed; the 64-bit members are LP64 and the three 32-bit members ILP32 —
the two C data models `92-ffi.md` §2.4 admits — and the target's data
model decides Oak's machine-sized `int`, `uint`, `ptr`, `uptr`
(`Oak.Target.dataModel_lp64_or_ilp32`, `int_bits_32`, `ptr_bits`). The
target comes from `--target`, else `OAKOS`/`OAKARCH` (each defaulting to the
host's component, as `GOOS`/`GOARCH` do), else the host. A command without
`--target` (`oak vet`, `oak prove`, `oak doc`, `oak mod api`, the REPL, the
language server) checks, evaluates and documents the program for the host
under that same data model, never under one of its own (`compiler.New`;
`115-tooling.md` §1). A **processor**
(`--cpu`, else `OAKCPU`, else the target's default) is written as `zig cc`
spells one: `cortex_m0`, `cortex_m3`, `cortex_m7`, `cortex_m33`,
… for Cortex-M (default `cortex_m4`); `generic_rv32+m`/`generic_rv64+m` — soft
float with the integer multiply, matching the companion object — for
freestanding RISC-V; the toolchain baseline for hosted targets
(`Oak.Target.defaultCPU`). A feature suffix extends a processor
(`generic_rv64+m+v` for the vector extension, `93-simd.md` §1.4), and a
RISC-V processor may be written as an ISA string instead (`rv64gcv`, `g`
standing for imafd). Each C compiler is given its own spelling of the
processor ("The processor, for each driver" below). What
the processor does not guarantee a program may still use where it finds
it: a function's `dispatch { sve: f_sve }` clause selects a realization
once, before `main`, by a probe of the processor (`93-simd.md` §6).
Freestanding RISC-V objects are compiled with the medium-any code model
so they link at the user's address (RAM at `0x80000000` on the `virt`
machines). The asm lane reads the same processor: an rv64 unit that uses the
vector extension needs a `--cpu` with V, and units compress under C
(`94-assembler.md` §9). So does atomic admission: the freestanding RISC-V
defaults are RV64IM and RV32IM, without the A extension, and a program that
declares an atomic cell is refused for them by Oak against the cell
(`OAK-R0402`), naming the extension and `--cpu generic_rv64+m+a`; the
hosted `linux/riscv64` baseline is `rv64gc`, which has it
(`69-riscv-memory-refinement.md` §3).

The compiler emits the same C translation unit for every target; what the
target decides is:

- **the assembler lane** (`94-assembler.md` §9): a `.oakasm` unit applies
  when its lane is the target architecture's (`arm64`, `rv64`; amd64 has
  none). One unit per lane may realize a signature — an `arm64` and an
  `rv64` unit side by side, the target picking. A unit of another lane
  yields to the declaration's Oak fallback body, which then compiles as an
  ordinary function; without a fallback the build fails closed at compile
  time with the lane and the target named, never in the C compiler
  (`Oak.Target.unitApplies_iff`, `lanes_exclusive`). The Oak fallback body
  of an applying unit is emitted under the negation of the lane's
  preprocessor condition, so the C is still right when compiled for
  another architecture by hand.
- **the companion object**: Mach-O for Darwin, ELF elsewhere; an ELF for a
  hosted RISC-V target declares the lp64d float ABI its libc uses, a
  freestanding one lp64 (`Oak.Target.rv64FloatABI`). No object is written
  when no unit applies. Native body lowering (`nativegen`, `--native`) runs
  on the targets with a lane — AArch64 and RV64 — and lowers each body on
  the target's lane; a target without one compiles every body as C. With
  `--link oak` a program whose every body is lowered natively is linked by
  the Oak assembler into a static ELF executable (Linux and freestanding
  targets on both lanes) with no C compiler and no system linker
  (`94-assembler.md` §9). The C compiler's `-O` level (`oak build --opt`,
  default 2) is a property of the mechanical layer — register allocation,
  scheduling, selection — never of the program's meaning: no level passes
  fast-math or contraction, and the `-O0` to `-O2` delta on a hot loop
  measures what the C compiler expressed that Oak has not.
- **the C compiler** (`toolchain.Resolve`), in a fixed order, first match
  wins: `OAK_CC` (an executable taken as already targeting the platform,
  `OAK_CFLAGS` added); `cc` for the host target; `zig cc --target=…` —
  one compiler for every target, carrying musl, so a Linux cross build is
  static and hermetic; `clang --target=…` with `--sysroot=$OAK_SYSROOT`
  for a hosted target (skipped without one) or `-ffreestanding -nostdlib`
  for freestanding; a GNU cross compiler by prefix (`riscv64-linux-gnu-gcc`,
  `riscv64-elf-gcc`). For WASI, zig's bundled wasi-libc
  (`--target=wasm32-wasi`) or clang (`--target=wasm32-wasip1`) with
  `OAK_SYSROOT` at a wasi-libc sysroot; a WASI link strips debug information
  (`-Wl,--strip-debug`), since wasi-libc's DWARF is 900 KB of a module that
  is 22 KB without it. Nothing found is a refusal naming what to install.
  The driver is an argv the tooling executes directly, never a shell. A
  resolved driver targets the requested platform, `OAK_CC` wins, the host
  resolves whenever `cc` exists, and with zig every supported target
  resolves from any host (`Oak.Target.resolve_targets`, `resolve_explicit`,
  `resolve_host`, `resolve_zig`).
- **linking**: Linux cross builds link statically (a binary that runs on
  any distribution); Darwin never does; a freestanding target compiles to
  a relocatable object (`name.o`) the user links with their own startup; a
  WASI target links a command module (`name.wasm`) whose `_start` runs
  `main` and exits with its status (`Oak.Target.wasip1_profile`).
  `framework` manifest lines apply to Darwin targets, not Darwin hosts.
- **stack probes**: every driver for a Linux target is passed
  `-fstack-clash-protection`, under which a frame larger than a page is
  allocated a page at a time and every page is touched, so that a frame
  the stack has no room for ends the program at the guard page below the
  stack (§2c).

**Freestanding builds and the host boundary.** The object needs no libc:
`<math.h>` is included only when hosted (the float code needs `signbit`,
a compiler builtin otherwise; the transcendental functions are Oak code in
the standard library), and target constants (`c.const`) are refused. What
the object may still call is the **host boundary** — a closed list of C
symbols the kernel or firmware defines, and nothing else
(`Oak.Freestanding`):

| Hook | Who defines it | Used by |
| --- | --- | --- |
| `int64_t oak_host_write(int64_t fd, const uint8_t *buf, size_t len)` — weak | the host, optionally | every diagnostic a hosted build prints to stderr; `import("host")` (`stdlib/host.oak`) writes through it (a failed assertion, an arithmetic overflow, a NULL `c.fn_at`, a `c.cstr` without terminator, `c.argv_of`): one bounded line `oak: <what> at <file>:<line>` on fd 2, assembled from compile-time text and the source position, then the trap as before. Without the hook the path is the bare trap (`report_traps`, `report_delivers_iff`). For a program that imports `host` or `streamnative`, a hosted build defines the hook as `write(2)` on the descriptor the caller names, retrying `EINTR`, and returns what the host took: `len`, fewer for a short write (one call takes at most 1 GiB), or a negative count when the write failed or `fd` is not a descriptor. Nothing is buffered. Bytes a C stream still holds for descriptor 1 or 2 are flushed first, so output a program prints through C keeps its order, and a failed flush is a failed write. `write` is declared under Oak's own identifier, bound by an asm label as in `92-ffi.md` §2.11, and not through `<unistd.h>`, so a program that imports `host` may still bind `write`, `read` or `close` itself with the prototype it asserts. |
| `int64_t oak_host_read(int64_t fd, uint8_t *buf, size_t len)` — weak | the host, optionally | `import("streamnative")` fills a buffer cursor from standard input or another descriptor through it; hosted builds define it over `read(2)`, retrying `EINTR` and refusing an `fd` that is not a descriptor, and without a definition the read sees the end of the input. `import("processnative")` reads the arguments and environment through shims the code generator defines (`oak_host_arg_count`, `oak_host_arg_copy`, `oak_host_env_copy`): hosted builds read the `argc`/`argv` that `main` keeps and `getenv`; a freestanding build has neither. Only a program that binds a shim gets it, and only one that reads its arguments gets a `main(int argc, char **argv)`. |
| `void *oak_host_pages_map(size_t len)`, `int32_t oak_host_pages_unmap(void *p, size_t len)` — weak | the host, optionally | `import("pagesnative")` maps memory the program owns as a `Buffer[u8]`; hosted builds define them over anonymous `mmap`/`munmap` (macOS, Linux) or wasi-libc's `posix_memalign`/`free` with zeroing (WASI), with `_DEFAULT_SOURCE`/`_DARWIN_C_SOURCE` ahead of every header; a freestanding build takes the kernel's definitions and fails without them. `oak_host_pages_ok` reports a NULL map to Oak, which cannot compare foreign pointers. |
| `int64_t oak_host_entropy(uint8_t *buf, size_t len)` — weak | the host, optionally | `import("entropynative")` seeds generators through it; hosted builds define it over `getentropy`, at most 256 bytes per call, on macOS, Linux and wasi-libc; a freestanding build takes the firmware's definition (a hardware generator) and fails without one. |
| `int64_t oak_time_native_realtime_nanos(void)`, `int64_t oak_time_native_monotonic_nanos(void)` | the code generator, hosted builds | `import("timenative")`: `clock_gettime(CLOCK_REALTIME)` and `clock_gettime(CLOCK_MONOTONIC)` in nanoseconds, defined in C so the clock ids and `struct timespec` are the target C library's (LP64, ILP32, wasi-libc); emitted only for a program that binds them, with the POSIX feature-test macro; a freestanding build that imports `timenative` is a compile error naming `timehost`. |
| `int64_t oak_time_host_realtime_nanos(void)`, `int64_t oak_time_host_monotonic_nanos(void)` | the host | `import("timehost")`, the freestanding realization of the time port: `timehost_source`/`timehost_refresh` are `timenative`'s twins over the hooks instead of `clock_gettime` and `c.const`, so they compile on every member of the closed set, ILP32 included; the monotonic reading never moves backwards whatever the hook does (`hostRefresh_mono_le`). |
| `oak_io_host_open/close/pread/pwrite/fsync/fsyncdir/last_errno` | the host | `replace io => ionative`: the io port's native realization already crosses this boundary; `stdlib/native/oak_io_host.c` is its POSIX definition, and a kernel or firmware supplies its own (`120-io.md` §5). |

A map the host cannot satisfy is a NULL `oak_host_pages_map`, never a trap
and never a region shorter than `len`. The `mmap` definitions leave the
answer to the kernel. The WASI definition takes its memory from an allocator
and does not leave the answer there, because the allocators zig ships do not
answer cleanly near the top of the address space. The one in zig 0.16's libc
adds the alignment to the length without a check, and from 4 GiB - 64 KiB up
reports success for two pages. emmalloc, in zig 0.15's wasi-libc, compares a
pointer sum that wraps and reports success for a free region that is too
small, and from just under 2 GiB up it grows the heap by an increment that
`sbrk` takes as negative and aborts on. So the definition refuses a `len`
above `PTRDIFF_MAX - 3 * 65536` before the allocator sees it: what an
allocator takes from the host for a block is the length, the alignment and
its own bookkeeping, rounded up to whole pages, and that must stay an
increment `sbrk` can express. And it frees, without writing to it, a block
that is not 64 KiB-aligned or does not end inside linear memory
(`memory.size`). Both checks compare before they add, in `size_t`, so no sum
is formed that could wrap and the C compiler has nothing to reason away. A
WASI region is therefore smaller than 2 GiB - 192 KiB.
`host_capabilities_cli_test.go` (`TestPagesMappedAtTheEdge`) asks the host
target and a WASI module for 4 GiB - 1 bytes, and asks a module over an
allocator that wraps for lengths on both sides of the limit.

Beyond the hooks the object references only the compiler's runtime
library — `__aeabi_*`, `__udivdi3`, `memset`, the builtins every C
compiler emits — which the final link supplies (compiler-rt from zig,
libgcc from a GNU toolchain) beside the host's own startup and linker
script. Atomics never join that list:
the object ends with a per-carrier assertion that the target's C11 atomics
are always lock-free (`65-machine-memory.md` §6), so a `--cpu cortex_m0`
build of a program with a `u32` fetch-add fails in the C compiler rather
than pulling a locked `__atomic_fetch_add_4` from libatomic;
`-DOAK_ATOMIC_ACCEPT_LOCKED` in `OAK_CFLAGS` accepts the fallback
knowingly. For a RISC-V processor known to lack the A extension the same
refusal is Oak's own located diagnostic, before any C compiler runs
(`69-riscv-memory-refinement.md` §3). A freestanding program prints through `import("host")`
(`stdlib/host.oak`: `host_write` hands a view to the hook below through a
null-checked shim) and manages bounded object storage through
`import("slab")` (`stdlib/slab.oak`; `60-effects-allocation.md` §7) — the
runtime-in-Oak item, both halves in Oak over the boundary and storage the
program owns; what it cannot do is grow storage, and it should not: Oak has
no hidden heap (§3). `compiler/e2e_mcu_test.go` is the shape: the Oak object, a vector
table or `_start`, a UART behind `oak_host_write`, a counter behind the
two clocks, linked and run under `qemu-system-arm -M mps2-an385`
(Cortex-M3) and `qemu-system-riscv32 -M virt`; the program reads the host
clock through `timehost`, and a deliberately failed assertion's message
arrives over the UART before the trap. Oak has no hidden heap (§3), so
there is no allocation hook to define.

`oak run --target os/arch` builds as `oak build` does and then executes the
program: directly for the host target; for a foreign Linux target through
a user-mode emulator — `OAK_EMULATOR` (its arguments from
`OAK_EMULATOR_ARGS`), else QEMU's `qemu-<arch>` or `qemu-<arch>-static`
on PATH — and for a WASI module through `OAK_EMULATOR`, else Wasmtime
(`wasmtime run --dir=.`, the working directory preopened), as one argument
vector, the runner, the binary, the program's arguments; the program's exit
code is `oak run`'s. Without an
emulator the run is refused before anything is built, naming what to
install; a foreign Darwin target has no user-mode emulator, and a
freestanding build is an object for the user's own harness
(`Oak.Target.runWith_host`, `runWith_foreign`, `runWith_freestanding_none`,
`runWith_explicit`). `compiler/e2e_cross_test.go` runs the linux/riscv64,
arm64, and amd64 cross builds under `qemu-user-static` in CI, asserting
both the passing exit and that a failed assertion still fails under the
emulator. `oak install --target` places the executable under
`$OAKBIN/<os>_<arch>/`, as `go install` does. The build cache keys on the target, the driver's path and identity,
and the exact flag list (`115-tooling.md` §3.1), so one C built for two
targets never shares an entry. `oak test --target os/arch` builds a package's tests through the same
toolchain and reports each test `built`, not run; a freestanding target is
refused, since the test harness is hosted C. Not yet: running cross-built
binaries under an emulator from the tooling.

**The processor, for each driver.** Status: implemented
(`toolchain.processorFlags`; `toolchain/processor_test.go`,
`TestCrossDriversBuildOneTarget`). The object is one instruction set and
one float ABI for a target and a processor, whichever driver `PATH` holds.
zig takes its own spelling as written. clang and a GNU compiler spell the
same processor otherwise, and what a spelling would leave to a compiler's
defaults is stated:

| Processor | zig | clang | GNU |
| --- | --- | --- | --- |
| Cortex-M (`cortex_m4`) | `-mcpu=cortex_m4` | `-mcpu=cortex-m4 -mfloat-abi=soft` | `-mcpu=cortex-m4 -mthumb -mfloat-abi=soft` |
| RISC-V by extensions (`generic_rv64+m+v`, `rv64imv`) | `-mcpu=generic_rv64+m+v` | `-march=rv64imv -mabi=lp64d` | `-march=rv64imv -mabi=lp64d` |
| RISC-V by name (`sifive_u74`) | `-mcpu=sifive_u74` | `-mcpu=sifive-u74` | refused |
| AArch64 (`cortex_a53`, `generic+sve`) | `-mcpu=cortex_a53` | `-mcpu=cortex-a53` | `-mcpu=cortex-a53` |
| x86-64 (`x86_64_v3`) | `-mcpu=x86_64_v3` | `-march=x86-64-v3` | `-march=x86-64-v3` |

- **Cortex-M** is the soft-float ABI without FPU instructions, which is
  what zig's `thumb-freestanding-eabi` selects. clang's default for a
  `-none-eabi` triple is softfp, which uses the FPU that a Cortex-M4
  leaves disabled at reset; a GNU compiler's default instruction set is
  Arm, which no Cortex-M has.
- **RISC-V.** The float ABI follows the extensions as zig's does: lp64d
  (ilp32d) with D, or with V, which implies D; lp64f with F alone; lp64
  with neither. A GNU compiler left to itself uses the ABI it was
  configured with, whatever the processor. The extensions Oak reads are m,
  a, f, d, c and v (`target.CPUFeatures`). A processor that names another
  (`generic_rv64+m+zba`, `rv64gc_zba`) is built by zig, which is given the
  ISA string as its generic processor with those features; the extension
  may itself imply F or D, so Oak states no ABI for it, and clang and a
  GNU compiler are refused. A processor named without its extensions is in
  LLVM's processor table, which zig and clang share; a GNU compiler has
  its own table and no ABI to go with it, and is refused. A processor of
  the other register width is refused for every driver.
- **x86-64** feature suffixes are flags of their own in clang and a GNU
  compiler: zig builds such a processor, the others are refused.
- A refusal is an error of the build, before any compiler starts, and
  names a driver that can build the processor. It is not a diagnostic of
  the program.
- The host's `cc` is given the spelling clang and a GNU compiler share.
  `OAK_CC` is given nothing: what it targets is the user's word,
  `OAK_CFLAGS` included.
- A hosted target without a processor is each driver's baseline. For
  `linux/riscv64` zig's and clang's are the same, rv64imafdc and lp64d; a
  GNU compiler's is its configuration's.

Not settled here: the vocabulary. The names are zig's, as they were, and
whether Oak should own its processor names is an open question of the
review (`docs/notes/v1-review-2026-11/targets-rv64-cross.md`, question 8).
Not covered: a clang without the target's backend (Apple's has none for
RISC-V) is still taken before a GNU cross compiler and fails with its own
error; and the companion object of a freestanding RISC-V target declares
lp64 whatever the processor (`94-assembler.md` §9).

## 2b. The C dialect

What the emitted C means is decided by one list of C compiler flags
(`toolchain.SemanticFlags`), which every driver that compiles generated C
passes unchanged: `oak build`, `oak run`, `oak install`, `oak test`
(`110-testing.md`), the prover's compiled witness and the Oak solver. A test
therefore exercises the program that ships.

- `-std=c99`: one language standard. C11 (§6.8.5p6) lets a compiler assume
  that a loop terminates when its controlling expression is not constant and
  it performs no input or output, accesses no volatile object and performs
  no synchronization or atomic operation; C99 gives no such permission.
- `-ffp-contract=off`: floating-point expressions are evaluated as written
  (§7a).

The list is the same for every compiler, so no driver starts a compiler to
learn it: `oak build` and `oak run` start none on a build-cache hit
(`115-tooling.md` §3.1), and `oak test` only the one it asks for its
version (`110-testing.md`, "Corpus and replay").

**Loops.** An Oak loop is never assumed to terminate. A loop that does not
terminate keeps running, whatever its body does or does not do and at every
optimization level; deleting it would change the control flow a backend must
preserve (§1). Under `oak test` such a loop exceeds `--timeout` and the case
fails as a `timeout` (`110-testing.md`, "Failure classes").

The rule rests on the standard chosen, and tests pin it. A diverging loop
with a non-constant condition and no side effect is compiled with the flags
the drivers pass, at `-O1` to `-O3` for `oak build` and under `oak test`,
and must still be running when it is stopped
(`toolchain.TestDialectKeepsADivergingLoop`,
`testrunner.TestHangingCalleeFailsItsTest`, the command line's
`TestBuildAndTestShareTheCDialect`). `-fno-finite-loops` would state the
rule to a compiler directly, but not every compiler knows the flag, and
asking one means starting it. A compiler that deletes such a loop under
`-std=c99` fails these tests, and the dialect then needs more than the
standard for that compiler.

Flags that belong to one build decide no meaning and may differ between
drivers: the optimization level (`--opt`; `oak test` uses `-O1`), `-g`,
warning flags, `-static`, `-c`, and under `oak test` the
`OAK_CHECK_DISPATCH` define (`93-simd.md` §6.2) and the sanitizers of
`--sanitize`. The semantic flags follow the driver's own arguments and
`OAK_CFLAGS` on the command line, so those cannot select another dialect.
C that Oak writes for a user to compile (`--emit-c`, `oak test
--emit-fuzz-harness`) has this meaning only under the same flags.

**The C library under the dialect.** `-std=c99` with no feature-test macro
shows a C library's ISO C declarations and withholds most of the rest,
under glibc and musl alike. What the emitted C itself calls for a hosted
target (not what a program binds, `92-ffi.md` §2.3) is declared so:

| The emitted C calls | Declared by |
| --- | --- |
| `fprintf`, `fflush`, `abort`, `getenv`, `strtoll`, `free`, `memcpy`, `memset`, `memchr`, `strlen`, `strcat`, the functions of `<math.h>` | the ISO C headers |
| `write` (the host boundary), `syscall` (the `linux/riscv64` probe, `93-simd.md` §6.1) | Oak's own identifier, bound to the symbol by an assembler label as an extern binding is; no header |
| `getentropy` (`entropynative`), `sysctlbyname` (the Darwin probe) | a declaration under the function's own name in the emitted C |
| `read` (the host boundary), `getauxval` (the `linux/arm64` probe) | `<unistd.h>` and `<sys/auxv.h>`, which declare them whatever the macros |
| `clock_gettime` and its clock ids (`timenative`; a target constant's header, `92-ffi.md` §2.11) | `<time.h>` after `_POSIX_C_SOURCE 200809L` |
| `mmap`, `munmap`, `MAP_ANONYMOUS`, and `posix_memalign` under WASI (`pagesnative`) | `<sys/mman.h>` and `<stdlib.h>` after `_DEFAULT_SOURCE`, with `_DARWIN_C_SOURCE` on Darwin |

The two macros of the last rows are defined before the first header, only
in the unit of a program that imports the package that needs them, and
they change what every header of that unit declares. A call that needs
neither is declared without one, so that it compiles in every unit: the
`linux/riscv64` probe called `syscall` through `<unistd.h>` and compiled
only beside `pagesnative`. `TestCrossEmitterLibraryCalls`
(`compiler/e2e_cross_libc_test.go`) builds a program that reaches every row
for the three Linux targets, and the cross-targets job runs it under an
emulator.

## 2c. Stack probes

A local array is a C array in its function's frame, and a C compiler
allocates a frame by one subtraction from the stack pointer. A hosted
target keeps a guard below every stack: a page or more of memory that is
not mapped. A frame larger than the guard can carry the stack pointer past
it, into whatever is mapped below, and the function then reads and writes
memory that is not its stack without a fault. A compiler that is asked for
stack probes allocates a large frame a page at a time and touches each
page, so the first page that is not stack is the guard, and a frame the
stack has no room for ends the program there.

Every driver for a **Linux** target is passed `-fstack-clash-protection`
(`toolchain.StackProbeFlags`): `OAK_CC`, the host's `cc`, `zig cc`, a cross
`clang` and a GNU cross compiler, in `oak build`, `oak run`, `oak install`,
`oak test`, the prover's compiled witness and the Oak solver. The flag is
one of the driver's arguments. It follows `OAK_CFLAGS`, as the dialect does
(§2b), so an argument there does not take it from a build, and it is in the
build cache's key with the rest of the flag list (`115-tooling.md` §3.1).
A GNU cross compiler for linux/arm64 is passed
`--param=stack-clash-protection-guard-size=12` beside it (below). No other
target is passed the flag: clang implements it for no other target Oak
has and answers `argument unused during compilation` where it does not,
and a build passes no line of the C compiler through. C that Oak writes
for a user to compile (`--emit-c`, `oak test --emit-fuzz-harness`) is
probed when that user's compiler is asked.

**What the compilers do** was read from the assembly, on 2026-11-30, for
the C of a function with a local array of 4 KiB, of 64 KiB and of 1 MiB,
compiled with the arguments `oak build` passes at `--opt 0` to `--opt 3`.
The compilers: `zig cc` 0.16.0 (which runs clang 21.1.8), LLVM clang
23.1.1, Apple clang 21.0.0 (clang-2100.1.1.101) and GNU gcc 16.2.0 for
`riscv64-elf`. No program was run for a Linux target: the host of the
measurement is darwin/arm64 and has no user-mode emulator.

| Target | Compiler | Without the flag, a frame of 1 MiB is | With it |
| --- | --- | --- | --- |
| linux/amd64 | zig cc, clang | `subq $1048576, %rsp`, no probe | a loop of `subq $4096, %rsp` and `movq $0, (%rsp)` |
| linux/arm64 | zig cc, clang | `sub sp, sp, #256, lsl #12`, no probe | a loop of `sub sp, sp, #1, lsl #12` and `str xzr, [sp]` (clang 23.1: `ldr xzr, [sp]`) |
| linux/riscv64 | zig cc, clang | `sub sp, sp, a0`, the frame's size in `a0`, no probe | a loop of `sub sp, sp, t2`, a page in `t2`, and `sd zero, 0(sp)` |
| freestanding/riscv64 | gcc | `add sp,sp,t0`, no probe | a loop of `sub sp,sp,t0` and `sd zero,1024(sp)`; Oak does not pass it there |
| darwin/arm64, darwin/amd64 | Apple clang | a call to `___chkstk_darwin` with the frame's size, before the subtraction | `argument unused`, the same assembly |
| darwin/arm64, darwin/amd64 | zig cc, clang | one subtraction, no probe | `argument unused`, the same assembly |
| the five freestanding targets, wasip1/wasm32 | zig cc, clang | one subtraction, no probe | `argument unused`, the same assembly |

The 64 KiB frame is allocated as the 1 MiB frame is, in every row, and the
unoptimized frame as the optimized one (`zig cc` hands clang `-O2` for
`-O1`, and its assembly for `-O1`, `-O2` and `-O3` is one). A frame of
about a page, the 4 KiB array's, is one probe or none by how the compiler
splits it: one on linux/arm64, one on linux/amd64 where it is more than a
page and none where it is exactly one, none on linux/riscv64, which steps
496 bytes for the saved registers first.

- **clang** implements the flag for a Linux target on x86-64 from release
  11, on AArch64 from release 18 and on RISC-V from release 20 (its
  driver's sources); `zig cc` 0.15 is the first on clang 20. An older one
  answers `argument unused` for that target on every build and probes
  nothing there, and one before release 11 does not know the flag.
- **gcc** has the flag from release 8 and implements it whatever the
  operating system, which is why the table has a freestanding row for it:
  the only GNU compiler at hand was `riscv64-elf-gcc`. For **AArch64** it
  assumes a guard of 64 KiB and allocates a frame of up to 63 KiB without
  a probe; `--param=stack-clash-protection-guard-size=12` names a guard of
  4 KiB (gcc 14's `aarch64.cc`; the same parameter at 16 makes
  `riscv64-elf-gcc` 16.2 step by 64 KiB). A thread of the musl that
  `zig cc` links has a stack of 128 KiB over a guard of 8 KiB, so the GNU
  cross compiler for linux/arm64 is passed the parameter. No AArch64 gcc
  was at hand: that argument list is tested, and nothing was built with
  it. The host's `cc` and `OAK_CC` are compilers Oak does not identify (a
  build-cache hit starts none, §2b), and clang answers the parameter with
  `argument unused`, so they are passed the flag alone. Where one of them
  is gcc for AArch64, a frame under 64 KiB is not probed, unless it is
  `OAK_CC` and `OAK_CFLAGS` carries the parameter.

**Darwin.** On a Mac the host's `cc` is Apple's clang, which probes without
being asked: a local array of 1 GiB, written and read, builds and is ended
by `SIGSEGV` on darwin/arm64 (run on 2026-11-30). A Darwin target that is
not the host is compiled by `zig cc` or a cross clang (§2a), which emit no
probe there and take no flag that adds one: `-fstack-clash-protection` is
unused, `zig cc` consumes `-fstack-check` without handing it to clang, and
LLVM clang ignores it. So darwin/amd64 built on an arm64 Mac, and a Darwin
target built on another host, have frames without probes. This is not
closed.

**Freestanding targets.** The object is linked by its user with the user's
own startup and linker script (§2a), and its stack is whatever that
startup gives it. This specification names no stack size, no guard and no
probe for a freestanding program, and what a frame that leaves that stack
does is not settled. Nothing is passed: zig and clang implement no probe
for a freestanding target, and a GNU compiler alone would then build what
the other drivers do not.

**WASI.** clang implements no probe for WebAssembly. The module `zig cc`
links keeps its stack below its data: the stack pointer starts at
16,777,216, where the first data segment begins. A frame that leaves the
stack therefore leaves linear memory, and the access traps: a local array
of 32 MiB at `--opt 0` ends with `memory access out of bounds` under Node
26.13 (run on 2026-11-30). A module linked by clang against another
sysroot was not read.

**The native lanes** do not probe: a frame they lower is shorter than a
page. The AArch64 lane lowers a body whose frame is at most 4,080 bytes and
the RV64 lane one of at most 2,032 (§16, `94-assembler.md` §9). A body with
a larger frame is left to the C backend, where it is compiled under the
flag as any other, and `--link oak`, which has no C backend, refuses the
program (`<function> stayed with the C backend`). A local that is larger
than the frame by itself is declined before the lane lowers it
(`94-assembler.md` §9, "Bounds on what is laid out").

**What a user sees** when a frame does not fit is the fault and nothing of
Oak's. On darwin/arm64, where it was run, the program is ended by
`SIGSEGV`: `oak run` names the signal and exits with 139 (`115-tooling.md`
§1), and a program started directly has what its shell says. A message
would take a handler that runs on a stack of its own and tells a fault at
the guard from any other; none is installed.

**Not settled.** What exhausting the stack means in the language is not
decided: §2 of `85-discipline.md` bounds the depth of calls and says
nothing of the size of a frame, and no chapter makes a frame the stack has
no room for a trap. Until it is decided, the implementation asks for
probes as this section says, which turns a write below the stack into a
fault where a compiler can be asked, and refuses no program.

**The cost** is a few instructions in each function whose frame is a page
or more. The C of 205 programs of the standard library's end-to-end tests
(53 of `compiler`'s `TestE2EStdlib…`, emitted for the target) was compiled
to objects with `zig cc` 0.16.0 and the arguments of a build, without and
with the flag. For linux/arm64, 204 of them, one not compiling within five
minutes: 2,816,388 bytes of code without the flag and 1,724 more with it,
which is 431 instructions on 704,097, or 0.06%; 112 programs grew, by one
to eight instructions each. The 79 whose C is under 500 KB grew by 932
bytes on 929,948 for linux/arm64 (0.10%), by 2,238 on 1,088,887 for
linux/amd64 (0.21%), and, 78 of them, by 582 on 907,668 for linux/riscv64
(0.06%). At run time a probe is one store for each page of a frame at each
call; that was not measured.

**Tests.** `toolchain.TestStackProbesAskedOfEveryDriver` resolves every
kind of driver for every target against stand-in compilers and reads the
argument list. `TestLinuxBuildsAskForStackProbes` records what `oak build`,
`oak run` and `oak test` pass a stand-in compiler for a Linux target, and
`TestBuildAndTestShareTheCDialect` what the host's build and test harness
pass. `compiler.TestCrossStackProbesLinuxTargets` compiles a 64 KiB and a
1 MiB frame with `zig cc` for the three Linux targets at `-O0` to `-O3`,
with the arguments a build passes, and reads the assembly: the frame is
allocated in steps of one page, each followed by a probe, and by no larger
step. The cross-targets job runs it with its own zig.

## 3. No hidden runtime

The backend may not silently introduce:

- heap allocation;
- garbage collection;
- reference counting;
- exception unwinding;
- interface vtables for static generic constraints;
- boxing to a dynamic object representation;
- hidden string/data copying;
- unbounded callback dispatch.

If a selected language feature requires such machinery, the semantic model must expose the corresponding representation/effect.

A semantic record/shape constraint specifically does not authorize the backend to invent a runtime dictionary, boxed record, or vtable. Specialization must resolve its required members against the concrete type.

## 3a. The entry point

Status: implemented (`compiler/entry_point.go`; `compiler/entry_point_test.go`,
`entry_point_cli_test.go`, `testrunner/entry_point_test.go`). This section
states what the entry code serves today. Which result types 1.0 keeps, and
whether a status outside 0..255 traps, is not decided
(`docs/notes/v1-roadmap-2026-11.md`, item L9).

An executable starts at the function `main` of the root package
(`83-modules.md` §2). The only code a backend adds around the program is the
code that calls it:

- **The C entry wrapper.** For a `main` without parameters the C backend
  emits a C `main` that calls it and returns its result converted to `int`,
  or 0 when `main` has no result. Before the call it keeps `argc` and `argv`
  for a program that reads its arguments (§2a) and runs the processor probe
  of a dispatching program (`93-simd.md` §6.1). Every executable the
  target's C toolchain links starts there: the default lane, `--native`,
  and a `wasip1/wasm32` module, whose `_start` calls it.
- **The Oak linker's start code.** An executable the Oak assembler links
  (`--link oak`, `--verified`, `--link oak-image`; `94-assembler.md` §9) has
  no wrapper. Its start stub, or dyld on darwin/arm64, calls `main` and
  hands the integer result register to the exit call.

Neither passes `main` an argument. A build that links an executable
therefore holds `main` to three rules, checked after type checking and
before any backend runs, in `oak build`, `oak run` and `oak install` alike
(and in the prover's compiled witness, whose driver replaces the program's
`main`):

| Code | Rule |
| --- | --- |
| `OAK-C0201` | The root package declares a function named `main`. A variable, a type or a method of that name is not one, and an empty file has none. |
| `OAK-C0202` | `main` takes no parameters and no type parameters, and it has an Oak body: it is not an extern binding (`92-ffi.md` §2.3). A hosted program reads its arguments through `import("processnative")` (§2a). |
| `OAK-C0203` | The result of `main` is a type the entry code returns as the exit status. |

Each is one error at a position: the declaration that holds the name, the
first parameter, the result type, or, for a missing `main`, the file (the
first file of a package directory). A package without `main` that `oak
build` reaches through a pattern alone is not linked, so it is not held to
them: it is checked (`115-tooling.md` §1, "Package patterns").

One declaration is refused by two checks. A variable of type `()` that
takes the name, `main: ()`, which is how `main: () { ... }` begins, is also
a binding no compiled lane stores (§5b, `OAK-C0302`), and the type check
runs first. A build that links an executable reports the declaration here
all the same, as `OAK-C0201` with the spelling of the function, and not as
`OAK-C0302`. A build without an executable has no rule about a missing
`main` and reports the binding.

**Results.** The C wrapper returns `()` as status 0, and converts `Bool`,
the fixed-width integers (`i8` to `i64`, `u8` to `u64`, `u128`) and the
integer members of the `c` library (`92-ffi.md` §2.1). A `main` whose
result is `never` reaches no conversion and is admitted. Every other result
is refused:

- `f32`, `f64` and the floating members of `c`: C's conversion of a
  floating value to `int` is undefined outside `int`'s range, which §7a
  rules out;
- a record, an ADT, an array, a string, a view or a function value, for
  which the wrapper has no conversion, and a foreign pointer, which is not
  a status;
- `int`, `uint`, `ptr` and `uptr`: the C backend does not lower the
  machine-sized names in a signature (`20-types.md` §11; road map decision
  Q4). The aliases `byte` and `rune` are `u8` and `u32` and pass this rule,
  but their spelling in any signature still fails in the C compiler, which
  is part of the same decision.

The Oak linker's start code returns what the integer result register holds,
so `main` returns `Bool` or a fixed-width integer of at most 64 bits there.
`()` is refused: no code would set the status, and on darwin/arm64 the
register would still hold `argc`.

The status a host reports is its own reduction of the value. A POSIX host
reports the low 8 bits, so `i32(256)` exits 0 and `i32(0) - i32(1)` exits
255. A WASI module passes the 32-bit value to `proc_exit` unreduced.

**Builds without an executable.** `oak vet`, `oak prove` and the language
server only check. `--emit-c` writes C text and compiles nothing. A
`core/wasm32` module has no start function and exports every function
(`91-wasm.md` §1). An object of the Oak assembler's code (`--link oak` for a
freestanding target) is linked by its user. None of them checks `main`: it
is an ordinary function there, with any signature, and may be absent.

An object the C toolchain compiles (`-o name.o` on a hosted target, the C
link for a freestanding target) and a test binary (`110-testing.md`) need no
`main` either. The C backend still emits the wrapper for a parameterless
`main`, and it is compiled into them. In those builds a `main` declared
without parameters is therefore held to `OAK-C0203` and to the Oak body of
`OAK-C0202`; a `main` with parameters or type parameters gets no wrapper and
is not judged.

## 4. Generics

Generic functions/types specialize by default.

Monomorphization should erase compile-time constraints and phantom parameters that have no runtime representation.

Specialization must preserve type/effect semantics and must not introduce dynamic dispatch merely for compiler convenience.

A future explicitly selected code-size/dynamic-dispatch strategy may exist, but it is a distinct representation choice.

## 5. ADTs

The ordinary representation is conceptually:

```text
tag + payload storage
```

A backend can select tag width from the number/representation constraints of constructors.

Payload defaults/metadata are not automatically discriminant values.

A compact enum-like representation is valid only when constructor payload semantics allow it and the representation mapping is injective over observable constructor values.

**A type declared as its own name.** `Overflow: type = Overflow` is one
variant that holds a value of the type, so it has no tag and payload of a
finite size, and the C backend wrote the declaration as a typedef of the
type to itself, which the C compiler refused after `oak vet` had accepted
the program. A compilation that lowers for the code generator (emitted C,
a native build, an object, an executable) refuses the declaration with
`OAK-T0902`, after type checking and before any backend runs, in the
`layout` phase with the other types a compiled lane cannot lay out (§6b).
`oak vet` applies the restriction too (`115-tooling.md` §2). A check that
generates no code keeps the declaration, as it did: the checker lets the
spelling through for every command, a session and `oak prove` run a
program that declares it, and a checked form makes an `Err` of it without
naming the variant (`20-types.md` §11.1). No lane can write a value of it:
`.Overflow` asks for a payload (`OAK-T1402`). The type whose one value is
`Overflow` is written `Overflow: type = | Overflow`; whether the form
without the bar is that type or a type that stores itself is not settled
(`40-records.md` §13a).

## 5a. Match shapes the code generator does not lower yet

The pattern algebra nests (`30-adts-patterns.md` §4). The checker, the
interpreter and the Lean extraction take a nested pattern as it is written.
The C backend lowers a nested variant pattern to a guard that tests the
tags and the literals all the way down (`.Some(.Some(true))`,
`.Some(.None)`). It does not yet lower a name bound under a nested variant
(`.Some(.Ok(v))`): a guard has nowhere to declare the name. The native
backends leave every match with a nested payload pattern to the C backend
(`94-assembler.md` §9).

A compilation that lowers for the code generator (emitted C, a native
build, an object, an executable) therefore refuses that shape, after type
checking and before any backend runs, with one error at each such binding:

| Code | Rule |
| --- | --- |
| `OAK-C0301` | No arm of a match binds a name under a nested variant pattern. Bind the payload and match it in its own arm: `.Some(r) => r ? .Ok(v) => ...`. |

`oak vet` applies the rule too (`115-tooling.md` §2), so a program it
accepts is not one `oak build` then refuses for this shape. A check that
generates no code and does not ask for the rule keeps the pattern:
`Compilation.Check`, `oak prove`, the Lean extraction. The decision is the
one the backend's guard makes (`discipline.NestedBinding`), so the two
cannot disagree. The rule goes when the backend lowers the shape.

## 5b. Values the compiled lanes do not represent yet

The language says which types are value types (`20-types.md` §3.2), and
what it rules out there it rules out for every command. Six kinds of value
are not ruled out and still have no representation in the C backend. The
checker types them and the interpreter runs them: `oak prove` decides
theorems that use them and the REPL evaluates them. Before this restriction
`oak vet` accepted them and a build that reached one stopped in the C
compiler.

In this section the **compiled lanes** are the lanes that lower for the
code generator: the C backend, and the native lanes, which build beside it
and leave to it what they do not lower. A compilation that lowers for the
code generator (emitted C, a native build, an object, an executable)
refuses these values, while it checks types and before any backend runs:

| Value | Code | What the C backend lacks |
| --- | --- | --- |
| A record value at a position of another declared record: a struct, or a declared shape, where the type is a declared shape (`sum(x)` with `sum: (v: u8_ab): u8` and `x: AB`) | `OAK-T1101` | A conversion between the two representations, or a specialization of the function for the record. |
| `==` or `!=` between values of two declared records | `OAK-T1103` | An equality over two representations: it compares through the equality function of one declared type (`30-adts-patterns.md` §14.1). |
| An anonymous record value: a shape no declaration names as the type of a value, and a literal whose field is read before any position types it | `OAK-T0901` | A layout: field order is not part of a shape (`40-records.md` §1). |
| An extensible record as the type of a binding | `OAK-T0901` | Storage for it: it is the constraint on a function's parameter (`40-records.md` §15). |
| A composed record as a value | `OAK-T0901` | A representation: composition selects none (`40-records.md` §10). |
| A zero-sized value: a record or struct with no fields as the type of a binding, a parameter, a result, a field, an element or a payload, or constructed | `OAK-T0901` | A value of no bytes. The layout model gives a record that holds one no layout (`40-records.md` §11). |
| A value of type `()`, or of an array of it, where it would be stored: a binding, local or global, written or inferred (`x := log(n)`, `x: () = log(n)`); a parameter, of a function, a method, a function literal, a kernel or a theorem, and in a function type (`keep: (done: (), k: u32)`); the value a match inspects (`log(n) ? _ => k`); an argument that only statements can make, a conditional of blocks or a match on a sum type (`.Done(way ? .Hi => log(1) \| .Lo => log(2))`) | `OAK-C0302` | Storage: unit has one value and no bytes, and C has no object of type `void`, no parameter of it, and no temporary for a value that statements make. A unit result needs none, a payload of it is a member that is not there and its argument is evaluated where it stands, and `()` stays a value type. A parameter that is a view of it is a pointer and a length. |

The last row was a binding alone until 2026-12-05 (requests note, D78):
a parameter of type `()`, a match over a value of it and an argument made
by a conditional of blocks or by a match were accepted by `oak vet`, and
every build stopped in the C compiler, or in the code generator with no
code. They are the same lack and the same code, each refused at the place
the program writes it; whether `()` should instead have a placement of
no bytes, so that a name can hold it, is not decided (road map, question
79).

Each diagnostic names what every lane runs instead: the constraint form
`sum[T: u8_ab]`, a declared record, a `struct` with the composed fields, the
record as a phantom type argument, the expression written alone.
`20-types.md` §3.2 lists the same values beside the rule, with what the
language has left undecided about each.

One anonymous record is not among them: a literal that names no type and
stands as a statement (`10-syntax.md` §4c). Its value is dropped, and a
value that is dropped is not laid out. The C backend emits the statement
as the statements of its fields, one for each in the order written
(`codegen/record_statements.go`), so the fields are evaluated as §15
requires and the literal itself is never written; the native lanes leave
a body that holds one to the C backend. Before this the literal was
written as an initializer list with nothing to initialize, `(void)( { .q =
x } )`, and a program `oak vet` had accepted stopped in the C compiler. A
field of such a literal that is read (`{ a: 1 }.a`) is still the second
kind of the row above.

Four more restrictions are held in the same way. They are about the
arguments of a generic declaration, of which the C backend emits each
instantiation (§4, §5) and never the template:

| What is written | Code | What the C backend lacks |
| --- | --- | --- |
| A value of a generic sum type that no position gives its arguments: an inferred binding, local or global (`x := Option.None`, `a := [Option.None, Option.None]`), the value a match inspects (`Option.None ? ...`), an expression evaluated for nothing | `OAK-T1005` | An instantiation to emit. The binding reached the C compiler as `oak_Option`. What the language says of the value is undecided (`30-adts-patterns.md` §2). |
| A sum type declared with a const parameter, `Slot[N: u32]: type = \| Full: [N]u8 \| Empty` | `OAK-T1006` | An instance of it. None is specified (`20-types.md` §11.0), so the application `Slot[8]` is refused for every command and the declaration for these lanes. |
| The instance of a generic sum type, record or function that applies `View` or `Span` to its own parameter: `Msg[u8]` for `Msg[R]: type = \| Data: View[u8, R] \| End` | `OAK-T1004` | A type for `View[u8, u8]`: a view takes a region (`20-types.md` §11.0a), and the payload reached the C compiler as `oak_View_u8_u8`. The interpreter never builds it and evaluates `m: Msg[u8] = .End`. Written directly, `View[u8, u8]` is an error for every command. |
| An instance of an indexed sum type with a variant whose payload names a parameter the variant's result does not bind: `Rel[i64, i64]` for `Rel[A, B]: type = \| Both: B => Rel[A, B] \| Twice: B => Rel[A, A]`, where the equations of the result of `Twice` bind `A` and give its payload `B` no type | `OAK-T0304` | A type to lay the payload out with: an instance is emitted with each payload under the arguments as the variant's result names the parameters (§5c), and this result names none for `B`. No construction of the variant is typed, so the interpreter runs the program without one. Whether such a declaration is an error is not settled (`30-adts-patterns.md` §9.4). The diagnostic is where the program first writes the instance, and names the parameter. Until an instance was laid out by its results, the code also refused every instance with a variant whose result names a parameter at another place than its own, `Rel[u8, i64]` for `Swap: A => Rel[B, A]`; those are built. |

The first diagnostic is at the binding, names the parameter and gives the
annotation that determines it, `x: Option[u8] = .None`. A value is
reported once, where it is first accepted, and not again where it is
copied or matched. Every position that has a type of its own is unaffected:
an annotated binding, a parameter, a result, a field, an element and an
assignment hand that type to the constructor.

Nine forms are held in the same way. A command that generates no code
runs each, as it did, and what the language says of each is not settled:

| What is written | Code | What the compiled lanes lack |
| --- | --- | --- |
| A function declared inside a body, generic or not, that reads a binding of the function around it, a parameter, a local or the binder of a pattern: `k: u32 = 5`, then `add: (i: u32): u32 = i + k` | `OAK-T0401` | A place for the environment: the function is a function of the unit (§9). A session and `oak prove` run it in the environment it was declared in. Whether a declared function may capture is not settled (`60-effects-allocation.md` §11). |
| A function literal that reads a binding of the function around it which holds a function value: `g := fn(): (u32) -> u32 = f`, with `f` a parameter | `OAK-T0401` | The same: the function lifted from the literal named a local of another function. A literal that reads a binding which holds no function is refused for every command (`60-effects-allocation.md` §11). |
| A method named in brackets after a value of a sum type that declares it: `s[weight](x)` | `OAK-T1104` | The call. A name in brackets is an index, and a sum type has no elements; the reading of the name as a method, which a session and `oak prove` keep, was never lowered. Whether it is a form is not settled (`10-syntax.md` §13). |
| A store into a value that has no name: the root of the store's place is a call, a conditional, a match, a block or a literal, and no step from it to the stored element or field selects through a span. `(flag ? a \| b)[i] = v`, `pick(a)[i] = v`, `make().n = v` | `OAK-T1106` | A binding for the store to reach: the value is held in a temporary, so the store would be made in a copy (§8). A session and `oak prove` store into the array a conditional selects, and into a copy of what a call returns. Whether the store is an error, a store into a copy, or a store into the place an arm names is not settled. |
| The name of a type where a value is evaluated or assigned: `P` on a line of its own, `x := P`, `take(P)`, `P == P`, `P = v`, for a declared record, a composition, a refinement, an interface, the alias `byte` and a type parameter. And a field of a record literal whose value is the spelling of a primitive type that no binding has, `{ q: u32 }` on a line of its own, which the checker reads as the type | `OAK-T1001` | A value: the checker keeps one environment for the names of a program, where a declaration of one of these types binds its name, and the interpreter evaluates the name to nothing. The name reached the C compiler as an identifier the program's C does not declare. The name of a sum type, of a generic type or of a primitive type where a value stands names nothing for every command (`OAK-T1001`). Whether the name of a type is an error there for every command, as those are, is not settled. |
| The name of a value where a type is written: of a local, a parameter, a binding of the package or a function. `y: x = 1` with `x: u32`, `use: (v: G): u32` with a binding `G`, an element `[2]x`, a type argument `Box[x]`, a payload, a result | `OAK-T1002` | A type: the checker reads the type of the value, through the same environment, and the backend spelled the annotation as the program wrote it, `oak_x y`, a type the program's C does not declare. A layout query is not refused: `size_of[x]()` asks the checker and every lane writes its answer. Whether the name of a value means its type where a type is written is not settled. |
| A type declared inside a body that the program names: by an identifier of its spelling anywhere but at the declaration, or, for a sum type, by a variant the checker typed as it | `OAK-C0303` | A place for the declaration: the C backend emits the types of a package ahead of its functions (§6c). A use reached the C compiler as an undeclared `oak_P`, and for a sum type ended the code generator in a panic. A type of a body that nothing names is not emitted, and its program builds. Whether a body may declare a type, where one is in scope, and whether it may share a name with a type of the package or of another body are not settled; the checker ends a record with its block and keeps a sum type for every body it checks afterwards. |
| A field accessor that no position gives a function type, where it is evaluated for nothing (`.name` on a line of its own, `_ = .name`, a field of a record that stands as a statement), where a match inspects it, and in a binding inferred from an array of accessors, `fs := [.a, .b]` | `OAK-T1005` | A function to lower the accessor to: it is a function of one declared struct, which a position of a function type names (`10-syntax.md` §12). The accessor reached the C compiler as a marker. A binding inferred from an accessor alone is refused for every command, with the same code. |
| A method the backend has no function for (§13): one whose receiver type is not the name of a declared type (`fn (v: []u8) total()`, a `[4]u8`, a `Box[u8]`, a function type, `()`); one that declares a type parameter; and one declared inside a body that a call names | `OAK-C0304` | The function. No call can name the first, since a method call is resolved for a value of a declared sum type (`10-syntax.md` §13), and the backend wrote a marker in its place. No instance of the second is made. The third is bound in the body's scope, where it hides a method the package declares for the receiver, and a session and `oak prove` call it; the backend wrote the call as a call of the package's function, so a build of a program that declares one called the package's method, and a build of a program that declares none stopped in the C compiler. Whether a method may be declared for a type that is no declared sum type, be generic, or stand inside a body is not settled. A method of a package for a named type that is no sum type, and a method of a body that no call names, are functions nothing calls: they build. |

Two calls are held in the same way, where the checker types them. Each
is a call the checker gives the meaning of a builtin and no compiled lane
lowers (`typechecker.BuiltinWithoutLowering`); a command that generates no
code evaluates the first, as it did:

| What is written | Code | What the compiled lanes lack |
| --- | --- | --- |
| A call the checker types as the constructor of `int`, `uint`, `ptr` or `uptr`: `y := uint(n)`, `x + uint(5)`. With no declaration of the name, and under a local, a parameter or the binder of an arm of that name, which leaves the call the type's for the checker (`83-modules.md` §3.4) | `OAK-T1105` | A conversion to the type. A binding of one of the four is declared at the target's width (§6a), and what the names lower to is not settled (road map decision Q4), so the C backend has no cast of their name. It wrote the call as a call of the name, for the C compiler to look up. With no declaration, and under a binding that holds a scalar, the C compiler stopped on a program `oak vet` had accepted. Under a binding that holds a function the built program called the function, where the checker, the interpreter and both decision procedures of `oak prove` read the conversion: `oak prove` decided a theorem that the built program contradicts. `x + uint(0)` built, because a rewrite removed the call before a backend read it (§16); it is refused with the others. A constructor of a stated width is a cast and is not refused: `u32(n)`, `byte(n)`, `rune(n)`. |
| `string(s)`, the constructor the checker types for an argument that is a string already | `OAK-T1105` | The identity. No lane lowers it, and the interpreter has no builtin of the name either: a theorem that reaches the call stays open, as it did. |

The diagnostic is at the callee and names it: the call is the builtin
constructor here, and the compiled lanes have no lowering for it. Its help
gives the two forms every lane builds: a literal under an annotation of
the type, `n: uint = 5`, and the constructor of the type of a stated width
that the target gives the name, `u32(...)` for `uint`. A value of a stated
width does not flow into a binding of the machine-sized type, so the
compiled lanes convert no `u32` that is no literal to a `uint`, as
before, when such a call stopped in the C compiler; road map decision Q4
says what the names lower to. Of the programs that built, the refusal
takes the identity, `x + uint(0)`. A call that has an error of its own is
told that and not this as well. Which of the two readings `uint(5)` has under a
binding of the name that holds a function is not settled (`83-modules.md`
§3.4): the compiled lanes run neither, and the lanes that generate no code
run the checker's.

Behind the refusal the C backend still fails closed: a call the checker
bound to a builtin that the emitter has no case for is written as a name
no generated C declares, `OAK_UNSUPPORTED_BUILTIN_CALL`, and never as the
callee was spelled. The emitter reads what a call is a call of from the
checker's binding, in one place (`codegen/callee.go`), where it used to
compare the callee's spelling with the builtins' names at each place that
needed to know; `codegen/callee_sites_test.go` holds its sources to that,
and `compiler/callee_binding_test.go` holds every name the checker gives a
meaning without a declaration, under every kind of declaration that can
take the name, to one reading by the checker, the interpreter and the
emitted C.

One call has no binding for the emitter to read: a call the checker did
not type. The checker checks the body of every arm of a match but one,
the arms it reports as never taken among them (`OAK-T0203`, `OAK-T0202`;
`35-pattern-analysis.md` §7.1), so a call in an arm that a match rules
out is bound like any other and is written as what it was bound to. The
one arm left is the arm of another instance: in an instance of a generic
function, the arm for a variant that the instance's indices exclude is
checked in the instance that has the variant, and in the instance that
excludes it nothing in it has a type or a binding. That arm is part of
the function a build is handed, and the C backend writes it, as code
that never runs:

```oak
Expr[T]: type =
  | Int: u32   => Expr[u32]
  | Flag: Bool => Expr[Bool]
  | Id: T      => Expr[T]

eval[T]: (e: Expr[T]): u32 = e ? .Int(k) => k + 2 | .Flag(b) => u32(7) | .Id(x) => 9
```

In `eval[u32]` the call `u32(7)` has no binding. A call in such an arm
is read by its spelling, which is all there is of the call, and is
written as it was before the backend read bindings. It is the builtin's
where the name is one the checker gives a meaning without a declaration
and a case of the backend takes the call: `u32(7)` or `len(v)` there
builds, and read by the binding alone it was a call of the name, on
which the C compiler stopped (`call to undeclared function
'oak_id_u32'`). It is a call of the name where no case takes it, and C
looks the name up: the name of a primitive type the lanes have no
lowering for, the name of a storage format, a float intrinsic, whose
operand has no recorded type there, and a builtin's name with other
arguments than the builtin takes. Beside a parameter of that name that
holds a function the program builds, as it did, and `uint(5)` there is
the parameter's call, where the same call in an arm the checker reads is
refused (`OAK-T1105`); without one the build stops in the C compiler.
Nothing else in that arm is checked either. What a lane writes for the
arm of an excluded variant in the instance that excludes it is **not
settled** (`35-pattern-analysis.md` §7.1), and the reading by spelling
goes when no lane is handed the arm, or when it is checked. Two kinds
of call carry no binding (`83-modules.md` §3.4): a call in a tree no
checker has typed yet, which only the passes before the checker read,
and a call in such an arm, which is the one a build hands the backend. A
call a pass writes behind the checker carries a binding like any other:
the rewrite of an operator that the program binds to a function writes
the call of the function the checker resolved the operator to, with that
function's binding (`10-syntax.md` §14). `compiler/callee_binding_test.go`
holds every call a build hands the backend to that: a call without a
binding stands in an arm of a match in an instance of a generic
function, and a call the rewrite of an operator wrote carries the binding
of the function the operator is bound to.

Three more are held in the same way, at the last gate of a compilation
held to the code generator: at the binding, in the `values` phase, once
its other gates have passed (`compiler/static_initializers.go`). The code
generator refused each when it came to the declaration, after `oak vet`
had accepted the program. The first is a rule of the specification and no
gap of a backend, and so is the third where an operation traps:

| What is written | Code | What the compiled lanes lack |
| --- | --- | --- |
| A top-level binding whose initializer is no compile-time constant (`60-effects-allocation.md` §10a): a read of a binding declared later, a call, an operator the program binds to a function (`c: Vec = p + q` with `operator(+) add`), an intrinsic, a variant of a sum type | `OAK-T0501` | An initializer to run: they run none before `main`. A command that generates no code runs the initializer when it loads the program, and reports the binding as a recorded assumption, a warning. The refusal is made with the checker's judgment, which is the code generator's, and which reads an operator the program binds as the call it is. `oak vet` accepted the program, with the warning, or with none for the operator. |
| A top-level binding without a written type whose checked type has no spelling for the lowering: `k := 42`, an `int` | `OAK-T0501` | A width for `int`, the type of an integer literal that no context gives one (§6a). A local of that type takes the backend's default; static storage is declared with a written type. A command that generates no code runs the program and reports nothing, as it did. Which type `int` lowers to is not settled. |
| A top-level binding whose constant initializer has no value (`60-effects-allocation.md` §10a). An operation that traps for its operands: `q: u32 = u32(7) / zero` with `zero: u32 = 0`, a remainder by a constant zero, a shift by a constant count of the width, a float truncated outside its target. A read of an earlier constant that is a string, a record, an array, a view of a list or a function: `second: string = first`. A value of `uint`, `uptr` or `ptr` read from an earlier binding, alone or under `&`, `\|` or `^`: `second: uint = first` | `OAK-T0501` | A value to write: static storage holds the value of its initializer, which the code generator evaluates (§8a). The first has none in the language. For the second, the lanes write a string, an aggregate and a function where the literal stands, and have no copy of an earlier one. For the third, a constant of the type: a binding of one of the three names is declared at the target's width, and an operator over it is recorded at that width, so those build; a value read from a binding keeps the type's own name, which the generated C does not declare, and the build stopped in the C compiler. A command that generates no code evaluates the initializer when it loads the program: it stops at one that traps and runs with the others. Whether the second should build is not settled, and the third goes with what the names lower to. |

The third is no second judgment beside the code generator's. The checker
judges the form of an initializer and evaluates none; the code generator
evaluates every initializer to write its value (§8a), and the gate asks
that evaluation (`codegen.FoldGlobals`) of the top-level bindings as the
generator is handed them, lowered. What it has no value for is refused in
the generator's words, one diagnostic for a binding, and what it has a
value for is what the emitter writes.

`oak vet` applies the restriction too (`115-tooling.md` §2), so a program it
accepts is not one `oak build` then refuses for one of these values. A check
that generates no code and does not ask for the restriction keeps them:
`Compilation.Check`, `oak prove`, the REPL, the language server. The checker
makes the decision with one switch, which the compilation sets for every
checker it makes from whether it is held to what the code generator lowers
(`compiler/value_types.go`, `typechecker.SetCompiledLaneChecks`).

Two lanes lower a record to its fields and do not need the first row. The
native lane linked by the Oak assembler alone (`oak build --link oak`) built
and ran a record flow into a declared shape before this restriction; it
lowers for the code generator, so it is held to the restriction now and
refuses the flow with the rest. The core/wasm32 lane (`91-wasm.md`) is not
held to it: it has its own admission, builds that flow, and refuses the
other rows in its own words. Both facts bear on the decision of
`20-types.md` §5.1. That native lane lowers only the functions `main`
reaches, so it also built a program whose one undetermined value, or whose
one use of a sum type with a const parameter, was in a function it left
out; held to the restriction, it refuses that program with the other
compiled lanes.

The rejection names its phase. A program whose only errors are these fails
the `values` phase; a type that a body declares is refused with the types
a compiled lane cannot lay out, in the `layout` phase (§6b). A program the language refuses fails `typecheck` for
every command, and for a compilation held to the code generator the list
carries these as well, in the order the checker found them. `oak vet`,
`oak build`, its `--emit-c` and `--native` forms and `oak run` print the
same lines for one program.

One binding is the exception: a variable of type `()` named `main` in the
root package. A build that links an executable starting at `main` reports
it as the entry point's `OAK-C0201` (§3a), which says what the author
meant, and not as `OAK-C0302`: a program with no other error fails the
`entry` phase, and a program that holds other values of this section fails
`values` for those, the entry point's error following when they are gone,
as every error of the `entry` phase does. A compilation that checks no
entry point reports the binding as `OAK-C0302`: `oak vet`, emitted C, an
object, a build that starts at a function of another name. One check or the
other therefore refuses it, and the help of `OAK-C0302` on a top-level
binding declared without a value spells the function as the entry point's
does.

A restriction goes when the lanes represent the value, or when the language
decides against it: `20-types.md` §5.1 holds the open decision for the
first two rows.

## 5c. Instances of indexed sum types

An instance of an indexed sum type (`30-adts-patterns.md` §9) excludes the
variants whose results do not unify with it: no value of `Expr[i64]` is a
`Flag` when `Flag` is declared to produce `Expr[Bool]`. The checker
decides which (`30-adts-patterns.md` §9.1), and a stage behind the checker
does not decide it again: it is handed the answer on the declaration of
the instance.

**What a stage is handed.** The declaration of an instance, under the
instance's symbol (`Expr_i64`), is the template's with its parameters
gone:

- every variant of the template, in the template's order, so a variant's
  tag is its tag in the template and in every other instance;
- each payload under the instance's arguments (§5), in the order the
  variant's result names the parameters ("The payload of a variant"
  below);
- no result: an instance has no parameters for a result to name;
- on each variant, `Excluded` (`ast.ADTVariant.Excluded`): true where no
  value of the instance is that variant.

`typechecker.VariantExcluded(symbol, variant)` is where the mark comes
from, and it is the judgment that refuses the construction (`OAK-T0302`)
and decides which arms a match needs, so the mark cannot say another
thing than the checker did. The three places that build an instance's
declaration set it: `specializedInstantiationDeclarations`
(`compiler/optimize.go`), which is what the native lowering and its
validator, the theorem decider (`ProofSpecializations`), the layout model
and the checker that validates a rewritten program are handed; the C
backend's own specialization (`codegen/mono.go`); and the Lean
extraction's (`codegen/lean/adt.go`). `compiler/indexed_instances_test.go`
holds the first, for every instance of the regression corpus and of the
generated programs (`internal/indexedsums`), to what the checker answers
when the program constructs the variant and when it matches it; the
other two have a test beside them.

**What the mark means.** A stage that considers the values of a type, a
prover that quantifies over a parameter or a validator that checks a
lowered body on every input, may leave the excluded variants out: a
match that omits their arms is exhaustive, and no program makes such a
value. Two things make that true and are part of the contract. Storage
declared without a value is refused where its zero value would be an
excluded variant (`OAK-T0303`, `30-adts-patterns.md` §9.2). And a value
that comes from outside Oak is trusted to be a value of its type. An
instance of a generic sum type is no boundary type: the checker refuses
it as the result of an extern function, in a span or a record an extern
writes, as borrowed or owned foreign memory and as an out-parameter
(`OAK-F0101`, `OAK-F0104`, `OAK-F0112`). The way left is the parameter of
an exported function, whose C caller is trusted with the variant as it is
with the tag of any sum type (`92-ffi.md` §2.3).

**What the mark does not claim.** It is false wherever the checker has
not decided that the variant is excluded: on a declaration the program
wrote, on an instance of a sum type that is not indexed, and for a symbol
the checker did not record. A domain that lacks a tag the type has is how
a false proof is made, so "not known" reads as "can be that variant", and
a reader that does not know the mark sees what it saw.

**The payload of a variant.** A variant's payload is a type expression
over the declaration's parameters, and which argument of the instance a
parameter stands for is the variant's own matter
(`30-adts-patterns.md` §9.4): the argument at the first place where the
variant's result names the parameter, and the argument at the
parameter's own place where the result does not name it. With
`Swap: A => Rel[B, A]`, `Rel_u8_i64` states an `i64` for `Swap`. That is
the type the checker gives a construction and an arm, so a backend lays
out what the program stores, and a decider quantifies over the values
the type has. `typechecker.ResultArgumentPlaces` is the rule, a function
of the declaration alone, and every place that writes a payload down
for an instance asks it: the three that build the declaration
(`typechecker.MovedPayloadArguments`), the checker when it records the
instances a payload names (`30-adts-patterns.md` §1a), when it looks
into the zero value of storage declared without one and when it looks
for a resource in a payload, the interpreter when it builds that zero
value, the API layouts, and `derive`.
`typechecker/payload_arguments_test.go` holds the rule to the checker's
equations for every variant of the instances it names, and
`compiler/indexed_instances_test.go` holds the declaration every stage
is handed to the type of a construction. The declaration stated each
payload under the arguments in the declaration's order: `Rel_u8_i64`
held a `u8` for `Swap`, a compiled lane stored 300 in it as 44 and read
past a payload shorter than the checker had typed it, and a decider
tried the `u8`s for a payload that is an `i64`.

**The layout of what compiled does not change.** A variant the instance
excludes keeps the payload the declaration's order gives it: no value
has it, and the union keeps its size. An excluded variant also keeps its
tag, its member of the payload union and its constructor in the emitted
C. So an instance that a compiled lane accepted is as large as before,
and `size_of`, the layout assertions and a C mirror of the union are
unaffected; the instances whose layout is another now are those the
compiled lanes were refused (`OAK-T0304`). `Expr[Bool]` therefore still holds
room for the `i64` of an `Int` it never is. Whether an instance may be
laid out without the payloads of the variants it excludes is not decided:
it would change the size and the alignment of such instances and what a
C header says of them.

**The checker reads the mark too.** The checker that validates a program
the canonical rewrite changed (§16) is handed the declarations of the
instances beside the templates. It takes a variant marked there as one
the type lacks, so a match the first check accepted without the arm is
accepted again. Before the mark the declaration carried the template's
results as they were written, `Flag: Bool => Expr[Bool]` inside
`Expr_i64`, and that checker refused it (`OAK-T0301`): a program with an
instance of an indexed sum type and one identity the rewrite removes
passed `oak vet` and did not build.

**A constructor names its instance.** The checker records, for every
constructor, the instance it was checked against, and a backend calls
that instance's constructor (§5). The record was written only where the
position expected an instance. A constructor that states its instance by
its own result, where no position types it (`30-adts-patterns.md` §9.3),
had none: the C backend wrote the constructor of the declaration, which
it never emits, and for the shorthand found an instance by the variant's
name among the declarations it had emitted, which is one instance only
while the program names no other. The record is written wherever the
checker gives a constructor an instance's type. Behind it the C backend
fails closed by name for either spelling: a constructor of a generic sum
type without a recorded instance is written as `OAK_UNRESOLVED_VARIANT`,
which the generated C never declares and the record of the emitter's
refusals counts. The qualified spelling wrote the constructor of the
declaration there, which stops the C compiler as well, under a name that
record did not know.

## 5d. A value of type `never`

`never` has no values, and `never <= T` flows in every expected position
"because no runtime value is produced" (`20-types.md` §2 and §3): a call
of a function that does not return is an argument, a field, an element, a
payload, a result, an arm, the value of a binding. A lane that writes the
program writes something where the value would stand, and what that is
depends on what the position expects, which the expression does not say.

**What the checker hands a lane.** Where the checker checks an expression
of type `never` against an expected type that is another, it records
that type with the expression (`typechecker/never_flow.go`,
`NeverFlow`): by the node, and by its position where a pass after the
check has made the node again. It does so in the one place every
expression is checked, so the record is there for an arm, an argument, a
field, an element, a payload, a result and an initializer alike, in an
instance of a generic function (whose positions are its own), in the
body of a function literal and of a function declared in a body, in an
arm that the match rules out (`35-pattern-analysis.md` §7.1) and in the
program that the inliner has expanded, which is the one that is checked.
Three positions hold a value and give the expression no expected type,
or not the one the position has in the end, and each records the flow
where its own check ends: the arm of a match that no position types
(`x := c ? stop() | p`), with the type the other arms give the match;
the argument of a method; and the argument of a generic function, with
its parameter's type under what the whole call binds.
The passes that run after the check keep each node's position: the
removal of an identity leaves the operand it keeps as it was, the
rewrite of a bound operator keeps its operands, and the lowering makes
each node again under its token.

**What the C backend writes.** An expression of type `never` that stands
where a value of type `T` is expected is

```c
( (void)( e ), __builtin_trap(), (T){0} )
```

the expression, for what it does before it fails to return; the trap of
a failed runtime check, the one that stands after an exhaustive match
(§15a), which ends the program with SIGTRAP on arm64 (exit status 133)
and SIGILL on x86-64 (132, `115-tooling.md`); and the zero of `T`, which
gives the C expression the type its position needs. No safe program
reaches the trap: a function whose result is `never` has a body of type
`never`, which is a call of such a function, a transfer of control, or a
match none of whose arms can be taken. The zero is never read. `T` is
spelled as the annotation of an inferred local of that type is (§6a): a
scalar, a float, `u128`, `Bool`, a refinement at its carrier, a record,
a sum type or an instance of one, an owned array, a view, a span, a
string, and a function value as the pointer type it is. A position that
expects `()` holds no value (§5b), and the expression stands there as it
is written. A type the backend has no spelling for is refused at the
expression, which the message quotes.

A member of an expression that has no C expression of its own, a match
on a sum type among them (§15), is held in a temporary before its
statement. One of type `never` is declared with the type its position
expects, and its arms are assigned as the arms of any match are. A
binding whose own type is `never` (`x := stop()`, or a binding of a match
whose arms are all ruled out and that no position types, `20-types.md`
§3.2) is declared as the carrier `oak_never`, an unsigned byte that is
never read as a value: nothing is stored in it but a value of type
`never`, and what an arm that the match rules out would give it is
evaluated and dropped. The carrier's typedef is written with the scalars
when a function of the package is declared to return `never` or the
emitted C names the carrier, so a program that names `never` nowhere and
holds such a binding is C.

**The other lanes.** The interpreter evaluates the expression and has no
value to place, so `oak prove` in both modes and the REPL need no record
and decide a theorem over a function that holds such a value as before.
The native lanes lower a call of a function declared to return `never`
by its declaration, without this record, and leave a body they do not
lower to the C backend, which writes it as above.

Found after the review (requests note, D69). The C backend wrote the
expression where the value would stand, as a value of the carrier, which
C converts to a scalar and to nothing else. `f: (k: u32): Pair = k > 100
? stop() | Pair { a: k, b: 0 }` was `( k > 100 ) ? oak_stop() :
((oak_Pair){ ... })`, and every build of a program `oak vet` accepts
stopped in the C compiler, for a record, a sum type, an array, a view or
a function value at an argument, an element, a payload, a result, an
arm, an assignment and a store. A match on a sum type whose value is
`never` had no type for its temporary, and the build stopped on "no
statement position". The typedef of the carrier was written by the
spelling of the package's functions alone, so a binding of type `never`
in a program without one stopped the C compiler on `oak_never`.

## 6. Records and structs

A binding declared without a value is the zero of its type in every
backend (`20-types.md` §12.2 relies on it: the zero must satisfy every
refinement the type carries). The C emitter never leaves storage
uninitialized — a value-less record local that read as stack garbage was
the one difference between the Go bit-level decider and its Oak twin
(`125-verification.md` §7) when the twin was first run.

**How the C emitter writes the zero.** One function writes it, for a
global and for a local alike (`codegen/codegen.go`, `zeroInitializer`), so
the two cannot be written differently:

| Storage of | Initializer |
| --- | --- |
| an atomic cell | `= 0` |
| an owned array | `= {0}`, which names the first element of its first element; `= { { } }` where a dimension has no elements, or 2^32 or more (§6d) |
| a scalable vector | `= OAK_SCALABLE_ZERO_U8`, a macro defined beside each typedef of the type (below) |
| a type whose C spelling is a scalar the function lists (the fixed-width integers, `f16`, `f32`, `f64`, `bf16`, `Bool`, `size_t`, `_Bool`), or a pointer | `= 0` |
| every other type | `= {0}` |

`{0}` is the zero of every C object that has a first scalar member, and of
a scalar (C99 6.7.8p11, p21). It is written for a struct, for a sum, whose
tag is its first member, for a view and a span, and for an instance of a
generic type; and also for the scalars the list does not name: `u128`, the
8-bit floats, a refinement of a scalar, which is a typedef of its base,
and the integers and floats of the `c` library other than `c.Size` and
`c.Bool`. A type the emitter has no case for therefore takes an
initializer that is right for it. A function type is `= 0`, the null
pointer; no checked program declares one without a value (`OAK-T0801`,
`10-syntax.md` §2).

Two functions used to decide it. A global asked the syntax of its
annotation and took `= 0` unless the type was an index expression,
`string`, or a name the program declares; a local asked the C spelling of
its type, as both do now. They parted on 25 kinds of type. A global of a
simd vector, which is a struct of its lanes, and a global of the type of a
sealed import (`83-modules.md` §6.3), which is a typedef of the package's
struct and has no declaration of its own, were `static u32x4 x = 0;`:
every build of a program `oak vet` accepts stopped in the C compiler
(`initializing 'u32x4' (aka 'struct oak_u32x4') with an expression of
incompatible type 'int'`), `--native` with the others, where the same
declaration as a local built; and a vector has no constant initializer
(`OAK-T0501`), so no program with a global of one built at all. On the
other 18 kinds the type is a scalar and both texts are zero. There the
global took the local's: a global of `u128`, `f8e4m3`, `f8e5m2`, `c.Char`,
`c.Int8`, `c.Int16`, `c.Int32`, `c.Int64`, `c.UInt8`, `c.UInt16`,
`c.UInt32`, `c.UInt64`, `c.Int`, `c.UInt`, `c.Long`, `c.ULong`, `c.Float`
or `c.Double` declared without a value was `= 0` and is `= {0}`. It is the
one text of a program that built before that moved. A local of a function
type declared without a value, which no checked program has, was the one
declaration the emitter wrote without an initializer.

**A scalable vector** (`93-simd.md` §4) is the one type the braces do not
serve. Its C type is a struct of lanes on a target without a scalable
extension, and a sizeless vector where the code is compiled for SVE or for
the RISC-V vector extension; C initializes a sizeless vector with neither
`{0}` nor `0` (`initializing 'oak_scalable_u8' (aka '__SVUint8_t') with an
expression of incompatible type 'int'`). One emitted declaration serves
every carrier, so it names a macro: `oak_scalable_u8 x =
OAK_SCALABLE_ZERO_U8;`, and in a realization the macro of its mode,
`oak_scalable_u8__sve x = OAK_SCALABLE_ZERO_U8__sve;`. The macro is
defined beside each typedef of the type: `svdup_n_u8(0)` for SVE,
`__riscv_vmv_v_x_u8m1(0, __riscv_vsetvlmax_e8m1())` for the vector
extension, `{0}` for the struct, and the baseline's macro where a mode's
types alias the baseline's. The definitions are written only into a unit
that declares a scalable vector without a value; every other unit has its
scalable types as they were. Before this the declaration was `= {0}` on
every carrier. A function dispatched to `sve` or `sve2` compiles its
realization for the feature on every AArch64 target whose C compiler has
`<arm_sve.h>`, and runs it only where the processor has the feature
(`93-simd.md` §6): a realization that declared such a local stopped every
build there, on a processor without SVE as on one with it, where the same
realization with the vector written out built. A unit built with `--cpu`
naming the extension stopped the same way.

What that paragraph rests on is of two kinds, and they are kept apart:

- A realization for `sve` and for `sve2` on an AArch64 processor without
  SVE: the program is built at two optimization levels and run
  (`compiler/zero_storage_test.go`, and a case of the corpus). The
  realization is compiled for the feature and the baseline runs. No
  realization has been run.
- The baseline where the build names SVE or the vector extension, and a
  realization for `rvv`: the emitted C is compiled to an object by a C
  compiler for `aarch64-linux-gnu` and for `riscv64-linux-gnu`, with and
  without the extension (`codegen/scalable_zero_test.go`, which needs
  `zig` on the path and is skipped without it). Nothing has been run on a
  processor with either extension.

The modes a function can be dispatched to are `sve` (the features `sve`
and `sve2`) and `rvv`; `crc` and `sha2` change no lowering. A test holds
that each mode defines the zeros of its scalable vectors beside its
typedefs, so that a mode added without them fails the test and not a
build.

A **record** is semantic product/shape information. It may be consumed entirely at compile time and therefore may have no runtime representation at all.

A **struct** selects a concrete product representation policy. Plain `struct` selects Oak's natural ordered policy; target primitive representations must still be known before numeric field offsets and total size are resolved.

The compiler therefore treats these states distinctly:

```text
semantic shape only
representation policy selected
representation resolved
```

The backend may lower only from a representation state sufficient for the operation it is performing. It must fail closed rather than fabricate offsets or sizes.

A record whose representation cannot be resolved does not reach a backend: a compilation that lowers for the code generator refuses it first, with `OAK-R0305` at the field that has no placement (`40-records.md` §6), and `oak vet` applies the same rule. The emitter's own refusal, a marker that stops the C compiler, stays behind that check as the backstop. A type too large for the target is refused in the same phase, with its own code (§6b).

Target layout computes sizes, alignment, padding and offsets from ordered struct fields plus explicit representation constraints. The backend must not derive representation field order from unordered maps.

FFI/wire/persisted layouts require explicit stable representation contracts rather than relying on incidental target ABI layout.

A shape constraint may be satisfied by concrete types with different layouts because shape satisfaction is about semantic members, not offsets. Specialization resolves field accesses against each concrete representation.

### 6a. The type of a local

A backend declares a local with the type the checker recorded for its
binding, never with a type read off the syntax of its initializer. The
lowering writes that type onto every binding the source left unannotated,
so the binding is emitted exactly as it would be with the annotation
written out:

| Binding | Declared as |
|---|---|
| `s := "hello"` | `string` |
| `r := u8_checked_u32(n)`, and `q := r` | `Result[u8, Overflow]` |
| `v := simd.splat_u8x16(b)` | `simd.U8x16` |
| `p := malloc(n)`, an extern binding that returns `c.Ptr` | `c.Ptr` |
| `f := flag ? { ...; inc } \| dec` | `(u8) -> u8` |
| `y := o` in an arm that narrowed `o: Option[u8]` to `.Some` | `Option[u8]` |
| `a := [x, y]` with `x, y: u8` | `[]u8`, a view of the literal's own storage |

An array, a view or a span of any of these is declared the same way. An
MMIO register handle has no type syntax (`arm64.` names instruction
functions only); its binding is declared with its representation, the
`u64` address.

**Refinements.** A value of a refinement is declared by the refinement's
name, `s := Slot(n)` as `Slot`, which a backend finds among the types of
the program and stores as the base (`20-types.md` §12). One refinement is
not spelled by its name: one the program declares under the name of a
builtin type, `uint: type = u64 where value > 5`. A call of the name
constructs the refinement, and where a type is written the name is the
builtin's, for the checker and for every stage that reads a type. So the
type of such a value is not its spelling, and it is declared with its
base: `y := uint(x)` as `u64`, the elements of `a := [uint(x), uint(x)]`
as `u64`, and so every type a backend spells from the checker's record of
an expression, a temporary of §15 among them. The lowering wrote the
refinement's name and the backend read the builtin: an inferred local of
the refinement above was declared `u32`, the elements of a list of
`u8: type = u16 where value > 5` were stored as bytes, every build cut the
value, and `oak prove` decided the theorem that says it is kept.

Which name spells a checked type is said in one place
(`typechecker.PrimitiveType.StorageSpelling`). The checker asks it where it
writes an annotation for the lowering, and the C backend where it spells a
type the checker recorded (`codegen.checkedTypeExpression`).
`compiler/type_spelling_sites_test.go` records every function of the
checker, the lowering, the compiler and the emitters that returns type
syntax for a checked type, with what it asks. Whether a type may take the
name of a builtin type at all is not settled (`20-types.md` §12).

**List literals.** A bare list literal reaches a backend as a typed one,
by the same rule: the lowering writes the shape of its checked type onto
every literal the checker left without one. The checker stamps the shape a
context gives a literal (`10-syntax.md` §2c). It leaves two literals bare.
One is in a context whose element type its stamp does not spell, an
instance of a generic sum type or a member of the `c` library:
`os: []Option[u8] = [x, y]`, `first([x, y])`. The other has no context,
and the checker types it as a view of its own storage: `a := [x, y]`,
`len([x, y])`, `[x, y][i]`. Whether that literal should have a type at all
is not settled (`10-syntax.md` §2c); the backend lowers the type the
checker gives it.

A view or span literal, `[]T{ x, y }` written or lowered, is a view over
an unnamed array. In a function body the array is a C99 compound literal
of the block that holds the literal, which is the scope of a binding
declared over it: `oak_view_u8 a = (oak_view_u8){ (u8[]){ x, y }, 2 };`.
At the top level it is a compound literal at file scope, which has static
storage duration, and the global holds its address and its length:
`static oak_view_u8 TABLE = { (u8[]){ 1, 2, 3 }, 3 };`, for
`TABLE := [u8(1), u8(2), u8(3)]`, `TABLE: []u8 = [1, 2, 3]` and a span
`BUF: [*]u8 = [1, 2, 3]` alike. A literal measured or indexed where it
stands is that view or, for `[N]T{ ... }`, the owned array's value.

The brace form `{ { x, y } }` initializes an owned array and nothing else.
The backend emitted it for every bare literal, and at the top level for
every literal, so a view declared over one had its pointer initialized
with the first element. The C compiler refuses that for most elements and
takes a constant zero for a null pointer: `a := [u8(0), u8(7)]` built, and
`a` was an empty view.

**Every body.** The lowering writes these for every body of the program,
and the body of a function literal is one. A backend lifts a literal to a
function of the program (§9), and that function's body is the literal's
as the lowering left it: its locals annotated, its list literals shaped,
and an index, a slice bound and the index of a store that is wider than
64 bits saturated before the sequence helper takes it (§8), as in the
body of a function. The annotation and the shape are written by the one
rule above in either: a local of a literal's body that holds a refinement
declared under the name of a builtin type is declared by the
refinement's base, and so are the elements of a list of them.

The lowering used to pass a literal through as it was written, so nothing
it does for a body was done for a literal's. A local whose type is
inferred there had no annotation and was declared `i32`, a backend's
default for a binding without one. With
`g := fn(q: i64): i64 { r := q; r + 1 }` the C was `i32 r = q;`:
`g(4294967337)` was 42 in every build, where `oak prove` in both modes
decides that it is 4294967338. An unsigned value at or above 2^31 was
compared as a negative one, a float lost its fraction, a 128-bit value
its high bits, and a local of a sum type, an array or a string stopped the
C compiler. A bare list literal was written as a brace initializer, and a
slice as a comment, which stopped it too. An index of 2^64 + 1 read
element 1, and a store through it wrote element 1, where the same body in
a function traps.

A literal that captures a local did not show any of this: the compiler
makes a function of such a literal before the lowering runs
(`60-effects-allocation.md` §11). By the time the lowering runs every
other construct that holds a body is a function of the program or a
statement the lowering has a case for: a method, a function of a module,
an instance of a generic function, a kernel in its host form
(`56-kernels.md` §2a), the setup, the threads and the check of a
concurrent test (`110-testing.md`), the functions a protocol is projected
into (`112-protocols.md`), and the statements a `defer`, an early `return`
and a `try` are rewritten into, in a function and in a literal alike. One
body stays as it is written: a generic function declared in a body, which
is lowered as its instances and which no lane emits (`20-types.md`
§11.2).

Two bindings carry no annotation into a backend:

- A binding of type `int`, the type of an integer literal with no context
  (`25-type-inference.md` §3a). The C backend declares it `i32` and refuses
  it at top level (`OAK-T0501`): which C type `int` lowers to is road map
  decision Q4. A compilation held to the code generator refuses the
  top-level binding before a backend runs (§5b), so `oak vet` says what a
  build says; it accepted `k := 42`, with no warning.
- A binding of a typed function literal, which is a function pointer of the
  literal's own signature (§9).

Two bindings never reach a backend. A compilation that lowers for the code
generator refuses a binding of `()` (`OAK-C0302`) and a binding of an
anonymous record shape (`OAK-T0901`) while it checks types (§5b), in every
form: a literal, a copy, the value of a conditional or of a match, an array
of either, a local or a global. The lowering spells both types all the
same, `()` and `{ a: u8, b: u8 }`, so the C backend, handed a tree that
was checked without that restriction, refuses the binding by its
annotation instead of declaring a `void`, or an `i32`, for the C compiler
to refuse.

### 6b. The largest type a compiled lane lays out

A compiled lane gives a size to every type a program names: the type of a
global, a local, a parameter or a result, a field, a payload, the element
of a view. The C backend spells each one in C, an owned array as a
structure around a C array ("Owned arrays as values", below), and a C
compiler has a largest type it lays out. A type over it used to reach the
user as the C compiler's error: `a: [65536][65536][65536][65536]u8` passed
`oak vet` and was clang's `array is too large (65536 elements)`.

A compilation that lowers for the code generator therefore refuses such a
type, after type checking and before any backend runs, with one error at
each declaration that writes one:

| Code | Rule |
| --- | --- |
| `OAK-R0306` | No type the program lays out is larger than the limit of the target it is built for: 4294967295 bytes (2^32 - 1) for a target with 32-bit pointers, 1152921504606846975 bytes (2^60 - 1) for a target with 64-bit pointers. The error gives the type, its size, the target and the limit: `the type [65536][65536][65536][65536]u8 is 18446744073709551616 bytes, and a type built for darwin/arm64 is at most 1152921504606846975 bytes`. |

**The limit is the C lane's.** The native lanes build beside the C backend
and leave to it what they do not lower, so they have it too. It is not a
rule of the language: the language does not say how large a type may be,
and whether it should is not settled. The two numbers are what the C
compilers Oak drives lay out, measured on 2026-11-30 with Apple clang
21.0.0 (clang-2100.1.1.101) for darwin/arm64 and with clang 21.1.8, the
one `zig cc` 0.16.0 runs, for linux/arm64, linux/riscv64, linux/amd64,
freestanding/arm and wasip1/wasm32:

- **32-bit pointers, 2^32 - 1 bytes:** the largest count the target's
  `size_t` holds. `[4294967295]u8` compiles; `[65536][65536]u8`, which is
  2^32 bytes, is `array is too large`. That is all clang refuses there. A
  structure whose members are each under 2^32 bytes and which is larger
  as a whole compiles, with a size that wrapped: `sizeof` of two members
  of 2^31 bytes and one byte is 1. The limit is what keeps such a record
  or tagged union from a build.
- **64-bit pointers, 2^60 - 1 bytes.** clang counts the size of a type in
  bits, in 64 of them. It refuses an array type of 2^61 bytes or more
  wherever one is written (`array is too large`), and a structure of 2^60
  bytes or more wherever it lays the structure out (`structure ... is too
  large, which exceeds maximum allowed size of 1152921504606846976 bytes`):
  as the type of a local, a parameter, a member or an object the program
  names, and under `sizeof`. An owned array is emitted as a structure, so
  the second bound is the one a program meets.
  `[1073741823][1073741825]u8`, which is 2^60 - 1 bytes, compiles as a
  local, a parameter, a global the program reads and the operand of
  `sizeof`; `[1073741824][1073741824]u8`, which is 2^60, compiles as none
  of them.

The number belongs to the C driver (`compiler/type_sizes.go`,
`typeSizeLimit`): a driver with a lower bound has to lower it there. GCC
documents `PTRDIFF_MAX` and was not measured.
`TestTypeSizeLimitIsTheCCompilers` compiles both sides of the 64-bit
boundary with the C compiler on `PATH`.

Between 2^60 and 2^61 bytes the C compiler says nothing about a structure
it never lays out: the type of a global the program does not name, of a
parameter of a function it does not emit, of the element of a view it does
not index. `big: [1073741824][1073741824]u8` builds while `main` leaves
`big` alone, and is the C compiler's error once `main` reads `big[0][0]`.
The limit holds for those as well: it is one number for a type, wherever
the type is written and whatever the rest of the program does with it.

**The size** is the one the placement rules give: `40-records.md` §6 and
§6a for a record, `92-ffi.md` §2.6 for a tagged union, the element's size
times the length for an owned array, and a pointer at the width of the
target's data model (§2a). It is counted without a bound. A size is a
product of lengths, 2^64 for the type above, and a count held in a machine
word wraps to a small number: before this rule the layout model placed
`[4611686018427387904]u32` as a field of 0 bytes, `size_of` of that type
answered 0, and a `static_assert` that the record around it and a `u8` is
4 bytes passed. A member the placement rules have no size for (a `string`,
a foreign `c` type) is left out of a record or a tagged union and counted
as one byte in an array. The error then says `at least`, and the count
refuses no type for a size it does not have.

**Where the rule applies.** One function decides it
(`layoutModel.oversize`, `compiler/type_sizes.go`), for:

- the type of a global and of a local, declared or inferred;
- the type of a parameter, a receiver and a result, of a function and of a
  function literal;
- a field of a record and a payload of a tagged union, declared or an
  instantiation of a template, and then the record or the union as a
  whole;
- the element of a view, a span, a `Buffer` or an owned array and the
  parameters and the result of a function type, inside any of those;
- the type of a `size_of`, `align_of` or `offset_of` query, which is
  `OAK-R0303` with the same sentence as its reason (`40-records.md` §6b).

An instance of a generic function is checked as the function it is, so a
type argument that reaches one of those positions is checked there. A type
that is over the limit only because it holds a record or a tagged union
that is over it is not reported beside that one: the cause is the
declaration of the inner type. A record over the limit is `OAK-R0306` and
not `OAK-R0305` (`40-records.md` §6).

`oak vet` applies the rule too (`115-tooling.md` §2), with the limit of the
host, the target it checks for. A check that generates no code keeps a
program that declares such a type: `Compilation.Check`, `oak prove`, the
REPL, the language server. The interpreter lays nothing out; it makes a
value when it evaluates one. `oak build --link oak` lowers for the code
generator and is held to the rule. The core/wasm32 lane (`91-wasm.md`) is
not, as in §5b.

Three things the rule leaves as they were:

- **A 64-bit target has two bounds.** The layout model counts in a `u32`
  (`40-records.md` §6): a field of a record and a layout builtin stop at
  4294967295 bytes (`OAK-R0305`, `OAK-R0303`), while a global, a local, a
  parameter and a payload above that are laid out by the C compiler and
  build. One bound is either the lower one for every type, or a layout
  model that counts in the target's size type with `size_of`, `align_of`
  and `offset_of` that return it. That is not decided.
- **The number of elements.** A view and a span hold their length in a
  `u32` (`40-records.md` §6b), and a length that a const parameter binds
  or a fold computes is refused above the `u32` range (`20-types.md`
  §11.0). A literal length above it is not refused by the language or by
  this rule, which bounds bytes: `[4294967296]u8` is under the limit of a
  64-bit target. §6d says what the compiled lanes do with such an array.
- **What a process can hold.** A type under the limit can be larger than
  the stack it is declared on, or than what the platform loads. On
  darwin/arm64 a local of 1 GiB that the program reads ends the process
  with a stack fault, and a global of 2 GiB or more builds and is not
  loaded; both are seen at `--opt 0`, because at the default level the C
  compiler removes an object it can show unused. Nothing checks that a
  local fits its stack or that a global can be loaded.

The rule changes with the limit: when another driver sets it, or when the
language decides a size of its own.

### 6c. The order of type definitions

C needs a struct's members where a value of it is stored or read, and
only its tag where it is pointed at. The C backend defines the program's
records and sums in dependency order (`emitTypesInDependencyOrder`,
`codegen/mono.go`): a record once every type its fields store is defined,
to a fixpoint, and then each sum after the sums its payloads store. Every
record therefore precedes every sum.

A field or a payload that names a type without storing it is not part of
that order: a view, a span and a `Buffer` hold a pointer to their element,
and a function type names its operands (`40-records.md` §13a). The type
named may be the one being defined, one defined later, or a sum named from
a record. For a record or a sum that is not yet defined the backend
writes, in this order (`codegen/forward.go`):

1. `typedef struct oak_T oak_T;`, once, where the first container of `T`
   or function type over `T` is needed;
2. the container's own struct, which holds the pointer;
3. the definition of `T`, where the dependency order reaches it, opened as
   `struct oak_T {` because the typedef name is already declared (C99, the
   dialect of §2b, has no second typedef of one name);
4. the container's accessors, which copy an element out or step a pointer
   by the element's size, directly after that definition.

A function pointer over `T` needs step 1 alone: a declarator may name an
incomplete type, and every call is emitted after every definition. A
program in which no type is reached before its definition has none of
this, and its C is what it was.

### 6d. The length of an array in a compiled lane

A compiled lane holds a length in a `u32`: `len` returns one, and a view
or a span is a pointer and a `u32` (`40-records.md` §6b). An owned array
can have more elements than a `u32` counts and still be under the size
limit of a target with 64-bit pointers (§6b): `[4294967296]u8` is 4 GiB.
On a target with 32-bit pointers every such array is over the limit, and
§6b reports it where it is declared.

**What the lanes do with such an array.** They lay it out, give it its zero
value, index it with a `u32` or a `u64`, copy it, compare it, pass it, and
take a slice of fewer than 2^32 elements between bounds: a program that
wrote the last element of a 4294967297-element local through a `u64` index
read it back. The zero value asks one thing of the C backend. It writes
`{0}` for a value-less array, which names the first element, and the C
compiler counts the elements of an initializer in 32 bits: for
4294967296 of them `{0}` was clang's `initializer for aggregate with no
elements requires explicit braces`, while 4294967297 built. An array with
a dimension of 2^32 or more elements therefore takes the empty braces that
a zero-length array already took, which zero every member whatever the
count (`codegen/arrays.go`, `zeroArrayInitializer`). So does an array with
a dimension of no elements that is not its first. `rows: [2][0]u8` was
`= {0}`, which names the first element of the first element, and there is
none: the same words of the C compiler, for a global and for a local, in
every build, where the array written out (`[[], []]`) built. The empty
braces were written for a first dimension of no elements alone. No other
type reaches an array of no elements first: a record with a field of no
elements, or of 2^32 or more, has no layout (`OAK-R0305`), and the first
member of a sum is its tag. The native lane does
none of this itself: it counts an array in 32 bits, and a function that
names an array of 2^32 or more elements is left to the C backend
(`94-assembler.md` §9, "Bounds on what is laid out").

**What they cannot do** is hold its length. The four expressions below
used to build, with the count modulo 2^32 where the length belongs: for
`a: [4294967297]u8`, `len(a)` was 1, with a C compiler warning about the
constant, and `a[:]` was a view of one element, with no warning. A
compilation that lowers for the code generator refuses them, after type
checking and before any backend runs, with one error at each:

| Code | Rule |
| --- | --- |
| `OAK-R0307` | No expression takes, as a `u32`, a length that is known when the program is compiled to be more than 4294967295: `len(a)`, `view(&a)` and `span(&a)` of an owned array of that many elements, and a slice of one whose bounds are omitted or literal and leave that many (`a[:]`, `a[1:]`). The error gives the type, the count and where the `u32` is: `len of [4294967296]u8 is 4294967296, and a compiled lane returns it as a u32, which holds at most 4294967295`. |

`oak vet` applies the rule too (`115-tooling.md` §2). A check that
generates no code does not: `Compilation.Check`, `oak prove`, the REPL,
the language server. The interpreter builds no value of more than 2^24
elements (`125-verification.md` §4.3), so it has no such array to measure;
what it is asked of a smaller one is unchanged. One function decides the
rule (`checkArrayLengths`, `compiler/array_lengths.go`), from the type the
checker recorded for the operand, so an instance of a generic function is
checked as the function it is.

**Not refused: a slice with a bound computed at run time.** Its length is
not known when the program is compiled, and most such slices fit. The
slice helper checks `low <= high <= length` and then stores `high - low`
in the view's `u32`, so a slice of 2^32 or more elements of such an array
is a view of that count modulo 2^32: shorter than was asked for, and
within the array. Trapping there is one more compare in the helper every
slice calls. It is left with the question below.

**Not settled: whether a length is a `u32`** in the language
(`20-types.md` §11.0, road map Q29). This section restricts the compiled
lanes and decides nothing about it. If a length is a `u32`, the arrays of
this section are not types and the rule has nothing left to refuse. If it
is not, `len`, a view and a span need a wider count before the rule can
go.

## 7. Integer semantics

Backend operations must implement Oak's specified fixed-width behavior exactly.

C undefined/implementation-defined behavior must not leak into safe Oak semantics. Code generation may need unsigned operations, explicit casts, intrinsics, checks, or helper routines to preserve Oak's rules.

The formal specification of overflow/division/shifts/conversions must precede relying on them for verification.

**An operator over literals.** An operator whose operands are literals alone has the type its context gives the literals (`25-type-inference.md` §3a) and the value the operator has at that type (`20-types.md` §11.1): it wraps there, and a division or a remainder by zero traps where it is evaluated, since the checker accepts a literal zero divisor. Nothing of it is left for the C compiler to compute where C's result is another, or none. In a function the C backend writes:

- an arithmetic operator (`+ - * / %`), and a minus over more than one literal, as the constant the interpreter gives it at the checker's type: `255 + 1` beside a `u8` is `((u8)(0))`, `-(3 - 2)` beside a `u8` is `((u8)(255))`, `-(-127 - 1)` beside an `i8` is `((i8)(-128))`;
- where it has no such constant, the total helper of the operator at that type, as for typed operands: an operation that traps (`7 / 0` is `oak_div_u32( 7, 0 )`, so the program stops in Oak's trap), one over an operand that traps, and one at `u128`, whose constants the fold does not spell;
- a shift as its checked helper, as for typed operands;
- a complement as C's `~` over the literal converted to its type, with the result narrowed back to that type, `((u32)~((u32)( 4294967295 )))`, because C complements an `int` or a `long` to a negative number; a complement is written so over every operand (below);
- one literal under a minus as C's own minus, whose result is the value the checker held to the range of the literal's type.

What stays C's own operator between literals is a comparison and a bitwise `&`, `|` or `^`, whose operands are then values of C types that hold them and are not negative, and float arithmetic (§7a). A top-level initializer is evaluated whole (§8a).

Until 2026-12-03 the second and the fourth were C's own operators and a minus over literals was C's minus over the folded operand (`docs/notes/library-language-requests-2026-11.md`, D53). `7 / 0` in a function was `( 7 / 0 )`, undefined behavior in the emitted C: the built program gave one value at `--opt 0` and another, or none, at the default level, where the native lane trapped and the provers said the body traps. `-(3 - 2) > u8(0)` and `-(-127 - 1) < i8(0)` were false in the built program and true natively, with both theorems decided, and the negation of the least `i32` or `i64` overflowed in C. `u32(0) == ^4294967295` was false. Of 721 generated bodies of operators over literals, 206 were undefined behavior in the emitted C (two optimization levels that differ, or a report of the sanitizer), 35 gave another value than the language's on the C lane at every level, and for 59 a prover decided a theorem that a built program contradicted; with operands that are constants of the package or locals every one was right, since those went through the helpers. Built as above, the 698 of them that the checker accepts have the language's value or trap on every lane, at every optimization level and under the sanitizers, and the C compiler prints nothing for them; the other 23 are refused by the checker, six of them as literals past `int` that no context types (`25-type-inference.md` §3a).

**An operator is applied at the type the checker recorded for it.** The checker records, for each operator over machine integers, the type it is applied at, and every lane computes the operator there. That type is not always the type C gives the operand as the backend writes it. A conditional that stands where a type is expected has each arm checked against that type (`20-types.md` §3.1), and the checker passes the type a position expects of a prefix, an arithmetic or a bitwise operator down to the operator's operands; a conditional of expression arms is written as C's `?:`, which C types as its arms. So `^(c ? n | m)` with `n, m: u32`, where a `u64` is expected, is the complement of a `u64` to the checker, and its operand is a `u32` to C. The C backend writes:

- `+ - * / %`, the shifts and the minus as calls of the total helper of the recorded type (`oak_add_u64`, `oak_shl_u64`, `oak_neg_i32`). C converts each argument to the helper's parameter type, and that conversion is the language's widening: zeros above an unsigned value, the sign above a signed one (`20-types.md` §11.1).
- The complement, which has no helper, as `((T)~((T)( x )))`, `T` the recorded type: the operand is converted to it first, and the result is narrowed to it, since C promotes a `u8` or a `u16` to `int` and reads a literal as an `int` or a `long`. The checker records a type for every complement it accepts; without one the backend does not take the operand's, and writes `OAK_UNSUPPORTED_COMPLEMENT`, which the generated C never declares and the record of the emitter's refusals counts, as it writes `OAK_UNSUPPORTED_SHIFT` for a shift without a recorded width.
- `&`, `|` and `^` between two operands as C's own operators, at the types C gives the operands. The operands are unsigned and of one checked type (`10-syntax.md` §3b), so no bit above the narrower C type is set in either, and the operator sets none: its value at C's type is its value at the recorded type. Whatever reads that value at a width converts it first: a helper's parameter, a declarator, a return, the complement.
- The comparisons as C's own operators. An operand narrower than the type the comparison is recorded at is converted to it where the conversion keeps every value, and the value of a comparison does not depend on a width that holds both operands.

`codegen/operator_width_test.go` finds every prefix and infix operator the parser reads and requires each in a table that says which of these it is; an operator added to the language without an entry fails it, and for the first two kinds it reads the C of the operator over a conditional of narrower arms at every pair of types.

Until 2026-12-04 the complement was C's `~` over its operand as C types it, narrowed back at `u8` and `u16` and over literals alone (`docs/notes/library-language-requests-2026-11.md`, D62). `plain: (c: Bool, n: u32, m: u32): u64 = ^(c ? n | m)` gave 5 for `plain(true, 4294967290, 3)` from `oak build` at every level, under the sanitizers and from `oak run`, and 18446744069414584325 natively and in a session, with the theorem that it is the second decided by both provers. Of 8,084 generated rows (every operator that has a width, over a conditional, a pattern match, a generic call, a literal, a field, an element, a local and a name, at every pair of a narrower and a wider type, in every position that expects a type, in a constant initializer and over the payload a `try` binds), the checker accepts 5,947 and `oak vet` 5,937. On the C lanes 48 of them were not at the type the checker records, every one a complement over a conditional of expression arms, alone or under a bitwise operator: 23 recorded at `u64` over `u32` arms and 25 at `u128` over `u32` or `u64` arms, on which the native build was wrong with them, since it leaves `u128` to the C it links. At the narrower records the old form was right: C complemented an `int`, and the result was narrowed or was extended by its sign to the bits the wider type has. The minus, the arithmetic operators, the shifts, the bitwise operators and the comparisons were at the record on every row, and so were the rows over statement arms and pattern matches, which the backend holds in a temporary of the checker's type. Written as above, every row is at the record on the C lane at three optimization levels, under the sanitizers and from `oak run`, and natively on all but 13 that the native lane refuses.

What the checker is to record is not said here. That the type a position expects of an operator's value is expected of the operator's operands is the checker's rule today and no chapter's: under a `u64`, `^(c ? n | m)` is the complement of 64 bits and `^n` of 32, since a name has its own type, and `(c ? n | m) + m` is a `u64` sum where `m + (c ? n | m)` is a `u32` sum, since the left operand types the right (`docs/notes/library-language-requests-2026-11.md`, D62).

### 7a. Floating-point semantics

The same rule governs floating point (`20-types.md` §11.3): the backend realizes IEEE 754 round-to-nearest-even with subnormals, never reassociates, distributes, or contracts, and never enables a fast-math mode. The C backend emits `#pragma STDC FP_CONTRACT OFF` at the top of every translation unit that uses floating point (under clang, which honors the standard pragma; gcc does not implement it and never contracts in strict ISO mode, which every driver selects with `-std=c99`, §2b), spells `f32`/`f64` as `float`/`double`, emits literals as exact hexadecimal floating constants of the checked width so the C compiler performs no decimal conversion of its own, keeps `+ - * /` and comparisons as the plain C operators with every operation parenthesized so C's grouping is Oak's parse tree (`20-types.md` §11.3.3), requires `FLT_EVAL_METHOD == 0` of the target (the emitted unit fails to compile on a target that evaluates in excess precision, such as x87, rather than silently changing results), and lowers intrinsics to the correctly rounded C99 `<math.h>` functions (with its own helpers for the IEEE 754-2019 `min`/`max` and `totalOrder`). Every driver passes `-ffp-contract=off` (§2b) and links `-lm`; `-ffast-math`, `-Ofast`, `-ffinite-math-only`, and `-fno-signed-zeros` are never passed. Out-of-range float-to-integer conversions lower to range-checked helpers that trap, saturate, or report, never to C's undefined cast. The "no hidden runtime" rule of §3 extends to numeric semantics: the written expression is the executed expression.

## 8. Bounds

When the compiler proves an index/range safe, a backend may eliminate the corresponding dynamic check.

When safety is not proved, safe Oak must retain a defined check/failure path rather than compile to out-of-bounds undefined behavior.

A record element read through a span or view (`s[i].field`) selects the
element in place behind the checked index; the C backend never returns a
record element by value from a helper, so a large state record behind a
span is read at the cost of the field, not the record
(`50-borrowing.md` §8e). The same holds for an aggregate element of an
owned array — a row of a `[N][M]T` grid, a record of a `[N]R` table: an
unproven `a[i][j]` or `a[i].f` bounds-checks the index and selects the
element in place (`a.v[ oak_lv_idx(i, N) ]`). Scalar elements use
the private `oak_0index` macro, which checks the index once. Its
digit-prefixed suffix keeps the C name `oak_index` available to an Oak
function named `index`.

The helpers take an index and a bound as 64-bit numbers. An index, a slice
bound, a bound of `subslice` and the index of a store whose type is wider
than 64 bits is saturated to the largest 64-bit number before a helper
takes it (`u64_saturating_u128`), by the lowering, so it is out of bounds
wherever its value is: no sequence is that long. Cut to its low 64 bits
instead, an index of 2^64 + 1 is 1 and passes the check. The lowering
writes the saturation in every body, a function literal's among them
(§6a).

The thing indexed, sliced, measured or stored through need not be a name.
Where the emitter cannot read the container off the way the expression is
written (a conditional, a match or a block, a call through a function
value, a string literal), it is the container of the type the checker gave
the expression, spelled as a declaration of that type spells it, an
element that is a function type or an instance of a generic sum included.
It is evaluated once and in the order of §15, with the statements of its
arms before the access: `(flag ? { view(&a) } | { view(&b) })[i]`,
`len(flag ? s | t)`, `(flag ? fs | gs)[0](x)`. Before this such an access
was written as a name the C compiler stops on
(`OAK_UNSUPPORTED_INDEX_TARGET`, `OAK_UNSUPPORTED_LEN_TARGET`) for a
program `oak vet` accepts.

The root of a store's place need not be a name either. Where a step of
the place selects through a span, the store reaches the span's storage
whatever holds the span, and the root is held in a temporary before the
store: `(flag ? { span(&a) } | { span(&b) })[i] = v`, `rest(s)[i].n = v`,
and `hold(s).items[i] = v` for a record that holds a span. Such a store
was written as `OAK_UNSUPPORTED_STORE_TARGET` or `OAK_UNSUPPORTED_LVALUE`.

Where no step does, the root is an owned array or a record held by value,
and the store would be made in a temporary that no binding reaches:
`pick(a)[i] = v`, `make().n = v`, `(flag ? a | b)[i] = v`. What such a
store means is not decided. The interpreter and the provers store into
the array a conditional selects and into a copy of what a call returns; a
store into the temporary would make `oak prove` decide a theorem that is
false of the built program. Until it is decided the store is refused where
code is generated (`OAK-T1106`, §5b), a session and `oak prove` run it as
they did, and the emitter leaves such a root where it is written, so that
a tree checked without the refusal stops in the C compiler and never
stores into a copy.

A row stored at an index the checker did not prove,
`grid[i] = [10, 11, 12]`, is one argument of the checked store: the
literal is parenthesized, as for `oak_0index`, because the braces of a
compound literal do not group its commas for the preprocessor.

## 8a. Constant globals

A top-level scalar binding (a fixed-width integer, float, or `Bool`) with a
constant initializer that no statement assigns, index-assigns, borrows
(`span(&g)`, `view(&g)`), or addresses anywhere in the program is emitted
as a C constant, `static const u64 page_size = 16384;`, never as a mutable
static: the C compiler then folds it, so `pa / page_size` is a shift and
`pa % page_size` a mask, where a mutable static would be a hardware
division (the OS pilot's R2). A global some statement writes stays a
mutable `static`, as does a global placed in a section
(`65-machine-memory.md`) and a measured constant (`60-effects-allocation.md`
§10b), which the load-time initializer `oak_measured_init` writes once
from the weak hook `oak_measured_value` after checking the declared
range; owned arrays and records keep their storage.

**The initializer of a global is evaluated by the compiler, and never by
the C compiler** (`60-effects-allocation.md` §10a). A scalar the program
wrote as one literal, or as a literal under one minus sign, is emitted as
that literal: `200`, `-( 128 )`, `((f32)0x1.8p+00f)`. A constructor of a
fixed-width integer type over such an integer literal is emitted as the
conversion it is, which is exact: `u32(2048)` is `((u32)( 2048 ))`. It is
that conversion where the checker resolved the call to the builtin, and not
by its spelling: the construction of a refinement that is named like a
builtin type is evaluated, so that its predicate is asked, and written at
its base (with `u8: type = u16 where value < 300`, `u8(257)` is
`((u16)(257))` and `u8(300)` is refused, `60-effects-allocation.md` §10a).
Every other scalar, in a binding of a scalar, in a field of a record or in
an element of an array or of a view of a list, is evaluated by the
interpreter at the types the checker recorded, and emitted as the literal
of its value: `(u32(0xFFFF) << 16) | u32(0xFFFF)` is `((u32)(4294967295))`
(R5), `u128(u8(200) + u8(100))` is the two words of 44, `((((u128)0ULL) <<
64) | 44ULL)`, a float is its hexadecimal literal and a `Bool` is
`oak_Bool_True` or `oak_Bool_False`. A folded integer is written with the
fixed-width type the checker gives the scalar (`int` with C's own, which
has its width on every target), and the C compiler converts it to the
binding's as the language does. A `&`, `|` or `^` of literals, for which
the checker records no type, is written as the plain literal of its value.

One evaluation (`codegen.FoldGlobals`, `codegen/global_folds.go`) reads
the bindings in the order of the file and binds each that an initializer
reads for the initializers after it; a binding whose every scalar is
written as the program wrote it, and that no initializer reads, a table,
is not evaluated at all. The last gate of the compilation asks it, and refuses a binding
it has no value for (§5b); the emitter asks it again and writes what it
recorded. Before this an initializer was evaluated only when it held a
conversion or a read of a constant, or an operator of one of eight integer
types or `Bool`, and everything else was a C constant expression: an
operator or a constructor of a `u128` binding, a comparison at `u128`, a
float operation, a constructor over a constructor. C promotes a narrow operand
to `int`, so a narrower operation under a `u128` constructor had C's value
and not the language's (`20-types.md` §11.1): `u128(u8(200) + u8(100))`
was 300 in every built program, 44 for the initializers after it, which
read the interpreter's value, 44 for the native lane, which reads a
constant through the interpreter, and 44 for `oak prove`.

## 8b. String literals

Each distinct string literal is emitted as one static constant byte array
and is used by that array's address and the literal's length. The array
holds the bytes the scanner decoded (`10-syntax.md` §2a), in order, and then
one NUL, which the length does not count and which ends the C string that
`c.String` makes of a literal (`92-ffi.md` §2.5.3). The C backend writes the
array's bound and spells each byte as a number, the way a `text_literal`
array is spelled, so `"éa"` is

```c
static const u8 str_lit_0[4] = { 195, 169, 97, 0 };
```

The bytes are never spelled as a C string literal, because the C lexer
would read them and what it reads depends on what follows and on the
dialect. `??!` is a trigraph, one character, in the ISO dialects before
C23, and `oak build` compiles with one (`-std=c99`). A hexadecimal escape
has no length limit: `"\x01"` before `2` is the one byte `0x12`, and
`"\xc3\xa9"` before `a` is an error in clang and, with a warning, one
truncated byte in GCC. Either leaves the array shorter than the length its
uses carry, so a read of the literal runs past the array's end. As numbers
with a written bound, the array has the literal's length and its bytes
whatever the dialect.

Where C accepts only a string literal — the source file name a trap helper
prints, and the file of a `#line` directive (§10) — the backend writes the
name's bytes as they are, except the ones that cannot stand for themselves:
`\"`, `\\` and `\?` for those three characters, and `\a`, `\b`, `\f`,
`\n`, `\r`, `\t` and `\v` for the control characters C names. Escaping each
`?` leaves no `??` to begin a trigraph. It writes no numeric escape: a
hexadecimal one has no length limit, and clang 23 rejects every numeric
escape in the file name of a `#line` directive.

## 9. Function values/closures

A plain function value may lower to a function pointer.

A function-typed record field (`Step: type = struct { run: (u32) -> u32
effects { } }`) is a plain function pointer member, pointer-sized and
pointer-aligned on the recorded LP64 target model and asserted like every
other field; a record literal stores the named function's C symbol. No
closure environment is ever stored (ml F4, the captured step).

A function-typed payload of a sum (`Fn: type = | Apply: (u8) -> u8 |
Skip`) is the same pointer as a member of the payload union. The
constructor takes it, a match arm binds it, and the arm calls it through
the binder.

A function type that is an **element** has no name to write a declarator
around. An owned array stores its elements, a view and a span point at
them, their helpers return and take one, and a variadic parameter collects
its arguments in a view: `fs: [2](i32) -> i32 = [inc, dec]`,
`steps: [](u8) -> u8`, `rest: ...(u8) -> u8`. There the element is spelled
by a typedef of the same pointer, written once at file scope the first time
it is needed (`codegen/function_types.go`):

```c
typedef u8 (*oak_0fnptr_u8_to_u8)(u8);
typedef struct oak_arr_oak_0fnptr_u8_to_u8_2 { oak_0fnptr_u8_to_u8 v[ 2 ]; } oak_arr_oak_0fnptr_u8_to_u8_2;
```

The name is `fnptr`, the C spellings of the parameters, `to` and the C
spelling of the result, made a fragment as an element's is ("Container
names", below), behind `oak_0`: a digit where an Oak name would start, so
no function or type of a program is spelled like it. Two function types
share the name exactly when their operands have the same C types. An
operand that is itself a function type is named the same way, and a record
or a sum among the operands that is defined further down is named ahead of
its definition (§6c). The containers are named after the typedef as after
any element. A function type that has a declarator keeps it, as a
parameter, a local, a field and a payload, so the C of a program with no
function-typed element or result is what it was; the two spellings are one
C type, and a value passes between them unconverted. Before this an element
of function type was spelled `void`, and a program that had one stopped in
the C compiler.

A function type as the **result** of a function stands without a declarator
of its own as well: a result is written as a word ahead of the function's
name, and a declarator for it would have to hold the whole function
(`u8 (*oak_pick( u8 x ))( u8 )`). The result takes the name of the same
pointer type, in the prototype, the definition, the header and the
trampoline, dispatch and export wrappers:

```c
typedef u8 (*oak_0fnptr_u8_to_u8)(u8);
oak_0fnptr_u8_to_u8 oak_pick( u8 x );
```

It was spelled `void`: `pick: (x: u8): (u8) -> u8` passed `oak vet`, and
every call the source inliner did not remove (`pick(x)(y)`, a result passed
on, a function that returns what a field or an element holds) stopped in
the C compiler. A temporary that holds a function value, which the pass of
§15 makes for a call or a match whose value is called or passed where it
stands, is declared with the pointer's declarator, `u8 (*oak__seq_0)(u8)`;
a match on a sum type in that position had no declaration to take, and the
build stopped with a message that had no code.

A function **declared inside a body** (`10-syntax.md` §3) is a function of
the unit. The emitter adds each such declaration to the functions it reads,
under a name of its own, `0local_<n>` in the order the declarations are
met, which is `oak_0local_<n>` in C: it has a prototype and a definition
with the others, and what the emitter collects from a function before it
writes one (its strings, its types, its helpers) is collected from it. The
name the program wrote is in scope from the declaration to the end of its
block and inside the function; while it is, a call of the name and the name
as a value are the emitter's symbol, and a function of the package with the
same name is hidden. Nothing is written where the declaration stands. Such
a function reads no binding of the function around it
(`60-effects-allocation.md` §11), so it has no environment. The statement
used to have no case in the emitter, which wrote a comment in its place:
the call was an undeclared name in the C compiler, and with a function of
the package under the same name it was a call of that function, in a
program that built. An extern binding declared inside a body is a function
of the unit the same way: its foreign declaration is written with the
unit's (`92-ffi.md` §2.3), and a call of the name is a call of the C
symbol.

An instance of a generic function that reads the body it is declared in
is a function declared inside that body (`20-types.md` §11.2): the checker
places it after its template, and the emitter makes a function of the
unit of it like any other. The template itself emits nothing, and no pass
of the emitter reads it: the types its signature and its body write are
no types of the program, a function or a type it declares is declared by
no lane, a binding of the package it assigns is a constant where nothing
else assigns it (§8a), and the helpers and headers it would need are
written for its instances. The passes used to read the declaration. The
one that collects the types the program writes took `[2]T` in the
signature of a generic function of a body for an array type and defined
it over `oak_T`, which nothing declares, and the one that finds the
functions declared in bodies entered the template and made a function of
the unit of a function declared there: `oak vet` accepted both programs
and the C compiler stopped on `unknown type name 'oak_T'`, the first
with instances as without.

A capturing closure requires an explicit environment representation whose storage lifetime has been established by ownership/effect analysis.

The backend may not silently heap-promote escaping captures.

A typed function literal (`10-syntax.md` §3c) is **lifted**: the backend
emits it as a top-level C function, spliced after the forward declarations
and before the first definition, and the expression is that function's
name. The lifted function is named `oak_0lit_<n>` in emission order — a
name beginning with a digit, which no Oak identifier can, so it never
collides with a program function. A binding inferred from a literal
(`inc := fn(x: u32): u32 = ...`) is a function pointer of the literal's own
signature. Nested literals are lifted while the outer body is emitted, so
their definitions precede it. There is no closure object and no
allocation; the only indirection is the pointer the program wrote.

An untyped literal (`fn(a, b) { ... }`, `10-syntax.md` §3c) is lifted the
same way, with the signature it was checked with: each parameter `i32`
and the result the type of its body, which is the signature a binding
inferred from it is declared with. Before this the checker accepted one
in a compiled program and the backend wrote it as a name the C compiler
stops on (`OAK_UNSUPPORTED_UNTYPED_FUNCTION_LITERAL`), bound, passed or
called.

## 10. Source/debug information

Backend output should preserve mappings from generated operations to canonical Oak source spans and stable semantic identities.

**Implemented:** every emitted function and statement is preceded by a
`// @source:` comment, and with `oak build --lines` (the `LineDirectives`
compilation option) also by a C `#line N "file"` directive naming its Oak
source line, so C compiler diagnostics and debuggers attribute generated
code to the Oak line that produced it. Spliced standard-library syntax is
not from that file and receives no directive; a generic specialization's
lines are its template's, and the lines of a helper's copy in its caller
(§12) are the helper's, in the helper's file. In a file given alone the
copy used to name its expansion where a file's name stands, `#line 2
"inline:check:2"`, and an assertion that failed in it stopped the program
with `assertion failed at inline:check:2:2`. Directives are off by default so the generated
C stands on its own lines for backend inspection, and the golden corpus is
recorded without them.

**Debug information:** `oak build --debug` (the `DebugInfo` compilation
option) writes DWARF line tables that map the executable to Oak source, for
lldb and gdb. It turns the directives on with absolute file paths, because
a debugger resolves a relative name against the directory the build ran in
rather than the package's, and passes `-g` to the C compiler:

- Linux keeps the DWARF in the ELF.
- macOS gets it from the C compiler's `dsymutil` step, as the `.dSYM` bundle
  beside the executable. That bundle is not in the build cache, so a macOS
  debug build always compiles.
- WASI keeps the debug sections that a normal build strips.

An expression body carries its own directive, so a one-line function's
return is its own line rather than the line after the signature. The C after
each function (export wrappers, the C entry point) is handed back to the
file `<autogenerated>`, as Go's DWARF names code with no source, instead of
counting on from the function's last Oak line. Bodies lowered by the native
backend carry no line information. The Oak assembler and linker write no
DWARF, so `--debug` refuses `--link oak` and `--verified`.

The compiler's source model should power:

- C `#line` / debug mappings where useful;
- DWARF for the native backend's bodies and the Oak linker (the C path has it: `--debug`);
- diagnostics and IDE navigation;
- semantic debugger schemas.

## 11. Verification strategy

Backend verification proceeds in layers:

```text
semantic operation
  -> representation selection
  -> representation resolution
  -> lowering rule
  -> backend representation/code
  -> executable equivalence/property test
  -> formal refinement for critical rules
```

Early formal-refinement candidates:

- fixed-width integer lowering;
- natural struct layout calculation;
- semantic record-shape satisfaction;
- ADT tag/payload lowering;
- match lowering;
- view/span representation and bounds;
- erased phantom/proof parameters;
- effect-free generic specialization.

The C backend should maintain golden/compile/run tests in addition to formal models. Formal models do not replace generated-code testing.

## C identifier mangling

Every Oak identifier that reaches the generated C is spelled by one of two
mappings (`codegen/identifiers.go`). Both are injective, their images are
disjoint, and neither holds a C keyword, a name the generated C defines, or
a name the ISO C headers of the unit define: a name of the program is not a
reason for the C compiler to refuse what the front end accepted. The end of
this section lists what that does not yet cover.

**The characters of a name.** The one alphabet every C compiler takes in
an identifier is the letters and digits of ASCII and the underscore. C99
6.4.2.1 admits more only as universal character names, from the ranges of
its Annex D, and which characters a compiler takes written as they stand
is the compiler's choice and changes with the dialect. A name the front
end accepted may hold a character that the C compiler `oak build` drives
refuses: a zero width joiner or non-joiner, a combining mark, a fullwidth
letter. So a name is *spelled* before either mapping looks at it
(`cSpelling`):

- a character of ASCII is written as it is;
- any other code point is written as `_U` and its number in six lowercase
  hexadecimal digits, so `café` is `caf_U0000e9`;
- an underscore that stands in the name before `U` and six such digits is
  written `_U00005f`, so the ASCII name `caf_U0000e9` is
  `caf_U00005fU0000e9`.

The spelling is injective on all strings. Read from the left, each `_U`
with six digits is the character it numbers, and an underscore that was
left as it was is never followed by `U` and six digits, because in the
name it was not. Two names therefore stay two: `café` written with the
precomposed letter is `caf_U0000e9`, written with `e` and the combining
accent U+0301 it is `cafe_U000301`, and neither is the spelling of a name
of ASCII. A name of ASCII characters that holds no `_U` with six digits
is spelled as it is written, which leaves the C of a program that keeps to
ASCII as it was, the compiler's own names and the elaborator's
package-qualified ones (`83-modules.md` §7) included.

What the two mappings below call taken is judged on the spelling. The
spelling of a name that begins outside ASCII begins with an underscore, so
`λ` is the value `oak_id__U0003bb` and the symbol `oak_0__U0003bb`. Where a
name is a part of a longer one (a variant in the constructor and the tag
of its type, a record and a field in a layout assertion, a field in an
accessor, a function in a trampoline), the part is spelled and the parts
are joined as before. The native lanes and the test runner take a
function's symbol from the same function (`codegen.CFunctionName`), so a
symbol of the companion object and a call of the test harness are spelled
as the definition is.

The spelling is for identifiers only. A comment of the generated C, a
string literal (the name of a source file, the name the test host records
for a kernel and its arguments, the name a measured constant is asked for
by) and every diagnostic carry a name as the program wrote it.

The other lanes that write a name into text: the Metal lane writes every
name of a kernel under a prefix of its own, a parameter, a local and a
field with this spelling after it, and the name a host asks for a kernel
by is this spelling of the kernel's (`56-kernels.md` §5), because the
Metal compiler refuses the characters a C compiler does; the Lean
extraction has an escape of its own
(`95-extraction.md` §4a); the Wasm lane exports a function under its Oak
name, which a Wasm name, a string of UTF-8, holds as it is.

Which characters an identifier may hold is the language's question and is
not settled (`docs/notes/v1-roadmap-2026-12/language-types.md`, LQ4). This
section says how the backend writes a name the front end accepted, whatever
that set comes to be.

**Value names** are locals, parameters, receivers, match and quantifier
binders, record fields, payload members (a variant names its member of the
payload union) and top-level bindings. A value name is emitted as spelled
unless that spelling already means something in the translation unit, and
then as `oak_id_<name>`, at every site: declarators, uses, field accesses,
designated initializers, `offsetof` operands. A spelling is taken when it is

- a keyword of C99, C11 or C23, or GNU C's `asm` or `typeof`;
- a name with a leading underscore (reserved to the C implementation), or
  one in the emitter's `oak_` and `OAK_` namespaces;
- a name the generated C defines without a prefix: the primitive typedefs
  (`u8` … `i64`, `f32`, `f64`, `byte`, `rune`, the storage formats, the
  vector types), `string`, `Bool`, `Comparison`, `core_slice`, `main`, and
  the static of a string literal (`str_lit_<n>`);
- a macro, a typedef name or an enumeration constant of the ISO C headers
  the backend includes (`<stdint.h>`, `<stddef.h>`, `<stdio.h>`,
  `<stdlib.h>`, `<string.h>`, `<math.h>`, `<float.h>`, `<errno.h>`,
  `<time.h>`, `<stdatomic.h>`): `NULL`, `EOF`, `stdout`, `errno`,
  `INT8_MIN`, `size_t`, `memory_order_relaxed`;
- a C function the emitter calls from inside a function body: the
  `<math.h>` functions the float intrinsics lower to (`sqrt`, `fabsf`, …),
  the `<stdatomic.h>` generic functions, `objc_msgSend`.

A **top-level binding** is a file-scope C variable, so it also meets every
function those headers declare: `printf: u32 = 40` beside `<stdio.h>`. A
binding of the root package spelled like one (`printf`, `remove`, `exp`,
`malloc`, `time`) is emitted as `oak_id_<name>`, and with it every other
variable of that name in the translation unit: a local, a parameter, a
receiver, a match or quantifier binder. Those variables matter because
they may hide the binding. A match binder, a quantifier binder and a
parameter of a function literal may be spelled like a top-level binding of
their package, and a function of another package, which cannot see the
binding, may give any variable its name. With one spelling for all of
them, the C scope of such a variable hides the global exactly where its
Oak scope does, which is how every other name is resolved. In a unit
without such a binding a variable named `time` is ordinary C and keeps its
name, and a field keeps its name in every unit.

**A call through a value.** A local, a parameter and the binder of a match
arm may hold a function, and a call through one names the value:
`step(x)`. The C preprocessor takes a name for a function-like macro
wherever a parenthesis follows it, and which names the headers of a unit
define that way is not the emitter's to list. Every target's headers
define their own (the `<stdio.h>` of macOS has `putchar_unlocked(x)` and
`getchar_unlocked()`, its `<stdlib.h>` brings `htonl(x)`, `<arm_neon.h>`
has more than a thousand), and a target constant (`92-ffi.md` §2.11)
includes any header the program names. So the callee of a call through a
value is written in parentheses, `(step)( x )`, which is the form C
itself gives for calling a function and not a macro of its name (C99
7.1.4): no parenthesis follows the name, and no macro of any header takes
the call. A direct call needs none, since it names a function's symbol,
which stands under `oak_`. Without the parentheses a program whose
function-typed local was named `putchar_unlocked` built, wrote a byte to
standard output and never called the function the local held, and so did
a function that declares `effects { }` or forbids `Host.Write`: the
effect discipline (`60-effects-allocation.md` §2) reads the Oak program,
where the call is a call of the value.

**The headers come first.** Every header of a unit is first included
before the first line that comes from the program: its types, its
bindings and its functions. A section the emitter writes among them asks
for its headers at the top of the unit (the hook of the measured
constants, `60-effects-allocation.md` §10b, is written with the globals,
after the types). A declaration and its uses are then read under one set
of macros. Where a header defines one name as another (`#define
sv_onstack sv_flags` in the `<stdlib.h>` of macOS), a record with a field
of each name that was declared before the header and read after it was
declared with two fields and read as if it had one: the built program
read the wrong field. With the header first the C compiler sees one
member twice and stops, which is the first case of the list at the end of
this section.

`TestACallThroughAValueIsNotAMacroOfAHeader` and
`TestEveryHeaderOfAUnitComesBeforeTheProgram`
(`codegen/header_names_e2e_test.go`) hold the two rules without a list of
names: the first asks the host's preprocessor for the function-like
macros of an emitted unit and calls a value of each name in every
position that can hold a function, the second reads where the units of
the feature programs include their headers.

**Symbol names** are functions, types, and the specializations of both. A
symbol is `oak_<name>` (`oak_<package>_<name>` outside the main package)
unless the emitter may define that spelling itself, and then
`oak_0_<name>`. The digit sits where an Oak identifier would begin, so no
Oak name produces an escaped spelling and nothing is reserved for it;
lifted literals (`oak_0lit_<n>`), functions declared inside a body
(`oak_0local_<n>`, §9), the labels of addressed globals (`oak_0g_<name>`),
the pointer types of function-typed elements and results
(`oak_0fnptr_u8_to_u8`, §9) and methods (`oak_6Handle_merge`, §13) use the
same device, and the underscore after the zero keeps the escape apart from
them. So does a variable the compiler declared (`83-modules.md` §7): its
Oak spelling begins with a digit already, and it is written after `oak_`
as it stands, `oak_0gen_src` for a parameter of generated text and
`oak_0host_lane` for the lane counter of a kernel's host form. A variable
of the program never has such a spelling, plain or escaped, since one
that begins with `oak_` is written `oak_id_<name>`.
`go run ./tools/cbinders <before> <after>` holds two emitted C texts, or
two directories of them, to being one text but for these variables: the
check of a change that respells them. The spellings the emitter may
define are

- the helpers and built-in types with a fixed name: `assert`, `store`,
  `report`, `lv_idx`, `is_valid_utf8`, `string`, `Bool_True`,
  `Comparison`, `cstr_len`, `cpu_init`, and the rest of that list in the
  source;
- the total-arithmetic helpers `<op>_<integer type>` for `add`, `sub`,
  `mul`, `div`, `rem`, `neg`, `shl`, `shr` and `pun`. A specialization is
  named `<function>_<argument>`, so `add[u8]` is `add_u8` and is emitted
  as `oak_0_add_u8`;
- the helpers with a grammar of their own, held to it: a conversion
  (`conv_u8_trunc_u32`), a checked operation (`arith_u32_saturating_add`),
  an assertion over a scalar type (`assert_eq_u32`, `assert_ne_Bool`), a
  member of the `simd` or `arm64` library (`simd_load_u8x16`,
  `arm64_rev32`), a temporary of a test launch (`la<n>_`);
- the container types and their helpers, `view_`, `span_` or `arr_`
  followed by an element type's spelling: a scalar, a C type of the FFI, an
  atomic carrier, or a type the emitter named, which begins with `oak_`
  (`view_u8`, `span_index_oak_Point`, `arr_void_ptr_3`), and the same
  behind zeros (`view_0oak_slab_SlabSlot`, see "Container names" below);
- the erasers of `volatile_zero`: `volatile_zero_bytes`, and
  `volatile_zero_` followed by an element type's spelling as above
  (`volatile_zero_u8`);
- the families named after a declaration or a C type name: `eq_oak_`,
  `refine_oak_`, `field_oak_`, `record_oak_`, `layout_size_`,
  `layout_align_`, `layout_dense_`, `layout_off_`,
  `layout_models_disagree_`, `union_layout_`, `static_assert_`, `tramp_`,
  `const_`, `extern_`, `atomic_lock_free_`, `byte_pack_le_`;
- the host boundary: `host_`, `test_host_`, `time_native_`;
- `id_<name>` where `<name>` is a value name that is escaped: the spelling
  that value takes;
- a name with a leading underscore: behind the prefix it would read
  `oak__…`, the spelling of the compiler's temporaries (`oak__seq_0`).

A family is as narrow as its generator allows: `simd_valid`, `view_sum`,
`eq_point` and `assert_eq_point` are names the emitter cannot write, so
they stay `oak_<name>`. That matters to a root `pub` function, whose C
name a C caller writes by hand (`92-ffi.md` §2.9).

A function of the root package declared under a builtin's name is compiled
under the internal spelling `0fn_<name>` (`83-modules.md` §3.4). Its symbol
is the one of the name the program wrote: `len` is `oak_len` and `assert`
is `oak_0_assert`. A binding of function type that carries the spelling is
emitted as the value name the program wrote.

An instance of a generic function is compiled under `0spec_<spelling>`
(`83-modules.md` §7), and its symbol is the spelling's in the same way:
`max[T]` at `u32` is `oak_max_u32`. Where such a function is a part of a
composed name, a member of a tail cycle in `oak_tramp_<a>_<b>`, the part is
made from the name the symbol is made from, and the members stand in the
order of those names: the engine of `ping[T]` and `pong[T]` at `u32` is
`oak_tramp_ping_u32_pong_u32`, and the names of a cycle do not change when
the compiler takes one of its members under an internal spelling. The
native lanes key their tables by the name a function is compiled under,
and what they print is the name the program wrote: a line of the native
log, a refusal of the native link and the optimization report name
`max_u32` and `len`.

Two functions of a build may have one spelling. The instances of generic
functions that two bodies declare under one name are functions of their
bodies' own, `0in0_pick_u32` and `0in1_pick_u32`, and both are spelled
`pick_u32`; so is the package's instance of that spelling beside one of
them. The lines of the native log about such a unit, the lines of the
call graph that list functions, the refusal of the verified profile, the
refusals of the native link and the optimization report the lane prints
name it with the name it is compiled under beside the spelling,
`asm unit pick_u32 (0in0_pick_u32): proven`, and any other function by
its spelling alone.

`OAK_NATIVE_ONLY`, the debugging switch that names the functions the
native backend lowers, takes either name of a function. A spelling that
several functions have selects each of them, and the internal name the
one. The line of the log for a function the switch leaves out says both
names where they differ: "this one is pick_u32, internal name
0in0_pick_u32". Its form `shard:I/N` hashes the name a function is
compiled under, so the shard of a function does not depend on how it is
printed.

A function's symbol depends on its package and its name and on nothing
else: the native lanes and the test runner name a function without having
emitted the unit. A **type** is placed per translation unit, because a sum
type owns more names than its own: `oak_<T>_tag`, and for each variant a
constructor `oak_<T>_<Variant>` and a tag `oak_<T>_tag_<Variant>`. A
function `Color_Red` beside `Color: type = Red | Green`, a type
`Color_tag`, or an FFI symbol spelled like one of them would define a name
twice. The function and the FFI symbol cannot move, so the type does: it
takes the first of `oak_<T>`, `oak_0_<T>`, `oak_00_<T>`, … at which its
name and every name derived from it are free. Types are placed in
declaration order, declared types before instantiations, so the names are
a function of the program, and the header (`92-ffi.md` §2.9) is written
with the same placement.

**Container names.** A view, a span and an owned array are named after
their element, and so are their helpers: `oak_view_<e>`, `oak_span_<e>`,
`oak_arr_<e>_<n>`, `oak_view_index_<e>`, `oak_span_store_<e>`,
`oak_volatile_zero_<e>` (§12a). `<e>`
is the element's C spelling made a fragment of an identifier: `*` becomes
`ptr`, every other character outside the letters and digits becomes an
underscore, and runs of underscores are collapsed and trimmed. `void *`
is `void_ptr`, `_Atomic(u32)` is `Atomic_u32`, and the record
`oak_sync__Once` of package `sync` is `oak_sync_Once`.

That mangling is not injective. `oak_slab__SlabSlot`, the record
`SlabSlot` of package `slab`, and `oak_slab_SlabSlot`, a record
`slab_SlabSlot` of the root package, are one fragment; so are `oak_Cell_`
and `oak_Cell`, and `_Bool` (`c.Bool`) and `Bool`. Two elements with one
fragment would share a typedef, and a read through the second would use
the layout of the first. The fragment is therefore assigned per
translation unit (`codegen/arrays.go`, `elementIdent`):

- the first element to need a container keeps the mangled spelling, so a
  unit without such a pair is named as it always was;
- a later element whose mangled spelling is in use takes it behind a `0`,
  then `00`, and so on: `oak_view_0oak_slab_SlabSlot`, `oak_arr_0oak_Cell_2`.
  No element mangles to a fragment that begins with a digit, and a
  function or a type of the program named `view_0…` is escaped like the
  other container names;
- an element that is not a fragment already never takes the name of a type
  the unit defines without a prefix: `c.Bool` is `0Bool` in every unit, so
  `oak_view_u8` and `oak_arr_Bool_2` hold `u8` and `Bool` wherever they
  are written.

The elements that can share a fragment are declared types, and `c.Bool`,
which the last rule settles. The containers of a declared type are first
named as types are emitted, in dependency order, and then as the type
positions of the program are walked in source order, for the header as
for the C file. The names are a function of the program, and the two
agree.

**Trampoline names.** The engine of a tail cycle (`85-discipline.md` §2)
is named after its members, spelled as parts and joined:
`oak_tramp_ping_pong`, with the type of its states,
`oak_tramp_ping_pong_state`, and a state for each member,
`oak_tramp_ping_pong_ping`. That join is not injective either. The cycle
of `a_b` and `c` and the cycle of `a` and `b_c` are one name, and a member
spelled `state` names a state as the type is named. So the names of an
engine are assigned per translation unit, as a container's are
(`codegen/codegen.go`, `trampolineNames`):

- the first cycle to need a name keeps the joined spelling, so a unit
  without such a pair is named as it always was;
- a cycle one of whose names is in use takes all of them behind a `0`,
  then `00`, and so on: `oak_tramp_0a_b_c`, with the states
  `oak_tramp_0a_b_c_a` and `oak_tramp_0a_b_c_b_c`;
- the type of the states of a cycle with a member spelled `state` is
  `…_0state`.

The cycles are named in the order the analysis finds them, which the
program fixes, so the names are a function of the program.

**Names that are not Oak identifiers** pass through both mappings
unchanged. The elaborator's package-qualified names, the encoded names of
specializations and the compiler's temporaries contain `__`
(`oak_std__option_uor`, `oak__scrutinee_0`, `__oak_tail_0`), which no user
identifier may (`83-modules.md` §7); a lifted literal, a function declared
inside a body, the pointer type of a function-typed element or result and
a method begin with a digit. Oak keywords (`struct`, `type`) cannot be
identifiers at all. Such a name is spelled like any other, which leaves it
as it is while it is ASCII: the method `umfang` of a record `Größe` is
`oak_8Gr_U0000f6_U0000dfe_umfang`, the length before it the receiver's in
bytes as the program wrote it.

**Names the FFI binds** (`92-ffi.md` §2.3, §2.9) are C's own spellings and
are never mapped. An export's wrapper is defined under its symbol. An
extern binding's symbol stands only in the assembler label of Oak's own
declaration of it, `oak_extern_` and the binding's name, which every call
names: no declaration of the unit is spelled with a foreign symbol, so none
meets a header's or a local of that spelling. The C stage refuses a symbol
the generated C already uses
(`OAK-F0102` for an extern binding, `OAK-F0108` and `OAK-F0109` for an
export): a C keyword, a name the unit defines, a spelling it keeps for
itself under `oak_`, or the C name of a top-level binding.

The tables are read off the C the backend writes, and
`TestReservedNamesBuildAndRun` (`codegen/reserved_names_e2e_test.go`)
reads the names again from the emitted text: it declares every C keyword,
every identifier of the generated unit and every helper name as a local, a
global, a binder, a parameter, a function, a field, a type, a variant and a
generic function, and builds and runs the result. A helper added to the
emitter joins the test by being emitted.

Not covered, because the user's names and the C library's still share one
translation unit:

- a value spelled like an object-like macro, or a top-level binding
  spelled like a declaration, that a C library adds to those headers
  beyond ISO C, or that comes from a header outside that list: a local
  `P_tmpdir` beside the `<stdio.h>` of macOS, a global `close` in a
  program whose host shims include `<unistd.h>`, a global named like an
  intrinsic of `<arm_neon.h>`. The C compiler stops at these. Where the
  macro is another plain identifier, two names of the program are one C
  identifier: two fields are one member twice, which stops the C compiler
  too, and a variable hides the other where their scopes nest, so the
  built program reads the wrong one (a local `sv_onstack` in a block of a
  function whose local is `sv_flags`). Which programs these are depends
  on the target's headers, and the emitter's lists hold the names of ISO
  C only (library request D73 has the counts for each target). A
  function-like macro no longer takes a call ("A call through a value"
  above), and is no other danger to a value: without a parenthesis after
  it the preprocessor leaves the name alone;
- the symbol of an `export` marker, which is written as an identifier
  where its wrapper is declared and defined, so a macro of a header
  reaches it: `export("sv_onstack")` beside that `<stdlib.h>` defines
  `sv_flags`;
- names the emitter composes from two declarations (a layout assertion
  `oak_layout_off_<T>_<field>`, the constructor of a variant `tag_V`
  beside the tag of a variant `V`): the compositions are not injective,
  and spelling their parts one by one does not make them so (a field
  `U0000e9_x` of a record `A` beside a field `x` of a record `Aé`). The
  names of a trampoline are composed the same way and are assigned
  ("Trampoline names" above);
- the statics of the `oak test` harness (`oak_test_report`, …), which
  share the unit in a test build.

## 12. Small helpers

Naming an operation must not cost a call. A private (not `pub`), named,
non-generic, non-method function with an Oak body that calls no user-defined
function, contains no loop, is used only by direct calls, and spans at most
twelve source lines is emitted
as a forced-inline helper (`OAK_INLINE`: `static inline` with the
always-inline attribute) in both its prototype and definition. The C
compiler then inlines every call at every optimization level, including
`-O0`, rather than by heuristic, and the object keeps no symbol for the
helper (§9a). In a unit that carries assembly `OAK_INLINE` is C99
`extern inline` with the same attribute: the external definition is still
emitted there, because assembly names a function by its symbol. Exported,
extern, and asm-backed functions are never marked; recursive and looping
functions are never marked, so
the C compiler is never asked to inline what it cannot. A function used as
a value (its address is taken, including as an argument, local initializer,
or aggregate member) is not forced inline: an indirect call need not have a
compile-time-known target. Direct source inlining and ordinary C optimization
remain available. The shape judgment is the
discipline analyzer's call-graph and loop walk (`InlineHelperShape`), so the
backend and the recursion policy share one authority. A generic function
that the helper's body declares is no part of the helper for the mark: the
judgment is of the checked program, where no stage reads the declaration
(`20-types.md` §11.2), and a loop in a generic function that nothing
instantiates used to keep the function around it from the mark. The source
transformation below is of the program before it is specialized, where the
declaration is all there is of the function, and it copies no body that
holds one: a helper that declares a function, generic or not, keeps its
call ("What is copied", below), whatever the mark says of it.

**Inlining as a source transformation.** The code-emitting stages
(`EmitC`, `EmitNative`, `EmitExecutable`, `EmitNativeObject`) splice
eligible helpers into the pre-specialization source. Before the first
expansion, the compiler type-checks and borrow-checks the original calls.
A call can expand only when the checker resolved its callee to that
package binding. Every argument is subject to the original call's loan
rules, including an argument the helper never reads. The compiler checks
the expanded program independently, allowing caller extent facts to prove
the helper's element accesses (`50-borrowing.md`, "Proof through a
helper"). The program as written was accepted before the first call was
expanded, by the same checkers, so an error that only the expanded
program has is the compiler's and not the program's: it is an internal
error of the inlining phase (`15-diagnostics.md` §13.1), where it used to
be printed as a type error of the program, at a line of a helper that is
right. What that check finds beside an error is not read. A warning, an
information or a recorded assumption of it is either what the first check
found, at the place the helper is written, or a statement about the
expansion: the match of a helper, copied into an arm of its caller where
the name that stands for its parameter is narrowed, has an arm that is
unreachable there (`OAK-T0203`), and the arm is reachable in the helper
and needed by it. So what a build lists of the two checkers, and what the
strict profile judges of them, is what the check of the program as
written recorded, as `oak vet` lists it. The warning used to join the
build's list: `oak build --profile strict` refused a program that `oak
vet --profile strict` accepts, with the advice to remove the arm. The
analyses after the two checkers (the resource analysis, discipline,
effects, kernels) read the expanded program alone and are not compared;
what they say of it that `oak vet` does not say of the program is listed
in the requests note, D97. The transformation is
statement-level and visible in the emitted C: the helper's statements go
before the statement holding the call, its declared names are renamed into
the reserved `__inl<N>_` namespace — `__inl<N>_l_<name>` for the helper's
locals, `__inl<N>_arg<i>` for copied arguments, `__inl<N>_r` for the result,
three spellings that cannot meet (a local named `a1` or `r` once collided
with the temporaries) — a plain
identifier argument can substitute for a parameter the helper never
assigns when the later arguments preserve its value. A package variable
also requires the helper to preserve caller-visible state. Earlier
by-value arguments that may change keep their evaluation point through
a scalar temporary or the original aggregate call. Substitution requires
the parameter's own type spelling so the expanded body uses the same
representation and refinements. Scalar arguments with another type spelling
or an inferred binding go through a typed temporary. So does a name that
scopes of the caller declare with different types, because the pass finds
a declaration by name and sibling blocks may reuse one (`10-syntax.md` §4c).
The original call
checks phantom parameters such as `Buffer[Device]` and `Buffer[Staging]`.
Direct substitution also applies to an integer
literal for a parameter of a fixed-width integer type — `u32(8)` as
written, or a bare literal wrapped in the parameter's
type — so the merged body reads `v[u32(8) + u32(3)]` under
`len(v) >= u32(8) + u32(4)`, constant sums the extents checker folds and
proves (a temporary would leave `len(v) >= t + 4`, which proves nothing
about `v[t + 3]` since the sum may have wrapped; the hash package's
`crc32c_word_at` at its seven constant offsets is the case), a scalar
argument of any other shape is copied into a typed temporary, and the helper's tail
expression takes the call's place — as it is where the place holds it to
the helper's declared result, through a typed result temporary where it
does not ("A call's two typed boundaries", below). While visiting the operands of one expression in order, the
pass tracks what will still execute at the original statement. A call
that may write caller-visible state stays after an earlier read.
An earlier operation that might write or trap keeps subsequent calls
in place. This includes residual calls, bounds checks, conditional
expressions and unresolved overloaded operators. A loop condition keeps
its per-iteration evaluation. The commutation for total stable reads and
a potentially trapping computation is modeled by
`Oak.SpanForward.forward_after_stable_reads`. A helper that declares `effects` or `forbids`
or takes a function value is never inlined, so the effect analysis
(`compiler/effects.go`) keeps the call graph and the value flows it reads;
a helper that writes through a span parameter
is inlined only where nothing else in the statement is evaluated; a helper
whose locals or copied arguments are not scalars, or whose tail holds a
block, stays a call where the C form would need a block in an expression.
A name the helper's body reads where no declaration of the body binds it
is none of the helper's locals, whatever it is spelled like: a body may
call the intrinsic `min` and declare a local `min` below the call, or in
a block beside it (`10-syntax.md` §3). The renaming
reads the scopes of the body and leaves such a use its spelling, and the
name is one the helper reads from outside, so a caller that declares it
keeps the call (§17). Renamed by its spelling, the use became a name
nothing declares, and a build refused a program `oak vet` had accepted.
The tokens of the copy keep the place the helper was written at: a
diagnostic about the copy, the file and line an assertion in it reports
when it fails, and its `#line` directives name the helper's line in the
helper's file (§10).
A direct call the pass leaves is still eligible for a forced-inline helper
when the C-side conditions above hold; address-taken functions retain an
ordinary callable definition. The semantic model, the language server, the Lean emitters, and
the prover see the program as written. An expression body (`f: (…): T =
expr`) is the one-statement block it denotes, as a candidate and as a
caller (it becomes a block when statements are hoisted into it), and the
pass runs in rounds: a helper that called only helpers is a leaf once
those are spliced into it, and the next round inlines it in turn — so an
accessor chain (`tkind` over `tword` over `term_at` over `state`, the
prover's shape) flattens to the element read it denotes. The rounds stop
when a pass inlines nothing new. A match arm in a helper's tail whose
body is a block holding one expression and nothing else (`c ? { a } | {
b }`, the source's habit) is that expression, so the tail holds no block
where the C form would need one; `cache_get`, `mask64`, and the one-line
conditionals inline where that shape had kept them calls. Three shapes are never candidates because
a later analysis judges them at the call: a helper declaring `effects` or
`forbids` (a node of the path a forbids report names), a helper with a
function-typed parameter (the argument's effect row is checked against the
parameter's at the call, `60-effects-allocation.md` section 2a), and a
protocol's via callable (the resource analysis admits a state's
construction only inside its transition, `112-protocols.md` section 5a).
The reserved names keep arguments and locals apart — `__inl<N>_arg<i>` for
a copied argument, `__inl<N>_l_<name>` for a renamed local — so a helper's
local named `a1` never meets the temporary of its second argument. A
helper that reads a name the caller declares anywhere, a function
declared in the caller's body included, keeps its call (§17).

**What is copied.** Statements, expressions and locals of a builtin scalar
type, and no declaration but those locals. A helper whose body declares a
function, a generic function, an extern binding, a method or a type keeps
its call, wherever in the body the declaration stands and whether or not
anything uses it. A declaration means what it means by the body it stands
in, and a copy stands in another:

- A function declared in a body is a function of that body. A call of it
  is no tail call, and a cycle through it is refused
  (`85-discipline.md` §2).
- An instance of a generic function is a function of the program when the
  generic function reads nothing of the body it is declared in, and a
  function of that body when it reads something of it (`20-types.md`
  §11.2). What it reads there is decided where it stands, so the same
  declaration in another body may be the other of the two.
- A generic function does not hold a declaration yet (`OAK-T1007`,
  `20-types.md` §11.2), and a helper is expanded into one that has a
  constraint.
- A method is found by its receiver's type and a type by its name, and
  neither is a spelling the pass gives another (§17).

The pass copied a helper with the functions its body declared, each under
a spelling of the expansion (`__inl<N>_l_<name>`), and judged the helper
by its own statements: what a function it declares calls was no part of
"calls no user-defined function". With `h` calling the helper `f`, `f`
declaring `g[T]` and calling it, and `g` calling `h`, each as its last
action, the program is a cycle of tail calls of three functions of the
package, which `oak vet` accepts without a record and a build lowers to
one loop when `g` is declared at package level. With `g` in `f`, the copy
of `f` put `g` into `h`, where it names the function around it and the
checker made its instance a function of the body of `h`: the cycle went
through a function of a body, and every build refused the program
`oak vet` accepts (`OAK-D0101`). The copy also travelled. A function that had
taken such a copy called nothing but the function it then held, was
judged a helper in its turn, and was copied into its own callers, so a
`g` that calls `k`, with `k` calling `h`, came to stand in `k`. In a
generic function with a constraint the copy of any declared function, one
that calls nothing included, ended every build on an internal error: the
check of the expanded program refused the specialization of the caller
for a declaration the program did not write there. And where `oak vet`
refuses such a cycle itself, a build named other functions in it
(requests note, D81).

A helper's body need not end in an expression. A unit helper that ends in
a statement — an assignment, a declaration, an element write, a nested
block, a discard — has no tail expression (`10-syntax.md` §2e: a function
is tail-expression valued), and the pass expands its call only where the
call stands as a statement: an expression statement, or an arm of a match
that is one. The helper's statements take the statement's place and
nothing takes the call's, because nothing reads it; an expression body
that was only the call (`caller: (n: i32): () = bump(n)`) becomes the
block of those statements. Where the call's value is stored — a
declaration's initializer, an assignment's value — the call stays a call
and nothing is spliced. An operand is never a unit helper's call, and a
discard of one (`_ = f()`) is an error of the original program
(`85-discipline.md` §6), which the check of the original calls reports
before any expansion.

**A call's two typed boundaries.** A call checks each argument against
its parameter's declared type and the body's value against the declared
result, and converts both (`20-types.md` §3.1, §11.1). Those declared
types also decide what the expressions at the boundary mean: a literal
takes the type of its position, and literal arithmetic is folded in that
type's width (`25-type-inference.md` §3a). An expansion keeps both
boundaries, so the expanded program computes what the calls computed.

- **The arguments.** A parameter is bound in one of the three ways above
  and in no other: a typed temporary `__inl<N>_arg<i>: P = argument`, a
  name the caller declares with the parameter's own type, an integer
  literal inside the parameter's conversion. The third is for the
  fixed-width integers alone (`u8` to `u128`, `i8` to `i64`). For any other
  scalar the literal goes into a temporary: `byte(21)` keeps the alias's
  name in its checked type, which arithmetic does not take, so the
  expansion of `twice: (x: byte): byte = x + x` at `twice(21)` was refused
  (`OAK-T1103`) after `oak vet` had accepted the call; and `int(21)` and
  `uint(21)` have no C (`docs/notes/v1-roadmap-2026-11.md` §6, Q4), so a
  program that builds with the call did not build with its expansion.
- **The result.** The tail expression takes the call's place as it is
  only where the place holds its value to the helper's declared result
  `R`:
  - the initializer of a declaration annotated `R`. A declaration with no
    annotation whose whole initializer is the call (`n := wide(b)`) is
    given the annotation `R`: that is the type the call gave it;
  - the value assigned to a name the caller declares `R`;
  - the result of a function declared to return `R`: the last expression
    of its body, or an arm of a conditional that is that expression, at
    any depth, since each arm of a conditional is checked against what the
    conditional is checked against (`20-types.md` §3.1);
  - a statement whose value nothing reads, and the body of a unit
    function, where the tail has its type by itself (§16a): a name, a
    call, an operator over one. Nothing types what nothing reads, so a
    tail that takes its type from `R` would stand there without it: the
    literal of `one: (): u64 = 4294967295` in `_ = one()` is an `int`
    that `int` does not hold.

  In every other place the tail first initializes a typed result
  temporary `__inl<N>_r: R`, and the temporary takes the call's place: an
  operand, a declaration or an assigned name of another type, the result
  of a function of another type, a name whose declaration states no type,
  and a statement whose value nothing reads where the tail takes its type
  from `R`.
  A temporary holds a builtin scalar or a refinement of one. A result of
  another type (a record, a sum, an array, a view) stays a call where the
  place does not hold it to `R`, as an aggregate argument does; so does a
  helper that declares no result, where its value is read.

  Two declared types are the same when they are spelled alike: a helper
  is private, so it and its caller are functions of one package, where one
  spelling names one type.

The pass once kept the first boundary and not the second. With
`wide: (v: u8): u32 = v`, `n := wide(b)` became `n := b` and declared a
`u8`, so `n + n` was an eight-bit sum on every compiled lane, while the
interpreter and `oak prove` computed the `u32`. The same omission made
`x := one()` an `int` for `one: (): u64 = 1`, folded the body of
`sum: (): u8 = 200 + 100` to 300 in `k: u64 = sum()`, and refused programs
the checker accepts: a record literal that takes its type arguments from
the declared result (`Box { a: v }` for `Box[u32]`), the payload of a
generic sum, a literal that is a refinement only where one is expected.

**The seam check.** The pass records each place it leaves at a boundary,
a *seam*: the tail where it stands for the call, an argument where it
initializes its temporary, a name or a literal where it stands for a
parameter. When the expanded program has been type-checked, the compiler
holds every seam to the helper's declared type as the checker resolved
it. A tail or an argument must have been checked against that type and
no other: the checker records the expected type of each of them
(`typechecker/expected_types.go`). A name or a literal that stands for a
parameter must have the parameter's type itself. The comparison is of
types, not of spellings; a sum type that an enclosing arm narrowed to one
variant counts as the sum type. A seam that does not hold is an internal
error in the inlining phase (`15-diagnostics.md` §13.1), never a
diagnostic against the program, and no backend runs. Nothing is inlined
into an unconstrained generic function, so it has no seams: it is a
template, checked only as its instances (`20-types.md` §11.2), and the
check of the original calls resolves no call in it.

### 9.1 Optimization remarks, candidates, and admission

Executable-oriented compilation produces an `OptimizationReport`. Every
remark contains the function, transform, Passed/Missed/Analysis kind, an
explanation, and the facts used or missing. The report is output only: neither
an API consumer nor a later compiler pass can present a remark or a fact as
permission to transform code.

The planning substrate is `opt/`. Its transform registry orders proposal
generators by phase and records the proof kind and fact requirements of each.
The bounded beam search materializes, de-duplicates, measures, seam-checks, and
validates candidates through a lane-supplied driver. Static target costs guide
selection but are never correctness evidence. The identity is always retained
as the final fallback. Beam pruning also keeps the cheapest ungated candidate
when possible, so a later verifier-gated machine transform cannot evict an
independently admitted optimization. Checker-driven refinement may narrow a
refused candidate, and verifier-gated transforms cannot ship on a trusted
(unchecked) verdict.

The first source and native rules are:

| Transform | Admission | Validation | Observable effect |
| --- | --- | --- | --- |
| `source.inline.leaf.v1` | the private-leaf, effect, evaluation-order, and borrow-shape decision above | the executable-oriented program passes ordinary checking | the call is beta-reduced; caller extent facts can remove checks in the helper body |
| `source.canonical.bool.v1` | a built-in Bool identity after type checking and monomorphization whose retained operand has the operator's type by itself (§16a); every non-literal operand remains exactly once, and no literal token is mutated | a fresh checker accepts the changed monomorphic program and gives every scalar expression of a rewritten declaration the type it had (§16a); the original specializing checker retains fact authority | double negation, `&&`/`\|\|` identities, and identity Bool comparisons are absent for every backend; literal negation waits for typed OptIR |
| `source.canonical.integer.v1` | a zero/one identity at a machine integer type whose retained operand has the operator's type by itself (§16a): the checker gave the two one type, which is its identity of types and no width (an `int` beside `i32(0)` and a refined operand, which an operator reads at its base, have another), and the operand has it whatever stands around it: a name, a call, an element or a field, and what is built from those. Floats, widening expressions, and user-defined operators are excluded, and so is an identity whose retained operand takes its type from the operand that would be removed or from the operator's position (a literal, an operator between literals, a complement of one, a conditional of integers: `25-type-inference.md` §3a, `20-types.md` §3.1); the non-literal operand remains exactly once | the same cloned post-specialization recheck | redundant `+ 0`, `- 0`, `* 1`, `/ 1`, `\| 0`, `^ 0`, and shifts by zero are absent for every backend |
| `elide-guards` | the exact accesses carry checked extent facts | the guardless assembly passes the lane seam checker and the selected body passes the native validation policy | per-access bounds guards are absent only where independently admitted |
| `optir-emit` | a verified post-GVN/DCE/LICM CFG changed at least one operation and lies in the selector's closed vocabulary | target-neutral strict coloring or an independently verified and materialized spill plan succeeds; the selected assembly passes the seam checker and receives a proven or witnessed semantic-verifier verdict, never a trusted one | generic SSA cleanup and invariant motion affect shipping AArch64 and RV64 code |
| `share-record-bases` | a scheduled acyclic AArch64 body repeats the same two- or three-instruction record-span element-base materialization and provides a dead declared scratch | the rewritten body passes the seam checker and receives a non-trusted whole-body verdict | later stride materializations and multiplies disappear while memory operations remain fixed |
| `reuse-record-base-carriers` | `share-record-bases` proved useful and the first computed destination is preserved through every replacement read | the child candidate independently passes the seam checker and receives a non-trusted whole-body verdict | the first destination carries the base when no otherwise-unused scratch exists |
| `reuse-remaining-record-base-carriers` | the one-group carrier child proved useful and another distinct repeated base group remains; each iteration recomputes the acyclic CFG and liveness after removing at least one materialization | the fixed-point child independently passes the seam checker and receives a non-trusted whole-body verdict | all independently admitted carrier groups are reused while the established one-group body remains a fallback |
| `reschedule-record-base-carriers` | the carrier child was useful and its late rewrites expose a schedule whose modeled stalls strictly decrease | the separately materialized child independently passes the seam checker and receives a non-trusted whole-body verdict | the final dependence graph is rescheduled without changing the instruction vocabulary; a neutral reorder keeps the byte-stable parent |
| `post-schedule-cleanup` | ordinary late cleanup is active, fill unrolling is not, and the ordered phase registers this child after `late-cleanup`; exact repeated add-immediates require dominance and all-path source/destination stability; a constant carrier requires one reader in the definition's reachable live range; dominated zero-global reloads require exact scalar provenance and call-free, store-free, base-stable paths | the separately materialized child passes the seam checker and receives a non-trusted whole-body verdict | final copies, branches to adjacent alias labels, unchanged dominated address recomputations, single-use one-instruction constant carriers, and one final scalar-global reload disappear, while the earlier cleaned parent remains selectable and fill plans retain their bounded validation fallback |
| `trim-callee-saves` | AArch64 reallocation leaves an exactly matched lowering-generated callee-save home dead | the edited ABI scaffold passes the seam checker and whole-body verifier | dead register homes and only their matching save/restore traffic disappear |
| `elide-empty-frame` | callee-save trimming leaves one call-free, stack-free AArch64 body between equal canonical adjustments | the frameless body passes the seam checker and whole-body verifier | the two adjustments disappear and the declared frame becomes zero |

The native lane proposes its strength reduction, guard elimination, flag reuse,
invariant motion, vector homes, reduction unrolling, MachineIR reallocation and
promotion, and late cleanup through `opt.Search`. Below the search, a shift
whose count is a named module constant lowers as one by a literal does — one
immediate shift (`lsr x9, x3, #25`, `srli`), no register for the count and no
width check before it — so the page walkers' `(ipa >> l0_shift) & l0_mask`
costs one instruction rather than four; a named count at or beyond the width
keeps the run-time check, which traps as `10-syntax.md` §3b says
(`compiler/e2e_native_constant_shift_test.go`). A refused composition is not
reinterpreted as permission for one of its parts: each alternative is a
separate candidate and every selected body passes the ordinary seam checker.
Below the search, an expression over named module constants is a constant
to the lowering — `page_size - u64(1)`, `^(page_size - u64(1))`,
`u32(entries)`, folded at the expression's type width, which is the
run-time value since fixed-width arithmetic wraps (`20-types.md` §11.1) —
so the page walkers' offset and frame masks are one `and` with a logical
immediate rather than the three or four instructions that built the mask
(`compiler/e2e_native_constant_fold_test.go`). A plain constructor over a
constant — `u8(0)`, `u8(1)`, `u16(limit)` — is the constant at the target
width, materialized once and normalized by construction, so no `and wN,
wN, #255` follows it (`compiler/e2e_native_constant_conversion_test.go`);
the checker admits the constructor only where the value fits.
The add/sub immediate selector also uses AArch64's 12-bit field shifted left
by 12. It is shared by arithmetic, comparisons, owned-array guards, and
frame-array span guards; RV64 keeps its separate unshifted legalization. Thus
a 49,152-element page array is guarded by `cmp wI, #12, lsl #12`, without a
constant register. In the stage-2 OS pilot this removes 17 instructions from
six proven selected bodies and 68 bytes of text while all 27 relocations and
all eight differential/conformance tests remain unchanged.
Transforms marked verifier-gated are set aside when equivalence is not judged,
at worst selecting the checked identity lowering.

`Compilation.Optimizations()` requests the executable-oriented source pass and
returns the remarks; native remarks are included when native bodies are enabled.
Plain semantic `Check()` does not optimize and reports no remarks, so tooling and
proof extraction continue to observe the program as written. Each future rule
must add an admission-negative test, a semantics test, and a generated-code or
instruction-count test. Cross-language speed claims require named benchmark
corpora, target/toolchain versions, and statistical results; an optimization
remark alone is never such a claim.

## 9a. Linkage

Status: implemented (`codegen.linkage`, `asm.ObjectOptions.Exported`;
`compiler/e2e_c_linkage_test.go`).

An object holds, as symbols other objects can name, what the program
exports and nothing else it defines. Two Oak libraries built apart, each
with a private `helper`, a global of one name and the same prelude, link
into one program.

**External** in the emitted C are:

- the root package's `pub` functions without an export marker, under their
  C names, and the forwarding function of every `export("symbol")` marker
  (`92-ffi.md` §2.9);
- the entry function (§3a), because the start code of a freestanding image
  calls `oak_main` by name, past the C `main` that wraps it; and that C
  `main`;
- a function of the program that an extern binding names by its C name
  (`again: (x: c.Int32): c.Int32 = c.extern("oak_twice")` beside a
  `twice`): the binding's declaration reaches it through the symbol, by an
  assembler label, and not through the C identifier (`92-ffi.md` §2.3), so
  the function keeps the symbol whether or not it is `pub`;
- the weak hooks of the host boundary (§2a) and of the measured constants
  (`60-effects-allocation.md` §10b): `oak_host_write`, `oak_host_read`,
  `oak_host_entropy`, `oak_host_pages_map`, `oak_host_pages_unmap`,
  `oak_measured_value`. Each object that needs one defines it weak, the
  linker keeps one, and a host's own definition replaces them all;
- on a freestanding target, the two functions a C host without an Oak
  `main` calls before its first call into Oak: `oak_cpu_init` of a program
  that dispatches (`93-simd.md` §6.1) and `oak_measured_init` of a program
  with measured constants. A hosted object runs both as constructors and
  keeps them internal. Two freestanding objects that both dispatch, or both
  declare measured constants, therefore still collide on that one name:
  each has its own state to initialize, and a host can only call a name it
  knows.

**Internal** (`static`) is everything else the unit defines: a function
that is not `pub`; a `pub` function with an export marker, whose wrapper
is the export; every function of an imported package and of the prelude;
methods and dispatch realizations; the forced-inline helpers of §12;
top-level bindings and constant tables (§8a); string literals (§8b); and
the runtime helpers. The emitted C spells the storage class of such a
function `OAK_PRIVATE`, a macro it defines as `static`. A build that needs
every function as a symbol compiles the C with `-DOAK_ALL_SYMBOLS`, under
which `OAK_PRIVATE` is empty and `OAK_INLINE` is `extern inline`: a test
that reads the assembly the C compiler writes for a private function,
which is no code at all once nothing calls it, and a C host that enters an
object through its private functions (`tools/solver-wasi`). Two objects
built that way collide as they did.

**A unit that carries assembly** keeps every function external, and its
`OAK_INLINE` is `extern inline`. An asm unit, or a body the native backend
lowered (`--native`, `--asm native`), is assembled apart from the C text,
in the companion object or in a top-level `__asm__` block, and names the
functions it calls and the ones it defines by symbol (`94-assembler.md`
§9). Two such objects with a private function of one name do not link.

**The Oak assembler's object** (`--link oak` for a freestanding target,
`94-assembler.md` §9) holds a whole module without C. Its `pub` functions
and its entry function are global symbols, and every other function and
constant table is a local symbol. That object defines no forwarding
function, so a function with an export marker is a global symbol under its
own C name there.

A C host that called a private function of an Oak object by its symbol
does not link against it: declare the function `pub`, give it an export
marker, or build that object with `-DOAK_ALL_SYMBOLS`.

## 12a. Owned arrays as values

An owned array `[N]T` is a value, and its C representation is a struct
carrying the array: `typedef struct oak_arr_T_N { T v[ N ]; } oak_arr_T_N;`
(`codegen/arrays.go`). The wrapper has exactly the raw array's size and
alignment, so record layouts and the emitted `sizeof`/`offsetof` assertions
are unchanged, and C's own struct semantics supply every copy the language
specifies: a parameter is the callee's own copy (no copy-in prologue), a
return is a copy, whole-array assignment and initializing a record field
from an array binding are plain assignments, and a tagged-union payload of
array type is stored and matched like any other. Element access spells
`.v` before the index and keeps its bounds check (`oak_0index`, `oak_store`,
`oak_lv_idx` take the array member); `view(&a)` / `span(&a)` borrow `a.v`
with the static length; `a[lo:hi]` over an owned array is a compound-literal
view whose bounds are checked against the static length before the pointer
is formed, so a slice is a value in argument position too. A typed array
literal is a compound literal of the wrapper, `(oak_arr_u32_4){ { 1, 2, 3, 4 } }`,
in any expression position; a declaration initializer is the brace form. A nested
array `[N][M]T` is an array of wrapper values (`oak_arr_oak_arr_T_M_N`): a row
copied out is its own storage and a store through `grid[i][j]` reaches the
grid, each hop keeping its bounds check. The
typedef name mangles element spellings that are not identifiers (`_Atomic u32`,
`void *`, a nested `oak_arr_u8_16`); wrapper typedefs are placed before the
first record, union, global, or prototype that names them, and a type that
first appears inside a function body fails closed with an `OAK_UNSUPPORTED`
marker rather than emitting a typedef where C forbids one.

A view `[]T` and a span `[*]T` are the structs `oak_view_<T>` and
`oak_span_<T>`, where `<T>` is the element's C spelling under the same
mangling, and every helper over one (`oak_view_index_<T>`,
`oak_span_store_<T>`, `oak_view_subslice_<T>`) is named from that fragment
and takes or returns the struct by that name. `v[lo:hi]` over a view or a
span calls `oak_view_slice_<T>` or `oak_span_slice_<T>`: each operand is
evaluated once, the helper traps unless `lo <= hi <= len`, and the result
is the same struct, so the slice keeps its access mode
(`50-borrowing.md` §7) whatever the element is: a scalar, a record or a
tagged union of another package (`oak_slab__SlabSlot`), an atomic cell
(`_Atomic u32`), a foreign pointer (`void *`), a function value
(`oak_0fnptr_u8_to_u8`, §9).

## 13. Methods on ADT receivers

A method `fn (h: Handle) merge(other: Handle)` on an ADT receiver lowers to
a C function taking the receiver as its first parameter, and a call
`h.merge(g)` lowers to a direct call of that function with `h` first — no
dispatch table, no thunk, no allocation. The type checker records the
resolution on the call (`InvocationExpression.ResolvedMethod`, the
`Type::method` identity) and the call keeps its dotted shape, so the
receiver never becomes an argument and explicit argument indices never
shift (`50-borrowing.md` §9, receiver authority). Methods are forward
declared with the functions, so definition order is free.

The backend has a function for a method that a package declares, without
a type parameter, for a receiver type written as one name. Every other
declaration with a receiver is refused where code is generated
(`OAK-C0304`, §5b): a receiver type that is not a name, which no call can
name; a method with a type parameter, of which no instance is made; and a
method declared inside a body that a call names. The last was lowered as a
call of the method the package declares under that name, where the
interpreter calls the body's, and it is refused at the body's declaration
so that no build calls another method than the one a session and `oak
prove` call.

**Mangling.** The C name of `Type::method` is
`oak_<len(Type)><Type>_<method>` (with the package prefix every function
takes): `Handle::merge` is `oak_6Handle_merge`. The decimal length prefix
begins with a digit, which no Oak identifier can, so a method never shares
a symbol with a function (`Handle_merge` is `oak_Handle_merge`); and it
fixes where the type name ends, so `A_b::c` and `A::b_c` differ.
`Oak.MethodMangling` (`spec/lean/Oak/MethodMangling.lean`) proves both:
`mangle_injective` and `mangle_ne_ident`, over any injective digit-only
length rendering; decimal is one. Motivation recorded in
`docs/notes/roadmap-authority-resources.md` (asks, tier 1): receiver
contracts type-checked but could not execute compiled.

## 14. Protocol machines: tables and shift DFAs

The projected `name_legal`, `name_next`, and `name_run` of a protocol
without a data record carry a compiler-known lowering
(`FunctionStatement.Lowering`, set by the projection, never the parser;
`112-protocols.md` §2a). The backend emits the ordinary signature and, in
place of the Oak body, the table form:

```c
static const u64 oak_utf8_transitions[256] = { ... };   /* shift rows, one per byte */
oak_Utf8State oak_utf8_next( oak_Utf8State state, oak_Utf8Step step ) {
  u32 next = (u32)( ( oak_utf8_transitions[ step.payload.Byte ] >> state.tag ) & 63u );
  oak_assert( next != 48u ? oak_Bool_True : oak_Bool_False, "Utf8", 0 );   /* 48 = 6 * sink */
  oak_Utf8State result; result.tag = next; return result;
}
```

The table is emitted once at file scope, after the prototypes, and shared
by the three functions. The dense form is `static const u8 T[states+1][symbols]`
with the sink row mapping every symbol to the sink, so `run` needs no
check inside its loop. Nothing is allocated, nothing is dispatched
indirectly, and the trap sits exactly where the branch tree's assertion
sat.

This is the first instance of the roadmap's milestone 9, "proven facts
into predictable performance": the declaration is the simplest thing the
user can write, the compiler chooses the implementation the hardware
prefers for input-driven steps, and `Oak.Protocol` (`spec/lean/Oak/Protocol.lean`)
proves the table entry is the declared first-match target
(`table_target`), the sentinel is exactly illegality (`table_sentinel`),
the deferred batch check reports exactly the declared result
(`runSink_correct`), and the shift rows decode what they store
(`unpack_pack`, bit-blasted). The compile-time guard evaluator is checked
against the interpreter by differential tests over every state and symbol
(`compiler/e2e_protocol_lowering_test.go`). Measured: the emitted UTF-8
validator runs at 0.5 ns per byte, the hand-written shift DFA's speed, six
times the branch tree the same declaration produced before
(`benchmarks/state-machines/README.md`). A machine with a `data` record
keeps the branch tree deliberately: measured on the same harness, a
candidate-line table (the first candidate line per `(state, step)`, the
group's guards tried in order) steps a nine-line guarded machine in 4.55 ns
against the tree's 4.10 — the guards over the record are data-dependent
branches in either shape and the table adds an indirect jump — so the
compiler-known lowering applies to machines whose guards are decided at
compile time.

A mixed-symbol machine (`112-protocols.md` §2a: payload-less steps beside
steps whose guards read a `u8` or `u16` payload) computes its symbol
before the lookup from three more file-scope tables: `bases[tag]`, the
step's first symbol; `classes[]`, one flat byte table holding every
step's payload classes (one entry for a step without a classed payload);
and `offsets[tag]`, the step's region in it. The payload is read from
every classed member of the step's union and the tag selects one
(`payload = step.tag == 1u ? (u32)step.payload.Byte : payload;` per
classed step, a `csel`, never a branch), then
`sym = bases[tag] + classes[offsets[tag] + payload]`. The step type's
constructors zero the value before storing the tag and payload
(`ADTType.ZeroInit`) so every such read finds defined bytes. Measured on
a nine-symbol machine, the emitted form steps in 1.0 ns against the
branch tree's 3.7–4.0 and 2.8 for a `switch` on the tag choosing a
per-step class table (`benchmarks/state-machines/` workload E).

## 14a. Library operations with builtin forms

The standard library `bits` package (`74-bits.md`) is ordinary Oak source,
and its bodies are its definitions. For 21 of its operations the C backend
emits the compiler builtin beside the Oak body, under a preprocessor gate
that holds where the builtin is an instruction of the target
(`codegen/bits_realization.go`): `__builtin_popcount`, `__builtin_clz` and
`__builtin_ctz` behind a zero test, the overflow builtins for carry and
borrow, and an `unsigned __int128` product for `mul_wide_u64`. The
instruction then does not depend on the C optimizer recognizing a
shift-and-mask sequence, which `-O1` — the default — does not do for the
population count.

Unlike the protocol tables of §14, nothing marks these functions in the
syntax tree: the substitution is keyed to the embedded library source (the
context the module loader stamps on `<stdlib>/bits.oak`) and to a pinned
fingerprint of each function's body and of the bodies it is defined
through, so a user package of the same name keeps its bodies and an
edited library body falls back to itself until its proof and pin are
renewed. It is admitted under
`75-standard-library.md` §11 and §18 because each builtin form is
transliterated and proved equal to the extracted Oak definition for every
operand in `spec/lean/Oak/Stdlib/BitsRealization.lean`, with the emitted
text pinned to the transliteration by `codegen/bits_realization_test.go`
— the arrangement of the checked-arithmetic helpers (`20-types.md`
§11.1a). `-DOAK_PORTABLE_INTRINSICS` selects the Oak bodies. A gate is
off wherever the builtin would be a runtime-library call (`__clzsi2` on
Cortex-M0+, `__popcountdi2` on RV64 without Zbb, `__multi3` on wasm32),
so the builtin forms add nothing to the list of §2a.

## 15. Evaluation order

`10-syntax.md` §3d fixes left-to-right evaluation within an expression;
C fixes nothing of the kind, and the operands of `oak_add_u32( a, b )`
and the arguments of every call are evaluated in whatever order the C
compiler prefers. The backend closes the gap at every statement position
(`codegen/sequence.go`):

- **Groups.** The operands of an operator, the receiver and arguments of a
  call, the elements of an array literal, the fields of a record literal,
  the operands of an index and the bounds of a slice form one
  *unsequenced group*: siblings C may reorder. The callee of a call is a
  member only when the call evaluates it: a receiver, an element of a
  table of functions. A name is not one, whether it names a function or a
  form the backend lowers by its spelling: a member of a compiler-known
  library, with its bracket or without (`c.own[u8]`, `c.msg_send[(c.Int)
  -> c.Ptr]`, `c.disown`, `arm64.clz32`). Such a name has no C expression;
  the arguments of the form are its group, as a call's are.
- **Sensitivity.** A member is *effectful* when it contains a call the C
  compiler may move — a program function, a method, an extern, an atomic
  or runtime builtin, or any callee the backend does not know — and
  *sensitive* when it is effectful, or reads a global, or reads a
  variable an effectful sibling may write through a span, an address
  argument or a method receiver. Casts, conversions (the `c.T(x)` of
  `92-ffi.md` §2.2 among them), checked arithmetic, float intrinsics,
  `len`, borrow constructions, layout queries and plain reads no sibling
  can write are pure and stay inline.
- **Sequencing.** When a group has two or more sensitive members, each is
  evaluated into a temporary `T oak__seq_N = member;` before the
  statement, in source order — a member's own inner temporaries first —
  and the statement reads the temporaries. `T` is the type the checker
  recorded for the member (`TypeChecker.ExpressionTypeAt`, keyed by
  position so lowering's rewrites keep it); a member with no C spelling
  falls back to `__typeof__`, which the golden corpus keeps at zero.
- **Forms lowered in place.** A library call that is not a conversion (an
  instruction function of `arm64` or `simd`, `c.disown(b)`) is lowered
  where it stands and is never a temporary. When the members beside it
  are evaluated ahead of the statement, each operand of it that has an
  effect, can trap, or reads what a sibling may write is evaluated in the
  form's place among them, and the form reads the temporaries: in
  `three(a(), arm64.clz32(b()), d())` the calls run a, b, d. A form whose
  lowering names an operand twice takes it as the parameter of a helper
  (`c.borrow_string(p)`, `92-ffi.md` §2.7.4), so the operand is evaluated
  once however it is written. The name of a form that reaches a temporary
  all the same stops the build with an internal error at the form's
  place. Not yet ordered: what such a call does itself (a barrier of
  `arm64`, the bounds check of a `simd` load) against its siblings, and an
  operand of it in a group where no other two members are sequenced.
- **Conditional contexts.** Nothing is hoisted out of a match arm or the
  right operand of `&&`/`||`. When one of them needs sequencing, the
  construct is emitted in statement form — `T t;` then `if ( c ) { ...
  t = a; } else { ... t = b; }`, with each arm sequencing its own
  operands — and the statement reads `t`. A `while` condition that needs
  sequencing becomes `for ( ;; ) { temporaries; if ( !( cond ) ) {
  break; } body }`, so its operands are re-evaluated every iteration in
  order.
- **Statement-only values.** Two value forms have no C expression and
  always take the statement form, whatever their operands do: a match on
  a sum type, whose arms need tag guards and payload bindings, and a
  block with statements ahead of its value. Wherever one is an operand —
  an argument of `assert` or of any call or builtin, an operand of an
  operator, the right side of `&&`/`||`, a `while` condition, an index, a
  field or element initializer, another match's scrutinee, a theorem's
  or a quantifier's body — the enclosing statement declares `T
  oak__seq_N;`, fills it by the statement-position match structure
  (the scrutinee evaluated once, exactly one arm selected, payload and
  catch-all bindings declared inside their arm, each arm ending in the
  assignment of its value), and reads the temporary. `T` is spelled from
  the checked type, since no C expression holds the value for
  `__typeof__` to read: by the names of the sequencing rule above, by the
  monomorphized name for an instance of a generic sum, and as its
  declaration would spell it for an array, a view or a span whose element
  is a function type or such an instance. A value that is itself a
  function takes the pointer's declarator (§9). The temporary's name is
  the backend's own, so no binding of an arm can capture it. A
  variable named bare ahead of such a member, which the member may
  assign, is read into a temporary first. A quantifier's body in this
  form is evaluated inside the quantifier's loop, once per assignment of
  the binders. Where no statement position exists (an index inside an
  assigned field path, `ps[m].a = v`), the build stops with an error at
  the match's line and column; the C compiler never sees a placeholder.

The lowering is proportional to the risk: a program with at most one
effectful operand per group, and no statement-only value inside an
expression, emits exactly the C it did before. The differential test
`compiler/e2e_evaluation_order_test.go` holds the interpreter and the
compiled C to the specified value for every construct above and for the
expression that exposed the gap; `compiler/e2e_match_value_position_test.go`
crosses every expression context with every statement-only shape and
requires each program to agree with the interpreter or be refused with a
located error; `compiler/e2e_foreign_arguments_test.go` crosses the forms
lowered by name (the foreign forms of `92-ffi.md`, the atomic operations,
the layout queries, an instruction function of each library) with every
shape of argument, a call, a conditional, a match, a block and a field of
a call's result among them, and requires each program to build and to
agree with the same program with its operands bound to locals first.

## 15a. The depth of the emitted C

A C compiler reads its input by recursion, as the parser of Oak does, and
has limits of its own. clang refuses a file whose brackets (parentheses,
subscripts and braces) nest deeper than 2,048, and its stack ends before
that for some forms. The limits of Oak's parser (`10-syntax.md` §15) do
not keep a program under them: they allow 1,024 levels of nesting, and a
row of 100,000 operators or of 32,768 early returns, which is flat as it
is written and a tree as deep as it is long. Emitted the way the tree
nests, 3,000 guard clauses were 3,000 nested blocks, and a sum of 2,000
terms a call inside a call 2,000 deep: `oak vet` accepted both and the C
compiler stopped, at its bracket limit for the first and on a signal for
the second. The backend therefore emits flat what the source wrote flat,
and bounds the depth of what it emits (`codegen/codegen.go`,
`codegen/sequence.go`):

- **Early returns.** A conditional in return position is an `if` whose one
  branch stands inside its braces and whose other stands after it, at the
  depth of the `if`: `if ( c ) { return e; }` and then the rest. The
  branch inside never runs into the one after: in a function that returns
  a value it ends in a return, the continue of a tail call or a trap on
  every path, and in a function that returns nothing it ends in `return;`.
  The branch after the `if` is the second, or the first when it is the
  first that goes on and the second that only leaves (`ok ? { } | { return
  e }`), and the `if` then tests `!( c )`. A run of guard clauses
  (`10-syntax.md` §2e) is in this way a run of `if` statements, however
  the lowering nested it. Where a branch of a function that returns a
  value is not known to leave, the conditional keeps its `else`.
- **Arms of a sum type.** A match on a sum type in return position puts
  each arm in a block under its guard, where its binding is declared. The
  statements after `o ? .None => { return e } | .Some(v) => { }` and after
  `x := try f()` (`10-syntax.md` §2d) are in the arm that went on, so a
  run of them is an arm in an arm. Past 64 arms inside one another
  (`maxArmNesting`) the last arm of a match stands after the guards: `if
  ( !( o.tag == Some ) ) { __builtin_trap(); }`, then the binding and the
  arm, at the depth of the guards. An arm whose binding repeats a name in
  scope keeps its block, as does one that is not the last.
- **Arms of one match.** The arms of a match in statement position are an
  `if` and an `else if` for each arm after it, and those of a match over
  literals that is an operand are a conditional operator for each. A C
  compiler reads either chain by recursion, one level for each link. A
  match of more than 256 arms (`maxChainedArms`) is not chained: each
  guarded arm is an `if` of its own that ends in `goto oak__join_N;`, the
  label stands after the last arm, and as an operand the match takes its
  statement form. A later guard is evaluated only when no arm before it
  matched, as in the chain. In return position each arm leaves and the
  arms were side by side already.
- **Operands.** One C expression nests at most 128 levels
  (`maxOperandDepth`), counted as the parentheses, argument lists,
  subscripts, casts and conditional operators that the emitted forms put
  around their operands. An operand that deep is evaluated into a
  temporary `T oak__seq_N = operand;` before the statement, by the pass
  and with the types of §15, and the statement reads the temporary: a
  long sum is a run of temporaries, each the sum so far. The order of
  §15 is kept. When the members of a group that could observe an order
  have their temporaries, at most one member still has an effect or can
  trap, and C evaluates it before the operator that reads it; every other
  member is pure, so the moment it is evaluated cannot be told. A checked
  operation that traps therefore traps at the same term. An arm of a
  conditional and the right operand of `&&` or `||` are not hoisted out
  of for depth, as they are not for order: one that is too deep makes the
  construct take its statement form, where each arm is a statement
  position of its own. An operator over integer literals is emitted as
  the constant it folds to and has no depth. What stands under `&` is
  storage and is not held by value.

The scope table of the emitter follows the same shape: a branch that
stands after its `if` declares its names in the table of the block the
`if` stands in, and no table is copied for it.

**The limits these stay under.** Measured on darwin/arm64 with the forms
the backend emits, each alone in a function. Apple clang 21.0 and LLVM
clang 23.1 read 1,100 nested parentheses and end on a signal at 1,200;
they read 350 nested casts `((u32)( x ))` and at 400 report `stack nearly
exhausted` and end the same way, and they read 150 nested checked indexes
of an owned array and not 200 (the index helper is a macro that puts five
levels around its operand). A complement `((u8)~((u8)( x )))` is a cast
inside a cast (§7) and counts as two: they read 190 of them nested and not
200.
Both refuse brackets nested deeper than 2,048; the clang of zig 0.16 reads
every form up to that limit. A chain of `else if` ends Apple clang between
3,000 and 5,000 links. Under blocks nested as deep as the bracket limit
allows, the two clangs read 128 nested casts and not 200. So a level
counts for what it costs the compiler that reads the least (a parenthesis
as one, a cast or a unary operator as more, a checked index as eight), and
128 levels are an eighth of what that compiler reads in a function that
nests nothing and a quarter of what it reads under the deepest blocks.
GNU gcc 16.2 has no limit on brackets and reads 20,000 of each nested
form (10,000 casts) before it ends on a signal. The deepest expression of
the prover's solver (`prove/solver`), 24 conditionals each in the second
branch of the one before, measures 96 levels, and no function of it nests
64 arms or matches 256, so the C emitted for the solver holds no such
temporary, no arm after its guards and no arm set apart: it differs from
what it was by the conditionals in return position alone.

**None of this is a rule of the language.** The values, the traps and the
order of evaluation are those of §15 and of `10-syntax.md` §3d, whatever
the depth; the constants are this backend's, chosen under what the C
compilers measured take.

**Not bounded here.** A program whose own nesting is at the parser's limit
is emitted as deep as it is written, a block for each nested block, loop,
conditional and arm, which is within what the C compilers measured read.
What the C compiler makes of a function that is flat and very long is the
C compiler's: Apple clang 21.0 ends on a signal in its optimizer (the pass
`IPSCCP`, at the end of its stack), at `--opt 1` and above, when a call
passes a constant to a function of about 16,000 guard clauses, of a match
of 20,000 arms or of a chain of 20,000 floating-point terms. `--opt 0`
builds each, and LLVM clang 23.1 builds the guard clauses.

## 16. The optimization system

The rules a backend optimization obeys, restating `05-ergonomics-and-cost.md`
"The mechanical backend" for the compiler's own passes. The design note is
`docs/notes/optimization-2026-09.md`.

Executable-oriented compilation has an explicit specialization boundary.
The leaf inliner validates original calls and transforms the source before
specialization. Transforms that need concrete types and values run after the
specializing checker has produced the monomorphic program. A changed
post-specialization program is checked again before any backend consumes it,
and held to the types the first check gave it (§16a).
The specializing checker remains the authority for template ownership,
resource, extent, and per-expression facts: a post-specialization rewrite may
reuse those checked nodes and facts, but a fresh check cannot manufacture their
provenance after the templates have been erased. When prior normalization has
exposed a mangled generic-ADT name, the validation clone alone receives the
matching monomorphic declaration synthesized from the specializing checker's
recorded instantiation and the declared template through the ordinary checked
type-substitution routine. It neither accepts candidate-invented type names nor
adds the validation declaration to the emitted program.

The target-independent middle-end substrate is `optir/`. Its primary form
retains scalar operations, explicit effects and facts, structured `if` regions,
and pre-test `while` regions with explicit loop-carried values. Its canonical
CFG projection represents joins and loop recurrences as typed block arguments.
Projection is deterministic and fails closed through an independent verifier
for definitions, dominance, same-block order, reachability, terminators, edge
arity/types, Bool conditions, and return types. `Compilation.OptIR()` connects
the ordinary checked semantic model to this substrate for concrete scalar
functions: fixed-width integers, Bool, unit, local assignments, structured
branches and short-circuiting, exhaustive Bool matches, pre-test loops with
explicit carried locals, value-preserving integer widening, and effect-marked
calls. Reads and whole-cell assignments of checked package globals whose types
are Bool or fixed-width integers project as explicit region operations. A call
mixed with those operations is admitted only when its exact direct internal
callee and every transitive callee successfully project with no checked global
writes outside the closed scalar-global vocabulary. A summary is empty
`NoModRef` or an exact typed set of nonvolatile scalar-global may-effects:
`Ref`, `Mod`, or `ModRef`. Summary writes are always partial definitions—never
definite whole-region replacements—because a callee may execute its assignment
conditionally. Foreign, bodyless, or recursive call graphs receive no such
summary. Arrays, spans, pointers, partial accesses, methods, kernels, protocol
lowerings, and richer algebraic forms are per-function refusals, never partial
projections.

The SCCP analysis validates its operation vocabulary before computing exact
constants and executable CFG edges. Its folds use Oak's exact fixed-width
signed/unsigned arithmetic and trap boundaries rather than host or target
arithmetic. Closed total operations additionally admit exact-SSA self
subtraction/XOR and integer/Bool reflexive comparisons, multiplication/AND by
zero, and OR with width-correct all-ones. Absorbing transfers wait for both
operands to leave lattice-unknown, preserving monotonicity when a later phi
input changes an apparent absorber. They do not apply to floating point,
division, shifts, unknown attributes, or effectful operations. Calls, loads,
and traps producing now-unused operands still execute on reachable paths.
A separate, bounded transform consumes only exact independently
recomputed evidence to replace known closed total-pure results, select known
branches, remove unreachable blocks, and clean SSA blocks/trampolines. It
preserves effectful and trapping operations and independently verifies its
output. Before GVN, bounded fixed-point cleanup first removes unused non-entry
block parameters and their exact incoming edge positions, then removes a
phi-like block parameter only when every explicit incoming edge supplies the
same dominating SSA value (or the parameter itself on a loop backedge). Entry
parameters are excluded because their ABI inputs are implicit CFG predecessors.
Operations, terminators, edge arguments, and proof facts are all uses. Each
cleanup independently verifies the rewritten CFG. Dominance-scoped
GVN and fixed-point DCE produce another verified CFG from a closed vocabulary
of total pure scalar operations. Plain
copies share a value number; exact commutative integer/equality operations and
inverse order comparisons receive one canonical key. Result types and ordered
attributes remain exact, and any unknown attribute disables operand
normalization. Proof facts move only when valid at the retained dominating
definition. Calls, traps, memory, synchronization, unknown operations, and
every explicitly effectful operation remain roots. The first region-memory SSA
substrate consumes explicit checked region metadata beside operation effects.
It gives each region deterministic entry/definition/join versions, expands an
opaque call to a clobber of every declared region, gives an authenticated
`NoModRef` call no memory version or access, and represents an authenticated
`Ref` call as exact reads that consume but do not define region versions.
Authenticated `Mod` and `ModRef` calls create new partial definition versions;
their incoming versions stay live whenever the output memory version is
observed. It handles loop phis and binds its independently recomputed evidence
to exact CFG and metadata fingerprints.
Missing or inconsistent Mod/Ref information fails closed. A second analysis,
under an explicit list of regions observable at normal return, propagates live
definitions through reads and join/loop phis and reports overwritten exact
writes as dead candidates. Partial writes keep their predecessor live; volatile
accesses are roots. A separately verified DSE transform can now remove a dead
operation only when it is the closed `store.region` form and metadata certifies
one whole-region, nonvolatile write. It rewrites operation sites and metadata,
then rebuilds MemorySSA. A separately verified load-forwarding transform
removes only canonical nonvolatile region loads whose exact MemorySSA input
proves the same typed value is already available from a dominating load or
whole-region store. For a closed join or loop phi, it proceeds when every real
predecessor has the exact typed value: either the operand of a direct
whole-region nonvolatile store defining that incoming version or a canonical
load of that version which dominates the predecessor terminator. It may instead
materialize exactly one unavailable input when that input is the entry-memory
version. An unconditional predecessor receives the load directly. When exactly
one arm of a conditional targets the phi, the transform creates a dedicated
block, redirects only that arm, and carries the arm's existing SSA arguments
unchanged from the split block to the phi. Regions needing the same edge share
one split block. All promoted phi inputs follow that final edge, including
already-available values and phis planned before the split was requested.
Different target blocks retain different splits; the one-missing-input limit
applies separately to each region phi. The transform moves the removed
canonical load's checked source/access identity to the edge block; it neither
synthesizes authority nor executes the load on another arm. It creates one
fresh typed parameter in the phi block and appends the corresponding value to
each edge. Loads in that block and blocks it dominates can share the parameter,
allowing one preheader load and a latch store to carry a value through a loop
body and its exit. Conceptual function-entry inputs, ambiguous two-arm edges,
multiple unavailable inputs, partial stores, call definitions, missing edges,
type mismatches, and exhausted value or block identities fail closed. The
report records both removals and insertions, including the original predecessor
and whether the insertion required a split.
The transform resolves later-removed predecessor loads before materializing
edges, drops facts bound to removed SSA values, rewrites all uses and metadata
sites, and rebuilds MemorySSA. A composed backend regression reprojects the
moved checked authority over a split CFG, rebuilds MemorySSA, lowers it on both
AArch64 and RV64, and requires clean seam admission plus a proven semantic
verdict. Shared-edge regressions cover two moved loads, mixed available and
moved values in either planning order, dominating stores and loads, both
conditional arms, existing SSA arguments, distinct targets, last-block-ID
reuse, and rejection of duplicated checked authority. The shared two-region
CFGs also pass both selectors and receive proven semantic verdicts; the store
arm reaches a join with no remaining region loads.

After memory forwarding, one `optir.memory-cleanup` artifact runs SCCP rewrite
followed by phi cleanup, GVN, and DCE. This bounded composition folds arithmetic
and branches newly exposed by forwarding and removes redundant promoted
parameters. It then rebuilds checked projection, MemorySSA, and definition
liveness for `MemoryCleanup.ScalarCFG`, removes newly dead whole-region stores,
and runs pure DCE on `MemoryCleanup.DeadStores` to remove unused store-value
producers. Reachable readers, live-out writes, and effectful calls whose results
are now unused remain observable. The existing DSE verifier checks the exact
rewrite; no pre-forwarding liveness is reused. The composition authenticates
the input before deleting any access or call. Pure DCE publishes
`MemoryCleanup.DCECleaned`; fresh loop analysis for that exact snapshot then
feeds one pure LICM pass. Memory promotion and phi elimination can expose
invariant scalar chains that the earlier LICM could not move. The existing
closed, total, pure vocabulary and canonical-preheader rules still apply:
this pass does not move memory, calls, potentially trapping operations, or
loop-carried arithmetic. `MemoryCleanup.LoopMotion` records the moves. Checked
authority is reprojected and MemorySSA rebuilt over the final CFG.
The compiler exposes the original forwarding result as `ForwardedLoads` and
the cleaned candidate as `MemoryCleanup.CFG`; `FinalMemoryProjection` and
`FinalMemorySSA` describe the latter. Native selection independently replays
cleanup, checks facts on every intermediate snapshot, and derives bindings,
active call certificates, and fingerprints from that final CFG. A removed unreachable
path may remove a region from final metadata; if no regions survive, selection
uses the ordinary scalar path. The original source and its callees still
supply global declarations for semantic verification, including cells whose
accesses disappeared. These declare arbitrary entry state, not initializer
facts, and do not reintroduce machine accesses.
Direct RV64 lowering also retains the reachable callee-global declaration
closure, matching AArch64, so its ABI template can authenticate call-only
regions before OptIR selection and its identity body can be verified.
Regressions require proven AArch64/RV64 selection, host/QEMU execution,
wrapping `u8` arithmetic, absence
of relocations for the removed call/global, and a mismatch when the source
write is made reachable. Additional regressions require newly exposed store
removal, deletion of dead multiplication, retention of reachable readers and
effectful producers, and rejection when only the final global state changes.
The post-memory LICM fixture composes memory promotion with scalar motion and
hoists a multiplication. Both target regressions require seam admission,
semantic proof, and encoding of the SSA candidate, with no multiplication or
load in its native loop. Normal cost selection remains unchanged: RV64 selects
the SSA candidate for this fixture; AArch64 can retain its cheaper existing
bottom-tested form. Host/QEMU execution covers zero/one/multiple iterations,
changing global state, and wrapping values.
Changed loop arithmetic must not receive a proof; a variant with an observable
constant offset must produce a definite mismatch. These tests distinguish a
proof from finite witness agreement rather than treating them as equivalent.
This is one cleanup round, not a memory/scalar fixed point; final seam
admission and semantic translation validation still gate
emission.

The
scalar-global projection first binds metadata to
the exact structured operation identity while constructing CFG operation
sites. It then independently resolves each projected operation's opaque access
ID against a separate immutable typechecker-backed authority: source, region,
access kind, scalar type, whole-region contract, and volatility must all match,
the two projections must agree, and missing, duplicated, forged, or stale IDs
fail closed. The same authority may carry an exact call-site record binding its
source, resolved callee, and transitive summary fingerprint. That fingerprint
also covers the canonical typed effect set, while child summaries bind the
exact callee graph recursively; absence never implies any effect grade.
Authority is an upper bound after verified
rewrites, so a removed operation may leave an unused record, but every active
operation must resolve exactly once. The record constructor seals transport
identity only. Production additionally constructs a closed call-summary
certificate from the final optimized root CFG and every reachable callee's
original checked CFG and authority. A standalone OptIR checker defensively
copies that graph, reprojects every node, rejects cycles, missing children,
duplicate or unreachable nodes, requires exact authority coverage on every
callee, recomputes canonical per-region joins bottom-up, and compares every
call record's claimed fingerprint and accesses with the derived child. The
root alone may retain unused upper-bound records after verified rewrites. Its
deterministic child-before-parent proof trace is also checked by a smaller
consumer which reads no CFG or hash: it admits unique names, exact summaries
of already accepted children, exact typed per-region effect joins, a final
root, and no unrelated nodes. A single checked CFG-order projection now feeds
both summary derivation and the proof trace; there is no second unchecked ID
scan. It rejects missing, unknown, duplicated, or simultaneous access/call
IDs, moved sources, mismatched direct shapes or callees, and every untagged
closed memory opcode or opaque effect. Exact mode proves every non-root
authority record remains active; upper-bound mode permits only removed root
records. `Oak.OptIRMemoryAuthorityProjection` models this structural
operation-to-authority seam and proves exact active membership, exact-mode
coverage, source/shape/callee inversion, and composition with the exact
summary fold. `Oak.OptIRCallSummaryCertificate` models the following trace
consumer and proves exact reachable read/write bits, closure, and topological
acyclicity. Bounded Go tests pin representative projection, effect-join, and
graph decisions to Lean examples. The Go boundary additionally checks the
concrete CFG/SSA, source representation, opcode/effect/arity and value types,
authority construction, fingerprints, and callee-summary claims. Those
details remain outside the structural models, so the pins are not a universal
implementation refinement. Its
length-delimited certificate fingerprint binds the exact final root CFG,
root authority, every reachable callee CFG/authority, and every derived
summary. Both production region-memory selectors rerun the checker; a final
active call whose summary feeds RegionMemorySSA without a certificate, a
certificate with no such active call, or a template whose function identity
differs from the root fails closed. A call-only `NoModRef` CFG consumes no
memory-summary fact and stays on the ordinary call path. The certificate is
also part of candidate and materialization identity. It authenticates the
internal consistency of the compiler-supplied checked projection graph; it
does not independently re-lower Oak source or identify the actual machine
callee. Final semantic translation validation remains the independent
source/body shipping gate. Every
package-global region is observable at normal return. Projection, MemorySSA,
liveness, evidence, DSE, and load forwarding are exact typed artifact-DAG nodes
after LICM; each transform independently reruns its complete verifier before
publishing a candidate. Changed final CFGs now enter AArch64 or RV64 native
search for closed acyclic control flow containing exact scalar package-global
reads and whole nonvolatile writes; direct scalar calls may be present only
with authenticated exact `NoModRef`/`Ref`/`Mod`/`ModRef` summaries. A `Ref`
call keeps the definitions it observes live for DSE without clobbering
load-forwarding facts. A write-bearing call creates a new partial memory
version, retains its predecessor conservatively, and blocks forwarding across
the call. Every summary causes callee-only globals to be retained in the
selected machine body without synthesizing caller memory operations. Both
targets also admit
exactly one call-free canonical natural loop with a unique preheader, conditional
header, straight-line body/latch, backedge, and return exit. RegionMemorySSA
must contain the header phi joining entry memory with the exact body-store
definition, and selection independently rechecks it. When no preheader load
already supplies the entry value, load forwarding moves one authenticated body
load to the unconditional preheader edge, promotes the phi to an SSA loop
parameter, and removes the body and exit loads. The result has one preheader
load and one body store. The resulting AArch64 and RV64 fixtures pass `asm.Check`;
`asm.Verify` proves both their returned values and the package-global state
they write against the corresponding Oak loop body. If promotion gives the
same Oak value both a result-register carrier and a global-cell carrier, the
verifier adds the global alias only after separately proving exact header
equality and one-step preservation; a divergent store refuses. RV64 recognizes
a scalar-global address only through exact `la` provenance. Direct positive
and negative verifier tests prove the correct loop and refute a wrong store,
closing the former trusted boundary for RV64 package-global loop-carried state.
Arbitrary, nested, multi-latch, and multi-exit memory loops refuse. Each
selector independently reprojects the
immutable checked source-access authority over the exact final CFG, verifies
rebuilt MemorySSA, and resolves opaque regions only through
typechecker authority. The resulting descriptor must match a global
already authorized by the assembler template. Bool and signed/unsigned
8/16/32/64-bit cells use their exact ABI widths and canonical load extensions.
The target's independently verified register plan, typed aligned spill frame,
and reserved scratch discipline compose with those accesses. The resulting
authority and final projection fingerprints are part of materialization
identity. The resulting body still requires seam admission and a
semantic-verifier verdict before selection. Broader memory loops, aggregate
regions, multiple unavailable phi inputs, broader load placement,
conceptual-entry loop phis, partial/call-written versions, definite-write
summaries, and calls in memory loops remain open; exact
recursive `NoModRef`, `Ref`, `Mod`,
and `ModRef` may-effect summaries and their standalone graph checker are
implemented. Every OptIR direct call now carries its nonzero SSA result ID as
non-emitted machine metadata. After all cleanup, register reallocation, and
scheduling, candidate admission independently re-verifies the exact CFG and
block-layout evidence, then requires the final AArch64 `bl` or RV64 `call`
occurrences to be an exact permutation of the CFG's `{site ID, callee}`
authority. Untagged, duplicated, missing, added, retargeted, malformed, or
indirect calls fail closed before a cached or fresh semantic verdict can
license selection. `Oak.OptIRMachineCallIdentity` proves the small
collection/permutation checker; bounded production pins cover both targets
and every refusal shape. This closes static machine-callee occurrence identity
for all current scalar OptIR calls, including the certificate-bearing memory
path. It does not prove call placement, dynamic invocation count, argument ABI
correctness, callee implementation equivalence, or non-OptIR lowering.
Universal concrete CFG/validator-to-Lean refinement and source re-lowering
remain TCB-closure work.
`Compilation.OptIR()` returns
the original CFG, SCCP evidence and rewritten CFG, later candidates, and each
deterministic report. Its
loop analysis reports dominators,
back edges, natural-loop structure and nesting, canonical preheaders, and typed
affine loop-carried recurrences. A unique continuation comparison is normalized
around the induction value; an exact constant trip count is reported only when
fixed-width range reasoning proves that every update through loop exit avoids
wrap. Symbolic, multi-exit, and wrapping cases remain unproved rather than
borrowing mathematical-integer semantics. Its LICM candidate runs after
GVN/DCE and moves only closed total-pure operations whose operands are
available at a canonical preheader. It does not speculate division, remainder,
shifts, calls, memory, effects, unknown operations, or relational/path-local
facts; a result-local `checked.type` fact may move because it is identical to
the SSA result type. That fact is no longer self-authorizing metadata: its
opaque ID, scope, witness, dependencies, and type must match immutable
authority exported by the specializing typechecker after projection and after
every SSA rewrite. The cloned output is independently verified and carries a
deterministic movement report. A changed post-LICM CFG is now an AArch64 or
RV64 native candidate. Target-neutral SSA liveness/interference analysis assigns
abstract colors; dead block parameters may share a color only with one another,
while live and conditional-edge values remain distinct. A deterministic
target-neutral spill planner partitions high-pressure SSA values between colors
and typed/aligned abstract stack slots, never spills ABI precolors, and
independently verifies interference and safe slot reuse. AArch64 materializes
the plan in an overflow-checked, 16-byte-aligned frame bounded to 4080 bytes,
using width- and signedness-correct traffic plus register/slot parallel copies.
For the canonical pre-test spill-loop shape shared with RV64, allocation keeps
the Bool predicate in a register so only verifier-supported word/doubleword
frame state crosses the backedge; a loop-carried `u32` fixture is proved from
Oak body through the emitted AArch64 loop.
For AArch64, a fingerprint-bound target-independent analysis may replace a
spilled constant or a bounded copy chain rooted in one with reconstruction at
each use. A target cost check keeps expensive literals in their slots; accepted
recipes remove the corresponding frame storage and traffic and are checked
again during selection. RV64's consumer is narrower: an acyclic CFG with no
effect except the closed direct-call form may materialize, as may one exact
call-free natural-loop shape with a unique preheader, conditional header,
straight-line latch, and return exit. The loop predicate is kept in a register;
only aligned four- and eight-byte spill slots may cross its backedge. Nested,
irreducible, multi-latch, multi-exit, narrow-slot, and unfamiliar cycles refuse.
RV64 verifies the same plan again, checks canonical slot widths and alignments,
lays out a 16-byte-aligned frame bounded to 2032 bytes, and uses reserved
`t5`/`t6` scratches for at most two ordinary spilled operands. Loads preserve
the target's canonical signed/narrow representation, each spilled result is
stored immediately, spilled conditions reload explicitly outside the loop
slice, and simultaneous register/slot copies materialize SSA edges and call
arguments. On acyclic CFGs, independently verified spilled Bool/integer
constants are reconstructed when their exact RV64 encoded-word cost is no
greater than one definition store plus their use loads; fully reconstructed
slots leave the compacted physical frame, while a shared slot remains if any
resident value needs it. Copy-chain and cyclic rematerialization, and broader
RV64 loop spill traffic, still refuse.

Each selector maps colors to caller-saved registers, destroys block arguments
with edge-local parallel copies, and selects the closed Bool and
8/16/32/64-bit total-integer vocabulary. AArch64 narrow values are normalized in
W registers. RV64 maintains the psABI's canonical sign-extended 32-bit
representation and explicitly zero-extends `u32` when widening to `u64`; Bool
and narrow ABI inputs are canonicalized before use. Both selectors also admit a
first closed call slice: the target must be a known direct Oak function, with
zero through eight matching Bool or 8/16/32/64-bit scalar arguments and exactly
one matching scalar result. Its OptIR operation must carry exactly `EffectCall`
and one nonempty `callee` attribute, with no other effect or attribute metadata.
Because every allocatable color is caller-saved, every other non-unit value
must be dead across the call. An admitted calling body saves and restores
AArch64 `x30` or RV64 `ra`, places zero through eight arguments simultaneously
in the integer ABI registers with a cycle-safe parallel copy, and reapplies the
target's Bool/narrow normalization to the result. Both selectors may source
arguments from verified spill slots and compose spill storage with the link-
register save in one checked frame. RV64 keeps its slots below a dedicated
sixteen-byte save area and caps the combined frame at 2032 bytes. A ninth or
stack argument refuses, as do unknown, indirect, method, generic, external, or
multi-result calls, other effects, traps, unauthenticated source-memory/call
combinations, stack parameters, unfamiliar operations, an oversized frame, or
unsupported RV64 pressure. When checked scalar region memory is present, the
production selector reprojects immutable call authority over the exact final
CFG and accepts only zero-access `NoModRef` or exact typed nonvolatile partial
`Ref`/`Mod`/`ModRef` sites. Every site must resolve each region through the
checked authority and exact pre-authorized assembler global; the selector
retains those globals but emits no caller memory operation for the summary
itself. Caller-supplied
metadata, unknown clobbers, stale call IDs, changed callees/effects, and mutated
projections refuse, as do all memory-carrying calls in cyclic CFGs. The ordinary
call frame, live-across-call restrictions,
seam checker, and semantic verifier remain unchanged; target tests require both
the callee and package-global state to appear in a proven verdict.

A target-independent block-layout analysis assigns neutral branch weights
except for loop continuation/backedges, which receive a qualitative 8:1
preference. Its exact-fingerprint proposal is a verified permutation and never
changes CFG edges. The AArch64 selector consumes only the order: unconditional
branches to the next block disappear, and a copy-free conditional uses
`cbz`/`cbnz` with the preferred successor as fallthrough. SSA edge copies remain
explicit. The direct lowering remains the identity,
and `optir-emit` is verifier-gated: it ships only after seam admission and a
proven or witnessed semantic verdict against the Oak body; the evidence grade
is retained and reported rather than conflated with proof.

Compiler stages, analyses, candidates, and verification verdicts are not yet
one end-to-end dependency DAG, but the generic OptIR analysis chain and native
candidate path from materialization through selection now use the immutable,
versioned artifact graph.
Analysis and transform nodes name the exact input IR artifact, typed edges
state prerequisites, mutations create new versions, and invalidations follow
only affected edges. Cheap structural admission and costing precede expensive
verification because neither can authorize code; native selection now depends
on candidate, clean admission, cost, and verdict artifacts for every body it
may return. This is also the concurrency boundary: independent ready analyses
may run in parallel without sharing mutable IR. `opt/artifact.go` implements
derived versions, exact-once deterministic executors, cancellation, and the
process-local cache. Native proposal enumeration and linear source stages
remain outside the graph. The design is
`docs/notes/optimizer-artifact-dag-2026-09.md`.

1. **Licensed removals only.** The compiler removes a check, a guard, a
   copy, a reload, or a trap only on a fact it has proved: an index under
   its extent (§8), a value within its refinement, two spans that cannot
   overlap (`50-borrowing.md`), an alignment fact, a declared operator
   law (`20-types.md`), an effect row. Nothing is removed on a
   speculation, and an unproved case keeps its defined behavior.
2. **The mechanical layer is free.** Register assignment, instruction
   selection, and scheduling change neither meaning nor the costs
   `05-ergonomics-and-cost.md` makes visible; the backend may do them as
   it likes, on either lane, without a source spelling.
3. **Translation validated per body on the native lane.** A natively
   lowered body passes the seam checker and the verifier
   (`94-assembler.md` §9) whatever transforms produced it; a body they
   refuse is re-lowered without the transform, and the refusal is
   reported with the body. No optimization is trusted because its pass
   is believed correct.
4. **Facts cross the seam as facts.** A caller's proof reaches a callee
   only as a stated proposition on the callee's signature
   (`50-borrowing.md` extent propositions) or through inlining (§12);
   the native lane's checker admits an elision only from a fact it can
   read at the seam.
5. **Measured, with the verdict.** An optimization lands with the kernel
   rows it targets before and after (`benchmarks/native`,
   `benchmarks/kernels`) and the verifier's verdict for every body it
   touched; a row that moves while a verdict falls from proven is not a
   result. `--opt` keeps its one meaning (`115-tooling.md`): the C
   compiler's level, never Oak's.
6. **A win elsewhere is a gap here.** A case where C, Rust, or Zig is
   faster because it expresses something Oak cannot is filed as an
   expressiveness finding (`docs/checklists/performance.md` §0), never
   answered by a flag or a speculative pass.
7. **Candidates, not a pass order.** The native lane's transforms are
   proposals in a bounded candidate search (package `opt`,
   `compiler/native_search.go`; `docs/notes/optimizer-search-2026-09.md`):
   the plain lowering is the identity candidate and always in the search;
   each transform names the facts it consumes with the provenance it
   needs (`nativegen.Transforms`: check elision needs an index the
   typechecker proved, reduction unrolling the operator's associativity
   law), and proposes a configuration from a candidate; a static cost
   model orders the admitted bodies; the checker and the verifier judge
   them in that order; the first body to prove is kept, the plain
   lowering validated last and preferred only when nothing else earns
   as strong a verdict — so no body ships on a verdict weaker than the
   plain lowering earns, and an admitted body the model prices near the
   plain one is preferred to it on a tie. The search records an
   optimization report (`--opt-report`, `OAK_OPT_REPORT`): every
   transform taken with the fact that licensed it, every one set aside
   with the checker's or the verifier's reason, and the body's
   structural counts before and after. Cost is never correctness: a
   wrong estimate makes a body slower, and only the verdict decides
   what ships.

**The layers, and what checks each.** The system is three layers, each
verified against its input, the checks composing from source to silicon.

- **Layer A, body rewrites, one for every lane** (`94-assembler.md`
  §9.ag): transforms of the checked Oak body whose legality is a fact,
  not a machine — strength reduction of constant arithmetic, helper
  expansion, reduction unrolling, and the folds and idioms to come. Each
  rewrite carries its obligation: *decided*, proved per site by the
  bit-level decider as the theorem that the new expression equals the old
  on every input, or *law-backed*, a schema proved once in Lean and
  instantiated by a matcher. A site the decider does not prove is left as
  written. The rewritten body is what layer B lowers and the verifier
  judges, so "source equals rewritten body" is layer A's proof and
  "rewritten body equals instructions" layer B's.
- **Layer B, lowering and per-ISA optimization**: register homes,
  selection, addressing, pairing, if-conversion, peephole, on each lane's
  instruction stream, under the seam checker and the verifier; today a
  candidate search over the lane's transforms keeps the cheapest proven
  body (`docs/notes/optimizer-search-2026-09.md`).
- **Layer C, per-processor tuning**: cost tables keyed by the `--cpu`
  name, consumed by layer B's selection and scheduling; data, not passes,
  with no obligation of their own, since the verifier judges the tuned
  output and a wrong table costs speed, never meaning.

Layer A's rewrites are transforms of the search like the lane's own: the
identity candidate is the plain body, a transform proposes the rewritten
one, and the site theorems are proved once per body, not per candidate.
The `--verified` profile is the end-to-end mode: every body natively
lowered with a proven verdict, every layer-A rewrite applied decided or
law-backed — the layer applies nothing else, and reports the sites it
left as written — nothing left to C.

## 16a. What a rewrite of the checked program leaves

Every source rewrite of a build puts a part of an expression in the place
of the whole: the tail of a helper where its call stood, an operand where
its operator stood. An expression has its type from the position it stands
in as well as from what it is. A literal takes the type its position
expects (`25-type-inference.md` §3a). A conditional or a match is checked
arm by arm against the type its position expects and is a value of that
type, and only without a position a value of the type its arms share
(`20-types.md` §3.1). An operator reads a refined operand at its base
(`20-types.md` §12) and has the type of its wider operand, and the checker
gives an operator between an `int` and an `i32` the type `i32`. So the
part had its type inside the whole, and the whole stood in another
position.

**The rule.** A rewrite keeps the checked type of what it leaves: the part
that stands where the whole stood has the type the checker gave the whole,
and it has that type, and each of its parts its own, whatever stands
around it. And what a rewrite removes does nothing: it is a constant by
what the checker resolved it to, and not by how it is spelled. `oak vet`
runs no rewrite. A rewrite that does not hold the rule makes a build read
another program than the one `oak vet` accepted.

The rewrites, with what each removes and what gave a type to what it
keeps:

| Rewrite | It matches | It leaves | What typed the part | How the rule is held |
| --- | --- | --- | --- | --- |
| `source.inline.leaf.v1`, an argument (`compiler/inline.go`, `expand`) | `h(a)`, a call of a private leaf helper `h: (p: P): R` | `a`, where the body reads `p` | the declared type `P` of the parameter | `a` initializes a temporary declared `P`; or it is a name the caller declares `P`; or it is an integer literal and `P` a fixed-width integer, and it is written `P(a)` |
| `source.inline.leaf.v1`, the value (`rewriteSlot`, `hoister.walkCall`) | the same call | the tail expression of `h` | the declared result `R` | the tail stands only where the place is declared `R` (a declaration annotated `R`, or given that annotation; a name declared `R` that is assigned to; the result of a function that returns `R`; a temporary declared `R`), or where nothing reads it and it has its type by itself; elsewhere the call stays |
| `source.canonical.bool.v1` (`compiler/canonical.go`, `booleanIdentity`) | `!!x`; `x && true`, `true && x`; `x \|\| false`, `false \|\| x`; `x == true`, `true == x`; `x != false`, `false != x` | `x` | nothing: the operands of these operators are read without a position | `keepsItsType` |
| `source.canonical.integer.v1` (`compiler/canonical_integer.go`, `integerIdentity`) | `x + 0`, `0 + x`; `x - 0`; `x * 1`, `1 * x`; `x / 1`; `x \| 0`, `0 \| x`; `x ^ 0`, `0 ^ x`; `x << 0`, `x >> 0`; the zero or the one a literal, or the constructor of a machine integer type over it | `x` | the zero or the one, where it is read first; the position of the operator, where `x` is | `keepsItsType` |

The inliner runs before the check of the program the backends read, so
what it writes is checked; it holds the rule by where it puts a tail and
an argument, and its seams hold it to that (§9). The two passes of
identities run after that check. They ask one question, in one place
(`keepsItsType`, `compiler/rewritten_types.go`), before they replace an
operator by its operand:

1. The checker gave the operator and the operand one type. One type is
   the checker's identity of types and not a width: an `int` beside
   `i32(0)` is an operand of an `i32` sum, and a refined operand beside a
   zero is an operand of a sum at its base.
2. The operand has that type whatever stands around it. A name, a call
   (a constructor and a conversion are calls), an element and a field
   have; so have a comparison and a Boolean operator, whose operands no
   position types; so has an arithmetic or bitwise operator whose
   operand the checker reads first has, since that operand types the
   other; and so has a conditional of Bools whose arms have, since a
   Bool flows to no other type and a position that accepts one expects
   a Bool or nothing. A literal, a sign or a complement over one, an
   operator between literals and a conditional of integers have not: a
   position that accepts an integer may expect any wider one of its
   signedness.

What an identity removes is a literal `true`, `false`, zero or one, or
the builtin conversion of a zero or a one: a call the checker resolved to
the conversion (`ast.CallIntrinsic`). A callee that is only spelled like
a machine integer type is none. A program may name a refinement like a
builtin type (`u8: type = u16 where value > 5`), and `u8(0)` is then the
checked construction of the refinement, which traps outside its predicate
(`20-types.md` §12): `x + u8(0)` stops the program on every lane, and
until 2026-12-04 a build removed the operand and its trap. A type
parameter may be spelled like a builtin type as well
(`same[u8]: (x: u8): u16 = x + u8(0)`), and inside the function the name
is the parameter (`20-types.md` §11.0b): the passes read each specialized copy, in which the
checker resolved the call to the conversion or the construction of what
instantiates it, so the identity is removed at `u16` and stays, and
traps, at a refinement whose predicate excludes zero. The other operand
is kept once, whatever it does: a division that traps, a construction
that traps, a call that writes.

The inliner knows one conversion by its spelling: it writes an integer
literal that stands for a parameter of a fixed-width type `P` as `P(a)`.
Where the program names a refinement `P` it does not, and the literal
initializes a temporary declared `P`: the checker reads the name as the
builtin type where a type is written and `P(a)` as the construction of the
refinement, so the conversion it would write is none. It writes nothing
inside a generic function: it expands a call that the check of the
unchanged program resolved to a function of the package, and a call in a
generic function is resolved in its instances.

An identity that does not pass is left as the program wrote it. Nothing
is written in its place: a conversion around the operand (`u64(5)` for
the 5 of `u64(0) + 5`) would be a node the first checker never read, and
that checker stays the authority for what a backend reads by position
(§16). What the rule gives up is an identity whose operand its position
would have taken as it is: one over a conditional of integers,
`(c ? a | b) + 0`, where the position of the sum expects the type of `a`
and `b` or expects nothing, and one over a refined or a machine-sized
operand where the position is declared with the operator's type
(`r: u16 = s + 0`). No program of the tree has either: the C emitted for
the tree is the same, byte for byte, as it was before the rule.

**The check.** The check a build makes of the rewritten program
(§16) holds the rule from outside. It asks two things: that the checker
accepts the rewritten program, and that every expression of a
declaration a rewrite changed, whose type is an integer, a float or a
Bool, has in that check the type the first check gave it. The second is
what an acceptance alone does not show: `q := u32(0) + (c ? a | b)`
over two `u8` names, rewritten to `q := c ? a | b`, is accepted, with
`q` a `u8` and the `q + 200` below it a `u8` sum. A failure of either is
the compiler's own, an internal error of the optimization phase
(`15-diagnostics.md` §13.2), and no backend runs.

**What the check reads.** The check reads a copy of the tree as the
first check left it, and that tree is no program of the language. The
first check takes declarations out of the tree and respells nodes of it,
so that every stage behind it reads a program without templates, and it
keeps what the tree no longer says in tables of its own. The second
check is another checker. It is told what the first took out, in one
place (`typechecker.AdoptCheckedProgram`,
`typechecker/checked_program.go`), and it reads what the first wrote
into the tree as the first read the program:

| The first check | The tree afterwards | The second check |
| --- | --- | --- |
| replaces a generic refinement by its instances (`20-types.md` §12.1); an application to a parameter of a generic record stays in the record's field, `slot: Under[M]`, and the instance made for it is declared at the end of the tree | declares no `Under`, and declares `Under_41` below the types that name it | is handed the generic refinements and which instances were made of them, checks the declaration of an instance where a type first names it, and instantiates the record itself |
| respells `size_of[T]()`, `align_of[T]()` and `offset_of[T](f)` without the type | `size_of()` | is handed the type by the position of the call |
| respells `view_as[T](v)` and `span_as[T](s)` without the type (`50-borrowing.md` §8d) | `view_as(v)`, which is refused where a program writes it | is handed the type as the program wrote it, by the position of the call, and types the call under it |
| names each instance of a generic type by a symbol | the symbol where a literal of a generic record stood and where the check declared a temporary | is handed the symbols. The copy holds each instance of a generic type written out as a declaration under its symbol; such a declaration is no sum of its own for a constructor written without its type, which names a variant of the declaration it is an instance of |
| gives an untyped list literal the type its position expects (`10-syntax.md` §2c) and writes it on the literal | for a span, `[*]T{ ... }`, which the syntax does not have | reads the type of a span on a list literal as one a check wrote: the literal is read under the span, and held to no count of elements |

A check that takes something more out of the program, or respells one
more node so that it no longer says what it said, keeps what it took in
a table and hands the table on in that function. The rest of what the
first check writes is in the tree for the second to read: the plain call
a uniform call becomes, the instances of a generic function and the
calls of them, the internal name of a binder that is called like a
builtin, the reordered statements of a block with a `defer`.

Until 2026-12-05 the second check was handed the layout queries and the
symbols alone, read a list literal with the type of a span as a literal
of -1 elements, and took an instance written out for a sum of its own.
Four forms of the language therefore stopped every build of a program
that `oak vet` accepts, with the internal error of §13.2 of
`15-diagnostics.md`, as soon as one identity stood anywhere in the
program: an instance of a generic record whose field hands its
parameter to a generic refinement; a list literal where a span is
expected; a constructor of an indexed sum written without its type; a
view or a span of records as their scalars. The standard library holds
identities of its own, so importing it was enough.

The table of these forms is `internal/checkedagain`: each kind of
handing-on (a value or a type parameter handed to a refinement, a
record, a length, a sum, a function; the refinement constructed
somewhere in the program, and constructed nowhere) at each place an
instance stands (a local, a parameter, a result, a global, a field, an
element, a payload, a layout query, a named type, a module of the
file, a package the program imports); a list under a span, a
constructor without its type and the scalar views, each in a function,
in an instance of a generic function and in a function of a module;
with no rewrite, with an identity of integers and of Bools in the same
function and in another, and with the standard library as the only
rewrite; each program beside its twin, the same program with the form
written out. `TestABuildChecksEveryRowAgainAsItWasChecked` holds that a
build's front end accepts and emits every program as it does the twin,
and that the forms only a check writes are refused where a program
writes them. `TestEveryCorpusProgramIsCheckedAgainAsItWasChecked` makes
the second check for every program of the regression corpus and of the
result differential that builds, rewritten or not: the check accepts
each, and gives every expression of a machine type the type the first
check gave it.

The table of these rewrites is `internal/keptoperands`: for each
identity and each way the inliner binds a parameter or seats a tail, an
operator over an operand that its position types, that has a type of its
own, or that has a type of its own which is not the operator's, at every
integer type, at Bool and at the floats, in every position an operator
stands in; an operand that stops the program or writes, which an
identity keeps once; and a removed operand that is spelled like a
conversion and is the construction of a refinement, or the conversion
to a type parameter of that name. `TestNoRowOfTheRewriteTableReachesTheOptimizersFailure` holds
that the check a build makes accepts every row `oak vet` accepts, and
`TestWhatIsTypedAloneKeepsItsTypeInEveryPosition` holds the second
condition to the checker by experiment.

## 17. Names a rewrite moves

An identifier carries no resolution. The checker, the interpreter and each
backend find what a name means by looking its spelling up where the
identifier stands (`10-syntax.md` §3): a parameter over the body, a local
from the statement after its declaration to the end of its block, a
function declared in a body from its statement and in its own body, the
binder of an arm in the arm, the binder of a quantifier and the parameter
of a literal in their bodies, and the package's name everywhere else. A
rewrite that writes a name, or moves syntax that holds one, has therefore
changed the program unless the spelling finds, where the name lands, the
declaration it found where the name was resolved.

**The rule.** A rewrite keeps what a name means. It may give the
declaration it moves, or one that stands in the way, a spelling no program
can write (one that holds `__` or begins with a digit, `83-modules.md`
§7), together with every name that means that declaration; or it leaves
alone what it cannot move unchanged. It never moves a name to where its
spelling finds another declaration, and never puts a declaration where a
name of the program finds it. A binder is renamed out of the way only if
the language lets it be spelled like a name in scope: the binder of an arm
or of a quantifier, a parameter of a literal, a function declared in a
body. A local or a parameter in the way is a declaration the checker
refuses (`OAK-T1003`), and renaming it would build a program the language
does not have.

| Rewrite | What it writes or moves | How the names keep their meaning |
| --- | --- | --- |
| The source inliner (§12) | A helper's body, into the caller's block. | The helper's parameters and locals take `__inl<N>_` spellings, with the names of the copy that mean them by scope: one of that spelling that no declaration of the body binds where it stands, above the local or outside the block that declares it, keeps its spelling. A helper that reads a name the caller declares anywhere, a function declared in its body included, keeps its call. So does a helper whose body declares anything but a local: a function, a generic function, an extern binding, a method, a type. A method is found by its receiver's type and a type by its name, neither is a spelling the splice gives another, and a call in the caller that follows the splice would find the helper's method. A function could be given a spelling of the expansion with the names that mean it, and was; no spelling keeps what a declaration means by the body it stands in (§12, "What is copied"). |
| The capturing-literal pass, a bound literal (`60-effects-allocation.md` §11) | The literal, from the local it is bound to, to its one use. | Every name the literal reads from the body must find at the use what it found at the binding. A binder in the way takes `__clos<n>_<name>`; a local in the way leaves the literal where it is. The one mention must be of that local, by scope. |
| The capturing-literal pass, the lift | The literal, to a function of the package; the captured names, as arguments of the call. | A capture must be read from the parameter or the local that gives it its type. Every other name must be the package's, or a function declared in the body that reads nothing of the body but functions like itself: it moves to the package with the literal, as `0clos_fn_<n>_<name>`. A parameter of the literal that the package declares a function or a binding under takes `__clos<n>_<name>`. A literal that reads anything else stays, for `OAK-T0401`. The callee, and a function it forwards its parameter to, are functions of the package by scope: a call of a function the body declares under such a name is that function's, and stays. In the callee's clone the calls that find the function parameter become calls of the lifted literal, and one spelled like it under a declaration of the callee's own does not. |
| The operator rewrite (`10-syntax.md` §14) | The name of the function an operator is bound to, where the operator stood. | A binder with that spelling and the operator in its scope takes `__opfn<n>_<name>` before the program is checked, so the checker and the rewrite find the package's function. |
| The return lowering (`10-syntax.md` §2e) | The statements after a guard, into the arm that falls through. | A binding whose spelling another binding of the body shares takes `return__binding_<n>`. A function declared in those statements is read like any other: its name and its parameters are bindings, and the names its body reads are uses. |
| Generated text: a derive, a codec, the projections of a protocol, a literal set (`83-modules.md` §6.6, §7) | The parameters, locals and arm binders of the generated functions, into the package; and the program's guards, effects, initial values and predicates, into those functions. | Every binder the generator makes up takes `0gen_<name>`, with the identifiers the generator wrote that mean it. The program's identifiers are not respelled, and find what the program declares; the binders they are meant to read (a payload, the element of a quantifier form, `data`) keep their spelling. |
| The host form of a kernel (`56-kernels.md` §2a) | A lane counter, a per-lane copy of each local that lives across a barrier and a per-lane temporary for each shuffle, into the kernel's body, after the check. | Each takes `0host_<name>`; the kernel's own names are left. |
| A session (`83-modules.md` §10) | The binding an expression is the initial value of, into the session's source. | It takes `0repl_value` where the file is parsed; the expression is the session's text. |
| Deferred statements (`10-syntax.md` §4b) | The statement, to the end of its block and before each `break` that leaves the block. | Not held to the rule; see below. |

**The check.** The rule does not rest on the rewrites being right. The
capturing-literal pass, the inliner and the operator rewrite record, for
each identifier they write or move, the declaration of the body it must
find where it now stands, or that it is the package's. No rewrite puts a
declaration into a body: the inliner did, for a function its helper
declared, and recorded that only the names moved with it might find it.
After the last of them, and before any analysis or backend reads the
tree, the compiler resolves every body again and holds each record to what
the scope finds. A difference is an internal error (`OAK-I0001` in
elaboration, `15-diagnostics.md` §13.1) that names the identifier, the
rewrite, what the name finds and what it meant: the program the lanes
would have built says something other than the source, and nothing else
would report it. The check is no stage: it reads the tree and enters no
phase, and its failure is reported under elaboration, the rewrites,
whichever stage the compilation has reached when it runs (type checking
for `oak vet`, optimization for a build). The record is kept, and the
check run, by a compilation held to what the code generator lowers
(§5a): `oak vet` and every build.
A session and `oak prove` run the same rewrites and keep no record. The
record is a table of the compilation, keyed by the identifier; a syntax
node carries nothing for it.

The check sees the names the three rewrites wrote, in the tree every lane
shares. An instance of a generic function that reads the body it is
declared in is a function of that body: the checker's copy of the
template, placed after it in its block (`20-types.md` §11.2). No rewrite
wrote the names of the copy, and they are looked up where the instance
stands like any other. Each is held to the record of the name it is a
copy of, the one with its spelling at its place in the source: it must
find the declaration that name must find, or the copy of it the instance
holds. An instance that is a function of the program stands where its
template stood, at the top of the package, and takes its place there: its
names are read like the names of any function, and none is held to a
record. The check does not see a name the checker respells after the
rewrites (a call of a generic function takes the name of its instance),
nor the tables a prover or the native lane builds for itself.

**Not settled: what a deferred statement names.** `10-syntax.md` §4b rule
4 says the statement is evaluated when it runs, and that `defer` is a
reordering every later phase sees. So the statement's names are looked up
where it stands after the reordering: at the end of its block, and, for
each `break` that leaves the block, before that `break`. Every lane agrees,
since every lane reads the reordered tree. At the end of the block this is
the rule as written: `defer acc = acc + pick()` before a `pick` declared
later in the block calls that `pick`. Before a `break` it lets a binder
that the block itself cannot see decide what the statement reads: with a
local `h: u32 = 1`, `defer acc = acc + h` and `o ? .Some(h) => { break }`,
the copy under the arm adds the payload, and the copy at the end of the
block adds 1. Whether a deferred statement names what its names mean
where it runs, wherever that is, or what they mean in the block it was
written in, is open; `compiler/moved_names_test.go` holds the lanes to
what they do.

## 17a. A field of a record literal is one node

A record literal holds the value of each field in two views
(`ast.RecordLiteral`): `FieldOrder`, the fields in the order they were
written, each with what its declaration carries beside the value (a tag, an
alignment, a manifest type), and `Fields`, the map a lookup by name reads.
The parser gives both views the node it parsed (`AddField`). The same node
is a record value, `Slot{ x: 1, y: 2 }`, and the shape of a record type,
`struct { x: u32, y: u32 }`, where a field's value is its type.

The stages do not all read one view:

| It reads | Who |
| --- | --- |
| the node the map holds | the checker, for the value of each field of a literal and for the check of each field of a declared record; the interpreter; the lowering, which builds from it the literal a backend is handed; the copy of a generic function that is an instance; the native lane |
| the node the order holds | the checker, for the type a declared record is and for its analyses behind the typing (constant initializers, resource flow, value types, recursive types); the borrow checker; the effect and discipline analyses; the layout model; the C lane and the Lean extraction, which read a value in the literal the lowering built and a record type in its declaration, which the lowering does not rebuild; the language server; a literal's printed form |

**The rule.** The two views hold one node for the value of a field. A tree
in which they hold two is not a program any more: a stage that changes one
node leaves the other, and a stage that reads the node the checker did not
type reads syntax that carries nothing the checker found, neither a type
nor the binding of a call nor the instance of a generic function.

Both had happened. A copy of syntax copied the two views apart, and a walk
that puts another value in a place visited the map's place and the ordered
place apart and made a replacement for each. Four programs showed what the
stages behind then read:

- A function declared in a body under a builtin's name (§17, `83-modules.md`
  §3.4) was renamed in the node the order holds, in a statement the
  lowering of a return had copied; the checker read the other, and every
  lane built the call of the builtin.
- The lowering gave a binding of a match's arm its own spelling in the node
  the order holds, in a callee copied for a capturing literal, and built
  the literal from the node the map holds: every lane read a zero, and both
  decision procedures of `oak prove` decided the theorem the built program
  contradicts.
- The borrow checker read a view in the node the order holds, which had no
  type, as no borrow, and `oak vet` accepted a read of an array after its
  block had ended (`OAK-B0109` without the copy).
- A derive replaced the subject of a refinement in the node the order holds
  alone, and the checker refused the program for a name that still stood in
  the map's node.

What keeps the rule:

| What makes or changes a field | How it keeps one node |
| --- | --- |
| The parser | `AddField` gives both views the node. |
| A copy of syntax: the parser's, for the statements the lowering of a return or a deferred statement copies (`parser/defer.go`), and the compiler's, for a helper a build expands, a callee copied for a capturing literal, a protocol's data and effects, the public surface and the tree a second checker is held to (`compiler/syntax_walk.go`) | The copy's two views take one copy of the value: of the node the map holds where the map has the field. |
| A walk that puts another value in a place, by a callback (`transformSyntax`, `syntaxVisitor.walk`, `rewriteValue`) | It goes through the map before the order. A place it changed in the map is taken over by the ordered view, which is not handed to the callback again; a field it leaves is walked through both views, as any shared node is. |
| A walk that reaches the fields in their written order alone and replaces one (`substituteValue`, the derives of a test) | It gives the map the node it put in the order. |
| A pass that writes a field by name (the lowering of a return, the source inliner's hoisting, the instance of a derived type, the erasure of regions, the instance of a generic refinement, the lowering, the C backend's sequencing) | It writes both views with one node. |

**The check.** `ast.RecordLiteral.SplitFields` returns the fields of a
literal whose two views differ. A test reads the tree at each point where
one stage has finished writing it and the next begins to read
(`compiler/stages.go`: the parsed tree, each projection and rewrite before
the checker, the source inliner, the checked tree, the rewrites after
specialization, the lowered tree, the tree the C backend emitted, and the
three copies a stage makes for itself) and fails for a field held as two
nodes with the program, the stage and the field
(`compiler/record_fields_test.go`): a sample of the tree's programs by
default, and every directory and file of the repository, as `oak vet` and
as a build, with `OAK_RECORD_FIELDS=1`. The rule is held by that test and
not by the type of the node, so a new pass that copies syntax or replaces
a place by a walk of its own has to keep it, and the test names the stage
where one does not.

**What the rule does not reach.**

- The native lane copies the bodies it expands, unrolls and vectorizes
  with a copier of its own (`nativegen/inline.go`), which copies the two
  views apart, and its substitution of a parameter cannot write the map's
  place. The lane reads the node the map holds. Its copies are its own and
  no other stage reads them.
- Three other children are held twice, each by a slice or a pointer that
  every walk goes through, so no walk can change one and miss the other:
  a parameter's name of a function literal (`FunctionLiteral.Arguments` and
  `Parameters`), the name of a record type, of a composition and of an
  alias, which is the name of its one variant (`ADTType`), and what the
  lowering of a return records about a captured field
  (`VariableDeclaration.ReturnField`). A copy without a table of copies
  makes two nodes of each. They are not held to a rule.
- A walk with a case for a map goes through the value of a field twice,
  once for each view, so each such walk reads a literal nested `n` deep
  `2^n` times. A copy no longer doubles with it, and the memory of a
  compilation does not: `oak vet` of one literal nested 18 deep held
  940 MB and holds 48 MB. Its time is what it was, five seconds. Whether
  the map is to stay, where a view that holds no node could neither differ
  nor be walked, is not settled.
