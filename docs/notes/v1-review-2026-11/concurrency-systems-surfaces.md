# Concurrency, atomics, SIMD, kernels, assembler units and FFI as language surfaces

Reviewer `concurrency-systems-surfaces`. Snapshot `specification` @ `6152059b` (`$OAK`); every
reproduction was re-run with `$OAK_HEAD` (`40d236d3`) and **all of them reproduce at head**. Nothing
in my area changed in the 18 commits after the snapshot except four lines of `65-machine-memory.md`
about section names. Probe sources are under
`probes/concurrency-systems-surfaces/`
(called `$WORK` below).

## 1. Scope covered

**Read in full:** `docs/spec/55-parallelism.md`, `65-machine-memory.md`, `66-memory-model.md`,
`67-memory-ordering.md`, `68-sequential-consistency.md`; `semir/memory.go`, `memory_model.go`,
`sequential_consistency.go`, `memory_litmus_test.go`, `aarch64_herd_test.go`; all 13 files of
`spec/litmus/aarch64`; `stdlib/reduce.oak`; the four workflows (`no-neon.yml`, `rings.yml`,
`generalization.yml`, `resource-boundaries.yml`) and the litmus job of `ci.yml`; issues #111 and #108;
`examples/atomic_counter.oak`, `examples/asm`, `examples/sme`, `examples/hypervisor`,
`examples/intrusive_scheduler.oak`, `examples/main_scheduler.oak`.

**Read in part:** `92-ffi.md` (§1–§2.5, §2.7.1, §2.9–§2.11), `93-simd.md` (§1, §1.4, §2, §3),
`94-assembler.md` (§1–§7; not the 10,800 lines of §8–§9), `56-kernels.md` (§1, §2, §5–§7, §9),
`69-aarch64-memory-refinement.md` (§2, §3, §7, §8), `96` and `97` (surface and effects), `83-modules.md`
§4.6, `10-syntax.md` §14a, `STABILITY.md`, `stdlib/rings.oak` (first 140 lines), the public surface
of `tensor.oak`, `shape.oak`, `mx.oak`, `codegen/memory.go`, `machine/schedule.go`, `prove/laws.go`.

**Ran:** about 70 probe programs (12 atomic rules, 11 assembler units, 7 kernels, 4 order blocks,
5 privileged or MMIO programs, 5 edge cases, 4 FFI modules with C files, SIMD on four targets, a
pthread harness over exported Oak functions, a Go program driving the memory-model validator), with
disassembly of the outputs for darwin/arm64, linux/arm64, freestanding/arm64, linux/amd64 and
darwin/amd64 (run under Rosetta).

**Did not get to:** chapters 95 and 98–101 beyond their function names; `94-assembler.md` §8–§9;
`hash.arm64.oakasm` (the crypto reviewer covered it); the MPSC and MPMC ring algorithms (the
standard-library reviewer covered them); kernel execution on the GPU (I ran `--metal-check` only);
the Lean files were read for their statements, not built; `herd7` is not installed here, so the
litmus gate was read, not run; no Go test was run.

## 2. What is solid

Only things I checked.

- **Atomic source rules hold.** A cell cannot be read or assigned as a value, copied in a record,
  passed by value, or viewed read-only; `Atomic[Bool]` and `Atomic[usize]` are refused; illegal
  order combinations have no builtin; a packed record cannot hold a cell; a storage-path index is
  evaluated once and bounds-checked (out of range traps); strong compare-exchange returns the
  observed value (`$WORK/at/a01`–`a12`, `$WORK/edge/s2`–`s4`).
- **The C mapping is C11.** `_Atomic(T)` storage, `atomic_*_explicit` calls with constant orders, a
  static assertion that each declared carrier is always lock-free, and on RISC-V a macro that
  strengthens acquire (`codegen/memory.go:52-67`).
- **Kernels reject racy shapes.** A write at a fixed index, a read of a neighbour through the same
  span, an effect, a global write and an aliased view and span at the call are all refused
  (`OAK-K0104`, `K0103`, `K0101`, `OAK-B0105`; `$WORK/kern/k2`–`k6`). `oak build --metal` emits, and
  `--metal-check` compiled the kernel on this machine's GPU ("compiles on Apple M4 Max").
- **The assembler's seam checker and verifier caught four wrong units.** A wrong `csel` condition
  was refuted with a counterexample (also when hidden behind an `fmov`), an unguarded store through a
  span was refused, and `svc` and `mrs` need the `system` capability (`$WORK/asmp/p1`–`p4`, `p7`).
- **`examples/asm`** builds and all four units are proven; **`examples/sme`** builds and runs on this
  M4 (its unit is trusted, not verified).
- **FFI out of Oak works for real structs.** Structs by value in four ABI classes (two `i32`, 24
  bytes, four `f32`, padded `u8`+`u32`), `c.String`, `c.span_mut_of`, `c.borrow`, and reading `errno`
  through `__error()` all gave the right values (`$WORK/ffi1`). An Oak library with `export` markers
  compiled with its generated header and was called from C (`$WORK/ffi2`).
- **Portable SIMD falls back correctly.** The same program returns 94 on darwin/arm64 (NEON) and on
  darwin/amd64 under Rosetta (scalar loops); a vector load at offset 4,294,967,288 traps on both
  (`$WORK/simd1`, `$WORK/edge/s1`).
- **`order bounded` without a declared law is rejected**, and `order left`, `order tree` and
  `order bounded` compute the groupings the chapter names (`$WORK/ord/o1`, `o2`).
- **A ThreadSanitizer run of the rings exists** (`compiler/e2e_rings_test.go:629`).

## 2a. Answers to the assignment's questions

1. **Threads.** Oak has no thread, task or async construct and no spawn primitive
   (`git grep` finds `pthread` only in `benchmarks/rings/bench.c` and in C harnesses inside Go
   tests). `order` blocks choose one of three *sequential* groupings; `reduce.reduce` lowers to
   `reduce.tree`, `reduce.left` or `reduce.chain`, each a plain loop (`stdlib/reduce.oak`). The only
   construct that runs in parallel is a kernel on the GPU, and it has a checked independence rule.
   Nothing like Send/Sync exists; data-race freedom is argued per construct (kernels by `OAK-K0104`,
   rings by a Lean hand model). Safe Oak cannot create two concurrent executions, so it cannot share
   a writable span between them; C can, and then nothing holds (finding 11). What must be reserved
   now is in section 4.
2. **Atomics.** 29 order-specific builtins over `Atomic[u8..u64, i8..i64]`. C backend: C11 atomics.
   Native lane: documented in `65` §7a, but unreachable from a program that owns its cells
   (finding 3). Spec against implementation: findings 1 and 2. Litmus tests: section 2b.
3. **SIMD without NEON.** A scalar fallback, not a refusal. `linux/amd64` cross-builds with zig;
   `count_eq` is 205 instructions with no `xmm` register at `--opt 1` and at `--opt 3`, against 32
   instructions with `cmeq` on arm64. #111 is accurate and additive.
4. **Kernels and the ML packages.** Section 4 (freeze risks) and section 8.
5. **Assembler units.** Findings 6, 7; examples build except the hypervisor (finding 4).
6. **FFI.** Section 5 table; findings 10, 13.
7. **Freestanding.** Findings 4, 5, 8; section 5.
8. **Marks.** Section 4, last table.

## 2b. Memory ordering: what is checked today, by which tool, where it runs

Two terms: herd7 is the simulator of the Herdtools7 project; a CAT file is a memory model written
in herd's relational language. `aarch64.cat` is Arm's official model.

| Layer | What is checked | Tool | Where it runs |
| --- | --- | --- | --- |
| Language model (ch. 66–68) | Shape of a hand-written execution graph, happens-before, the data-race predicate, one global order for seq-cst events | Go validator, `semir/memory_model.go` (495 lines) and `sequential_consistency.go` | Every `go test ./semir`; no external tool |
| Language litmus | Five hand-built executions (store buffering seq-cst and relaxed, message passing, IRIW, load buffering) and six ring executions. The read sources are fixed by hand; only the seq-cst order is enumerated (4! or 6! permutations) | Go tests `memory_litmus_test.go`, `ring_litmus_test.go` | Same |
| Language proofs | Publication through release and acquire implies happens-before; seq-cst order respects it | Lean: `Oak.HappensBefore` (273 lines), `Oak.SequentialConsistency` (138) | `formal.yml` |
| Order tables | Which operation may take which order; the 29 builtins | Lean `Oak.MemoryOrder`, `MemoryOrderRefinement`; Go correspondence test | `formal.yml`, `go test` |
| Instruction families | Emitted C compiled by clang for `aarch64-none-elf -march=armv8-a`; assembly searched for `ldr/ldar/str/stlr/dmb` and the exclusive or LSE forms | `codegen/aarch64_memory_refinement_test.go` | `ci.yml` job `aarch64-memory-refinement`, ubuntu-24.04 (x86-64) |
| Machine litmus | 11 scalar AArch64 programs written for Oak plus 2 page-table programs copied byte for byte from the official catalogue; expected `Never` or `Sometimes` | **herd7** with **`aarch64.cat`**, both at commit `76d5bd25`, built with OCaml 5.2.1 through opam | Same job; the test skips on any machine without `herd7` |
| Model pin | All 156 `.cat` files byte-compared; the include-expanded syntax tree of the model checked for the specific relation arms the Lean model uses, by hash and by mutation | herd's `cat2lisp` plus a Go parser (`semir/aarch64_cat_projection_test.go`, 1,850 lines) | Same job |
| Machine proofs | Message passing, store buffering, IRIW under a hand-projected subset of Arm's ordered-before relation | Lean `Oak.AArch64WeakMemory` (272 lines); RISC-V: `Oak.RVWMO` (122 lines, two litmus theorems) | `formal.yml` |

What this does **not** establish:

- Nothing connects the litmus programs to the compiler. The `.litmus` files are written by hand;
  the instruction-family test and the litmus run are separate checks joined by a reader.
- No litmus program contains a read-modify-write (exclusive pair, `CAS`, `LDADD`), although the
  MPSC and MPMC rings rest on compare-exchange.
- `LB-seq-cst.litmus` asks for the outcome where both loads read 0, which any sequential run
  produces; no test asks herd whether the cyclic outcome (both read 1) is forbidden for `LDAR`/`STLR`.
- RISC-V has no herd run at all.
- The language model itself is incomplete (finding 1), and the acquire mapping the gate pins is not
  the one tier 1 ships (finding 2).

### What a native check of the same litmus tests needs

The maintainer's direction replaces external formalisms. For this one, in order of dependency:

1. **A complete language model.** Finding 1 first: an enumerator over the present axioms would call
   nonsense executions allowed.
2. **A litmus form in Oak.** N thread bodies over shared cells (Oak functions that use `atomic_*`,
   or `.oakasm` bodies), initial values, a final-state predicate and the expected verdict. Thread
   bodies for the machine side should be *taken from the compiler's lowering* of the Oak bodies, so
   the program checked is the program emitted.
3. **Events from instructions.** The 11 scalar programs use `MOV LDR STR LDAR STLR DMB DSB ISB`.
   `asm/isa_semantics.go` computes values sequentially; a litmus check needs each instruction to
   yield events (read, write, barrier, with acquire, release and exclusive tags) and the register
   dependencies between them. This belongs to the same native instruction description that replaces
   Sail: one source for values, events and dependencies.
4. **Candidate executions.** Choose a source for every read and an order for the writes to each
   location, keep the consistent ones. At litmus size (at most 4 threads and 8 memory events) plain
   enumeration takes microseconds. For larger programs encode the choice as clauses and use the
   existing solver, so a `Never` verdict carries an LRAT certificate checked by the two kernels and
   a `Sometimes` verdict carries a witness execution the validator replays.
5. **The model.** Two designs. (a) Transcribe the needed relations into Oak (the Lean file already
   holds the barrier subset; dependency ordering, exclusives and the acquire-PC rule are missing).
   (b) Parse and evaluate the pinned `.cat` text natively: CAT is a small language (definitions,
   union, intersection, sequence, closure, inverse, set filters, three kinds of check). I recommend
   (b): the official text stays the input and only the evaluator is new, which removes the
   transcription and the 1,850-line syntax-tree certificate.
6. **An oracle off the release path.** Run herd7 nightly over the scalar AArch64 tests of the
   upstream catalogue and compare verdicts with the native checker. Without it the native model
   certifies itself.
7. **Refinement per program.** For each litmus program, every outcome the machine model allows for
   the lowered code must be allowed by the language model for the source. No tool checks this today.
8. **The two page-table tests** need translation-table walks, TLB invalidation scopes and
   break-before-make events. Leave them with the external oracle; the chapter already says they do
   not refine Oak's stage-2 path.

Cost today: 13 herd runs take seconds; the job's weight is the OCaml build (cached, 90-minute
timeout) and the fact that no developer machine runs it. A native check would run in `oak test`
everywhere, including the arm64 hosts.

## 3. Findings

No new critical finding in this area. The two critical findings that touch it belong to other
reviewers and I did not re-derive them: the source-level inliner reorders atomic operations
(optimizer F1), and a stale bounds fact over a global index (effects F1).

### F1. The language-level memory model has no coherence rule and admits a cyclic happens-before

**high · CONFIRMED · reproduces at head** (`semir/` and chapters 66–68 are unchanged since the snapshot)

Chapters 66–68 constrain which write a read may observe only for seq-cst reads (`68` §5). For
relaxed and acquire reads the validator checks that the source is an atomic write to the same
location and nothing else (`semir/memory_model.go:204-345`). Happens-before is never required to be
irreflexive, in Go or in Lean (`grep -i 'irrefl\|acyclic\|coheren' spec/lean/Oak/HappensBefore.lean`
is empty). `67` §11 and `68` §12 nevertheless say the relation set is closed ("enough to stop
inventing new language semantics").

Reproduction: a Go program that imports `semir` through a `replace` directive
(`$WORK/gomm/main.go`, run with `GOFLAGS=-mod=mod GOPROXY=off go run .`). The executions, in full:

```go
// 1. one thread: store x (modification 0); store x (modification 1); relaxed load reads modification 0
{Thread: 0, Sequence: 0, Location: 1, Access: MemoryAccessWrite, Atomic: true, Order: MemoryOrderRelaxed, HasModification: true, Modification: 0},
{Thread: 0, Sequence: 1, Location: 1, Access: MemoryAccessWrite, Atomic: true, Order: MemoryOrderRelaxed, HasModification: true, Modification: 1},
{Thread: 0, Sequence: 2, Location: 1, Access: MemoryAccessRead,  Atomic: true, Order: MemoryOrderRelaxed, HasReadsFrom: true, ReadsFrom: 0},
// 2. one thread: relaxed load reads from its own later store
{Thread: 0, Sequence: 0, Location: 1, Access: MemoryAccessRead,  Atomic: true, Order: MemoryOrderRelaxed, HasReadsFrom: true, ReadsFrom: 1},
{Thread: 0, Sequence: 1, Location: 1, Access: MemoryAccessWrite, Atomic: true, Order: MemoryOrderRelaxed, HasModification: true, Modification: 0},
// 3. as 1, with release stores and an acquire load
// 4. load buffering with release and acquire, both loads read 1
{Thread: 0, Sequence: 0, Location: 2, Access: MemoryAccessRead,  Atomic: true, Order: MemoryOrderAcquire, HasReadsFrom: true, ReadsFrom: 3},
{Thread: 0, Sequence: 1, Location: 1, Access: MemoryAccessWrite, Atomic: true, Order: MemoryOrderRelease, HasModification: true, Modification: 0},
{Thread: 1, Sequence: 0, Location: 1, Access: MemoryAccessRead,  Atomic: true, Order: MemoryOrderAcquire, HasReadsFrom: true, ReadsFrom: 1},
{Thread: 1, Sequence: 1, Location: 2, Access: MemoryAccessWrite, Atomic: true, Order: MemoryOrderRelease, HasModification: true, Modification: 0},
// with Synchronizes: {From: 3, To: 0, Kind: MemorySyncReleaseAcquire}, {From: 1, To: 2, Kind: MemorySyncReleaseAcquire}
```

```
1 same-thread stale relaxed read:        Validate = <nil>
2 read of own later store:               Validate = <nil>
3 same-thread stale acquire read:        Validate = <nil>
4 release/acquire LB, both read 1:       Validate = <nil> | hb(0,3) = true hb(3,0) = true (a happens-before cycle)
5 seq-cst LB, both read 1:               Validate = <nil> | SC witnesses accepted: 0 of 24
```

Rows 1–4 should be rejected: every target Oak has forbids them (per-location consistency in
`aarch64.cat`; acquire loads are ordered before what follows them in program order), and C11 forbids
them. Row 5 is right.

Why it matters for 1.0:

- The memory model is what the atomic surface freezes against. As written, a thread that stores
  to a cell and reloads it relaxed may see an older value. `rings.spsc_push` does exactly that with
  its own `tail` (`stdlib/rings.oak:61`), so the ring's correctness does not follow from the model.
- In row 4 every event happens-before every other, so the data-race predicate, which is "no
  happens-before either way", is false for everything on the cycle.
- A native litmus checker (section 2b) enumerates executions under these rules. It would report
  outcomes as allowed that no target produces, and refinement checks against it would pass vacuously.
- Adding rules later is compatible for programs, but anything proved against the weak model in the
  meantime proves less than its statement suggests.

### F2. Acquire loads compile to `LDAPR` on tier 1 although the spec and the Lean mapping say `LDAR`

**high · CONFIRMED · reproduces at head**

Two terms: `LDAR` gives an acquire that is ordered after an earlier release store of the same
thread (called RCsc); `LDAPR`, from Armv8.3, does not (RCpc). `69-aarch64-memory-refinement.md` §2
says "`LDAPR` is **not** admitted as an interchangeable implementation of Oak acquire"; `STATUS.md:191`
repeats it; `Oak.AArch64WeakMemory` has the theorem `oak_release_acquire_pair_is_stlr_ldar`. The
gate compiles only with `-march=armv8-a`, where clang cannot emit `LDAPR`
(`codegen/aarch64_memory_refinement_test.go:100-104`, `170-177`). For RISC-V the emitted C maps
acquire to `memory_order_seq_cst` for this reason; for AArch64 it does not
(`codegen/memory.go:56-67`).

```oak
package main

flag: Atomic[u32]
data: Atomic[u32]

observe: (): u32 = atomic_load_acquire(flag)

observe_sc: (): u32 = atomic_load_seq_cst(flag)

publish: (v: u32): () {
  atomic_store_release(flag, v)
}

main: (): i32 {
  publish(u32(7))
  a: u32 = observe()
  b: u32 = observe_sc()
  i32_bits_u32(a + b)
}
```

```
$ oak build -o p_acq p_acq/main.oak && otool -tv p_acq | grep -E 'ldapr|ldar|stlr'      (darwin/arm64, the default build)
00000001000003c8	ldapr	w0, [x8]          <- observe
00000001000003d8	ldar	w0, [x8]          <- observe_sc
00000001000003e8	stlr	w0, [x8]
$ oak build --target freestanding/arm64 -o p.o p_acq/main.oak; llvm-objdump -d p.o        -> oak_observe: ldar
$ oak build --target freestanding/arm64 --cpu cortex_a76 -o p.o p_acq/main.oak            -> oak_observe: ldapr
$ oak build --target freestanding/arm64 --cpu neoverse_n1 -o p.o p_acq/main.oak           -> oak_observe: ldapr
$ oak build --target linux/arm64 ...   (zig cc, generic processor)                         -> oak_observe: ldar
```

The repository knows clang does this: `asm/trap_domain_test.go:164` ("ldapr, the RCpc acquire load
the Apple cores' compilers emit"), `codegen/translation_validation_test.go:596`,
`126-verification-chain.md:1750`. The native lane's table says `ldar` (`65` §7a).

Why it matters for 1.0: the two tier-1 arm64 targets give `atomic_load_acquire` different strength,
the native and C lanes differ, and a Lean theorem describes a mapping the compiler does not perform.
The language-level chapters never use the stronger form, so nothing a program can rely on under
chapters 66–68 is broken; what is broken is chapter 69's contract, and whichever way it is settled
cannot be weakened after the freeze. Decision in section 8.

### F3. A program that owns its atomic cells cannot be built by the native or verified lane

**high (against the direction that verification is the point of v1) · CONFIRMED · reproduces at head**

The native lane lowers atomics only "when a cell is reached by storage path through a writable
span" (`65` §7a). A cell can be declared in two places, and both close that door:

```oak
package main

observe: (cells: [*]Atomic[u32], i: u32): u32 = atomic_load_acquire(cells[i])

publish: (cells: [*]Atomic[u32], i: u32, v: u32): () {
  atomic_store_release(cells[i], v)
}

bump: (cells: [*]Atomic[u32], i: u32): u32 = atomic_fetch_add_seq_cst(cells[i], u32(1))

claim: (cells: [*]Atomic[u32], i: u32, want: u32): u32 = atomic_compare_exchange_acq_rel_acquire(cells[i], u32(0), want)

main: (): i32 {
  cells: [4]Atomic[u32]
  s: [*]Atomic[u32] = span(&cells)
  publish(s, u32(1), u32(40))
  a: u32 = bump(s, u32(1))
  b: u32 = claim(s, u32(2), u32(2))
  i32_bits_u32(a + b + observe(s, u32(2)))
}
```

```
$ oak build --verified -o x nat/main.oak
native: native backend: main left to the C backend (a local without an initializer)
native: native backend: call graph: 4 function(s) main does not reach were not lowered ...
oak build: verified profile: 1 bodies are not proven (docs/spec/94-assembler.md §9):
  left to the C backend: a local without an initializer (1): main
$ oak build --link oak -o x nat/main.oak
oak build: link: main stayed with the C backend ...; a natively linked program lowers every body
```

A cell has no initializer by rule ("zero-initialized declaration only", `65` §1), so every function
that declares one stays with C (`nativegen/nativegen.go:6161`). Moving the array to package scope
(`slots: [4]Atomic[u32]`, `$WORK/nat2`) is rejected by the borrow checker, on both lanes:

```
error[OAK-B0102]: inline:publish:1:7:23: owner "slots" cannot be used while writable access is active
```

and naming a package-scope cell directly gives `main left to the C backend (the atomic cell flag (a
local cell is outside the native subset; atomics reach cells through a span))` (`$WORK/p_acq`).

This agrees with the standard-library reviewer's F5 (the `rings` README example) and widens it: the
borrow rejection is for any span of package-scope cells, not only the rings, and together with the
local-cell rule it means the verified profile excludes every program with atomics. The native
lowering table in `65` §7a is reachable only when C owns the storage, which is how the tests reach
it. The misleading second line ("4 function(s) main does not reach") appears because `main` itself
was not lowered.

### F4. `examples/hypervisor` does not build for `freestanding/arm64` with the default toolchain

**medium · CONFIRMED · reproduces at head**

```
$ oak build --target freestanding/arm64 -o hyp.o <copy of examples/hypervisor>
program.c:574:20: error: expected writable system register or pstate
  574 |   __asm__ volatile("msr VTTBR_EL2, %0" :: "r"(value) : "memory");
oak build: C compilation for freestanding/arm64 failed (/opt/homebrew/bin/zig cc --target=aarch64-freestanding-none
  -ffreestanding -nostdlib -fno-unwind-tables -fno-asynchronous-unwind-tables -DOAK_FREESTANDING): exit status 1
```

It builds with `--cpu cortex_a76`, and with `OAK_CC=clang OAK_CFLAGS="--target=aarch64-none-elf
-march=armv8-a -ffreestanding -nostdlib"`; the object then holds the four functions with the
expected instructions (`msr HCR_EL2 … isb; eret`, `str xzr; dsb ish; tlbi vmalls12e1is; dsb ish;
str`) and one weak undefined symbol, `oak_host_write`. The cause, SUSPECTED: zig 0.16's generic
AArch64 processor lacks the feature LLVM requires for the name `VTTBR_EL2`, and the driver passes no
`-march` for this target (`target/target.go:275`). What would confirm it: the same C file through
`zig cc -target aarch64-freestanding-none -march=armv8-a`.

Why it matters: this is the only freestanding example in the tree, zig is the cross compiler the
project tells users to install, and the default fails.

### F5. Privileged instructions and MMIO need no `unsafe`, record no assumption, and escape `forbids`

**medium · CONFIRMED · reproduces at head**

```oak
package main
main: (): i32 forbids { Os.Syscall, Memory.Allocate } = {
  arm64.write_hcr_el2(u64(0))
  arm64.isb()
  0
}
```

```
$ oak build -o h1 priv/h1.oak        -> Built (darwin/arm64, a hosted target)
$ ./h1; echo $?                      -> 132   (illegal instruction)
$ oak vet --profile strict priv/h1.oak   -> "no recorded assumptions"
```

```oak
package main
main: (): i32 forbids { Machine.SysRegWrite, Memory.MMIOWrite, Machine.AssumeMmioRegister, Memory.VolatileWrite } = {
  arm64.write_hcr_el2(u64(0))
  arm64.mmio_write_rw_u32(arm64.mmio_unsafe_rw_u32(u64(4096)), u32(1))
  0
}
```

`oak build` accepts it. `97` §2 and `96` §4 define exactly these effects. My evidence agrees with
the effects reviewer's F7 and F8 and extends them from MMIO construction to system-register writes,
`eret`, TLB invalidation and interrupt masking: the most dangerous operations in the language are
ordinary calls, and a hosted build accepts instructions that can only fault. `96` §2 itself says the
constructors "should" later require an `unsafe` block.

### F6. A trusted assembler unit is not a recorded assumption, and its `effects { }` is not checked against its instructions

**medium · CONFIRMED · reproduces at head**

```oak
// main.oak
getpid_raw: (code: u64) -> u64 effects { } = code
main: (): i32 forbids { Os.Syscall } = getpid_raw(u64(3)) == u64(3) ? i32(0) | i32(9)
```

```oakasm
// k.arm64.oakasm
getpid_raw: (code: u64) -> u64 = {
  bind x0 = code
  system
  clobber x16
  mov x16, #20
  svc #0x80
  ret
}
```

```
$ oak build -o p8 asmp/p8
asm: asm unit getpid_raw: not verified (svc (control leaves the verified body)) — trusted per docs/spec/94-assembler.md §5
Built asmp/p8 -> p8
$ ./p8; echo $?                              -> 9    (the unit returned the process id, not `code`)
$ oak vet asmp/p6                            -> "no recorded assumptions"
$ oak build --profile strict -o p6 asmp/p6   -> Built
$ oak build --verified -o p6 asmp/p6         -> refused: "proven, resting on a callee that is not proven"
```

Three gaps. (a) The trusted verdict is a line on stderr; `oak vet` and the strict profile do not
see it, while a foreign buffer (`OAK-B0110`) is recorded and rejected under strict. (b) The
instruction table knows `svc` (it demanded `system`), yet `effects { }` on the declaration passes a
caller's `forbids { Os.Syscall }`; `94` §4 promises "no undeclared side effects". (c) For a trusted
unit the Oak body is still "the specification and the portable fallback", so the same source returns
`code` on amd64 and the process id on arm64 with nothing recorded. Without the `effects` clause the
checker fails closed (`OAK-E0103`), which is right.

### F7. An assembler unit beside a non-root package is silently ignored

**medium · CONFIRMED · reproduces at head**

```
asmmod/oak.mod             module example.com/asmmod
asmmod/main.oak            package main
                           import("example.com/asmmod/kern")
                           main: (): i32 = i32_bits_u32(kern.max32(u32(7), u32(42)))
asmmod/kern/kern.oak       package kern
                           pub max32: (a, b: u32) -> u32 = a < b ? b | a
asmmod/kern/k.arm64.oakasm max32: (a, b: u32) -> u32 = {
                             bind w0 = a
                             bind w1 = b
                             cmp w0, w1
                             csel w0, w0, w1, lo      // deliberately wrong: the minimum
                             ret
                           }
```

```
$ oak build -o asmmod . && ./asmmod; echo $?      -> 42, and no "asm:" line at all
```

The same wrong unit beside the root package is refuted (`asmp/p1`). `94` §7 says a build picks up
the units "in the root package's directory", so this is the documented limit, but nothing tells the
author that the file is unused. A library that ships a constant-time or accelerated unit would run
its Oak body instead, unverified and unannounced. It also leaves a format question open: whether
`.oakasm` files are part of a module's packed contents.

### F8. Volatile memory access exists only as `arm64.mmio_*`; the handles cannot be stored or passed

**medium · CONFIRMED · reproduces at head**

- `65` §9 specifies "Volatile access" with two effects. The lowering helpers `volatileReadC` and
  `volatileWriteC` (`codegen/memory.go:445-457`) are called only by `codegen/memory_test.go`, and
  `semir.VolatileEffect` only by its test. No source operation reaches them.
- The one volatile surface is AArch64-only:

```oak
package main
UART: u64 = 0x09000000
put: (ch: u8): () {
  reg := arm64.mmio_unsafe_wo_u8(UART)
  arm64.mmio_write_wo_u8(reg, ch)
}
main: (): i32 {
  put(u8(79))
  0
}
```

```
$ oak build --target freestanding/arm64 -o h4.o priv/h4.oak     -> Built
$ oak build --target freestanding/riscv64 -o h4.o priv/h4.oak
program.c:478:2: error: "arm64 MMIO register construction requires an AArch64 target"
$ oak build --target linux/amd64 ...                             -> the same #error
```

- A handle is "expression-local because Oak has not yet exposed these compiler-owned nominal
  machine types in type position" (`96` §1): it can be an inferred local, not a parameter, a record
  field or a global (`Dev: type = struct { data: arm64.MMIO[u8, write-only] }` is a parse error). A
  driver therefore rebuilds the handle from the address at every access; a register block cannot be
  described as a type.

Why it matters: a bare-metal RV64, Cortex-M or x86 program has no MMIO; and the 28 `arm64.mmio_*`
names would be frozen while the chapter already plans `mmio.Reg[u32, ReadWrite]`.

### F9. `--native` fails on a vector store through a span of a local array

**medium · CONFIRMED · reproduces at head**

```oak
package main
main: (): i32 {
  bytes: [32]u8 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  off: u32 = u32(bytes[0]) + u32(8)
  {
    s: [*]u8 = span(&bytes)
    simd.store_u8x16(s, off, simd.splat_u8x16(u8(9)))
  }
  i32_bits_u32(u32(bytes[8]) + u32(bytes[23]) + u32(bytes[24]))
}
```

```
$ oak build -o s5 edge/s5.oak && ./s5; echo $?         -> 18  (correct)
$ oak build --native -o s5n edge/s5.oak
error[OAK-0000]: native backend: the checker refuses the lowering of main: main:7: str: indexed access
  must move by whole elements: a 16-byte access needs `uxtw #4`
```

`93` §1.4 documents this very form ("a byte span directly, `[base, wI, uxtw]`"). This is another
instance of the class the native-arm64 reviewer reports (a refused lowering fails the build instead
of leaving the body to C).

### F10. Callbacks into Oak, system libraries and `errno` have no FFI form

**medium · CONFIRMED · reproduces at head**

```
$ oak build ffi3/cb1.oak     qsort(c.span_mut_of(s), c.Size(u32(4)), c.Ptr(cmp))
error[OAK-T0000]: 7:48: no conversion constructs c.Ptr from an Oak value (docs/spec/92-ffi.md section 2.2)
$ oak build ffi3/cb2.oak     ... f: (c.Ptr, c.Ptr) -> c.Int): () = c.extern("qsort")
error[OAK-F0101]: 3:48: extern binding qsort: parameter f must have a c.* type or a proven-layout struct
```

The working route is an `export` marker plus a hand-written C thunk linked through `oak.mod`
(`$WORK/ffi3/mod`, exit 0). A system shared library cannot be named at all:

```
oak.mod: (no link line)              -> Undefined symbols: "_zlibVersion"
oak.mod: link /usr/lib/libz.dylib    -> OAK-M0112: must be a slash-separated path relative to the module root
oak.mod: link libz.tbd               -> OAK-M0112: must name a static archive (.a) or a relocatable object (.o)
oak.mod: library z                   -> OAK-M0112: unknown directive "library"
```

`errno` is readable only through the target's accessor (`__error` on darwin, `__errno_location` on
Linux) and an `unsafe` `c.borrow`. All three are additive after 1.0. I agree with the C-backend
reviewer on variadic bindings, the shared `OAK_MAIN_H` guard and the unprefixed header typedefs,
and with the networking reviewer that `link` has no target qualifier; I did not re-derive those.

### F11. Exported Oak functions called from two threads race, and the rings' interface requires exactly that

**medium · CONFIRMED · reproduces at head** (the behaviour is expected; the finding is that nothing states it and one library depends on it)

```oak
package shared

total: u64
hits: Atomic[u64]

export("oak_bump") pub bump: (n: u32): u64 {
  i: u32 = 0
  while i < n {
    total = total + u64(1)
    seen: u64 = atomic_fetch_add_relaxed(hits, u64(1))
    i = i + (seen == seen ? u32(1) | u32(1))
  }
  total
}

export("oak_fill") pub fill: (buf: [*]u32, v: u32, rounds: u32): u32 {
  torn: u32 = 0
  r: u32 = 0
  while r < rounds {
    i: u32 = 0
    while i < len(buf) {
      buf[i] = v
      i = i + 1
    }
    j: u32 = 0
    while j < len(buf) {
      buf[j] != v ? { torn = torn + 1 } | { }
      j = j + 1
    }
    r = r + 1
  }
  torn
}

export("oak_hits") pub hits_now: (): u64 = atomic_load_seq_cst(hits)

export("oak_total") pub total_now: (): u64 = total
```

`oak build --emit-c -o shared.c --header shared.h shared.oak`, then a C `main` that starts four
pthreads calling `oak_bump(1000000)` and two calling `oak_fill` on one `oak_span_u32`
(`$WORK/ffi2/harness.c`):

```
plain global total=1000000 atomic hits=4000000 (4 threads x 1000000)
writes through one [*]u32 from two threads: mismatches seen 4431588 and 4308458
```

Three quarters of the updates to the plain global are lost; the atomic count is exact. The same
effect appears with one thread and an interrupt: on `freestanding/arm64` a loop
`while done == u32(0) { }` over a plain global compiles to one load followed by `b .`
(`$WORK/isr`), while the `Atomic[u32]` version reloads with `ldar` each time.

Why it matters: `STABILITY.md` freezes "call-local exclusivity" for spans. `rings.spsc_push` and
`rings.spsc_pop` both take `cursor: [*]SpscCursor` and `storage: [*]T`, and the producer and the
consumer must hold them over the same storage at the same time; each also writes a plain field of
the shared cursor (`head_seen`, `tail_seen`). So the only way to use the package as intended is to
break the frozen rule from C, and the foreign-buffer contract that `c.borrow_mut` records says the
memory is "unaliased for writes". No test runs natively lowered ring code on threads
(`compiler/e2e_rings_test.go` builds the harness with `cc`), and the native verifier treats atomics
under a sequential model (`asm/atomics.go:11`). The scheduler does keep atomics in place
(`machine/schedule.go:36-38`). SUSPECTED residual risk: another native pass forwards or hoists a
plain load across an acquire; a threaded native ring test on an arm64 host would settle it.

### F12. `order bounded` regroups on a law nobody checked

**medium · CONFIRMED · reproduces at head** · agrees with the types-as-proofs reviewer's F4

`sub: (a: i32, b: i32): i32 laws { associative } = a - b` compiles; `reduce.reduce` inside
`order bounded` then returns a different value from the default (`$WORK/ord/o3.oak`, exit 7).
`oak prove` says "no theorems" for laws on scalar functions, and for a false law on a one-byte
record says `open ... stated for Lean` at the default `--cases 65536`, although with
`--cases 16777216` it prints `refuted law_minus_associative: counterexample a = {v: 0}, b = {v: 0},
c = {v: 1}`, a counterexample among the smallest operands there are. One addition to their finding:
the exhaustive rung should search up to its budget for a counterexample before reporting `open`.

### F13. `c.borrow[T](f(), n)` with a call as the pointer emits invalid C

**low · CONFIRMED · reproduces at head** · the same defect the effects reviewer's F20 reports for `c.own`

```oak
  unsafe {
    cell: []i32 = c.borrow[i32](errno_ptr(), u32(1))
```

```
program.c:750:19: error: use of undeclared identifier 'c'
  750 |       __typeof__( c.borrow[ i32 ] ) oak__seq_0 = c.borrow[ i32 ];
```

Binding the pointer to a local first works (`$WORK/ffi1`).

### F14. Stale examples in scope

**low · CONFIRMED · reproduces at head**

```
$ oak vet examples/intrusive_scheduler.oak   -> parse failed: expected record type, type alias, or variant list after '=' ... (50 more)
$ oak vet examples/main_scheduler.oak        -> error[OAK-M0102]: cannot resolve import "scheduler"
```

Both use a design that no longer exists (`interface`, `*T` receivers, `string`).
`examples/atomic_counter.oak` and all four hypervisor files use `fn name(...) -> T`, which the
parser accepts but `STABILITY.md` does not list as the frozen declaration shape (the
language-design reviewer covers the three accepted forms). `examples/asm/main.oak` and
`examples/sme/main.oak` have no `package` line.

### F15. Smaller confirmed items

- **low.** `rings.yml` triggers on `borrow/**`, which does not exist; the package is
  `borrowchecker/`. A change to the borrow checker alone does not start "Ring runtime and borrow
  regressions" until the nightly run. `typechecker/**` and `semir/**` are also absent.
- **low.** `97` §1 says "Adding a register is a language change" and lists the catalog;
  `semir/sysreg.go` also implements `CNTFRQ_EL0`, `CNTHP_CTL_EL2`, `CNTHP_CVAL_EL2`, `CNTPCT_EL0`
  and `VBAR_EL2`, which the list omits.
- **low.** The kernel launch descriptor records `independence element` for a kernel that reads
  `x[gid + 1]` through a view and writes `y[gid]` through a span (`$WORK/kern/k7`, accepted, and it
  compiles on the device). That is independent only if the host binds different buffers. Oak callers
  are held to it by `OAK-B0105`; the descriptor and `56` §5–§6 do not state it for the host.
- **low.** `STABILITY.md` has no row for `Atomic[T]`, the atomic builtins, the memory model,
  volatile access or `rings`.

## 4. Freeze risks

| # | Surface as it is | Why it is painful to keep | Decision and recommendation |
| --- | --- | --- | --- |
| R1 | 29 atomic builtins are flat global names (`atomic_load_acquire`); users may declare `atomic_fetch_or_relaxed` or `atomic_load` themselves (`$WORK/edge/r2.oak`, exit 7); `fetch_sub`, `fetch_and`, `fetch_or`, weak compare-exchange, `Atomic[Bool]`, `Atomic[usize]` and pointer cells do not exist yet | Oak forbids shadowing, so every builtin added in 1.x can break a program | Either move the family into a compiler-known library like `simd`, `c` and `arm64` (`atomic.load_acquire`), or reserve the `atomic_` prefix. I recommend the library: it matches the other three and costs one mechanical rewrite now |
| R2 | The meaning of `acquire` (F2) and the completeness of the model (F1) | The ordering strength cannot be weakened after the freeze | Decide before freezing chapters 65–69; see section 8 |
| R3 | `spawn`, `par`, `thread`, `order`, `async`, `await`, `yield`, `shared` are all usable as names (`$WORK/edge/r1.oak`, exit 8); `order` is also the block keyword | A thread construct added in 1.x needs words | Reserve `spawn`, `async`, `await`, `yield` (the language-design reviewer proposes the same) and state the 1.0 execution model in one paragraph: single-threaded; code entered from a foreign thread or an interrupt handler may share only `Atomic[T]` cells |
| R4 | The only borrow that carries a cell is the writable span `[*]Atomic[T]`; a view of cells is rejected "since every cell it named would be written" (`65` §1) | A future rule for sharing between threads will want the opposite: cells are what a *shared* borrow may carry. The rings already use `[*]` as if it were shared (F11) | Keep `[]Atomic[T]` rejected for now (adding it later is compatible), say in `65` §1 that it is reserved for shared cells, and do not freeze any interface that passes `[*]` cells to two parties |
| R5 | `rings` interface (both ends take writable spans of the same storage; capacity-1 defect; README example does not compile) | Every signature changes when a sharing rule arrives | Outside the promise for 1.0 |
| R6 | `arm64.mmio_*` (28 names, per width and access), handles without a type (F8) | The planned typed register replaces all of it | Do not freeze; design the target-neutral typed form first |
| R7 | `.oakasm`: header accepts both `: T` and `-> T`; units only in the root package (F7); the trusted verdict is informal (F6); the instruction table grows weekly; `94-assembler.md` is 11,185 lines of which §9 is a dated changelog with sections named `9.x` twice, `9.y`, `9.z`, `9.aa` … `9.ar` | A user cannot tell what is promised | Freeze only the pairing rule (same signature, Oak body is the fallback and the specification) and the directive names; everything else stabilizing outside the promise. Split §1–§7 into the normative chapter |
| R8 | Architecture functions under `arm64.` are callable on every target with a portable lowering (`arm64.uaddlv_u8x16` built and ran on amd64), while `arm64.mmio_*` and the system registers stop at a C `#error` | One namespace, two portability rules | State the rule per function family in `92` §3, and turn the `#error` into an Oak diagnostic at the call |
| R9 | Kernel launch descriptor line and the Metal text | `STABILITY.md` already says "versioned by its shape"; no version field exists in the line I saw (`// oak-kernel relu: gid grid; x view f32 buffer 0,1; …`) | Add an explicit version token before any runtime depends on it |
| R10 | `55-parallelism.md` reads as a chapter of the language, but §1–§3 and §5–§10 are design ("should", "may"); only §4 exists | A 1.0 reader takes `par.map` as promised | Mark the chapter `direction` except §4 |

Recommended marks for 1.0 (question 8):

| Surface | Mark | Decision needed |
| --- | --- | --- |
| `Atomic[T]`, the builtins, order legality | frozen, after R1, F1, F2 | Namespace; acquire strength |
| Memory model chapters 66–68 | stabilizing until F1 is fixed, then frozen | Coherence rules; whether relaxed load buffering is allowed (it must be: `aarch64.cat` allows it) |
| Chapter 69 and the litmus gate | outside the promise (evidence, not surface) | Native checker plan |
| Portable `simd.*` 128-bit integer and float vectors | frozen candidate | None; wider and signed vectors and x86 lowering are additive (#111) |
| `arm64.*` vector and scalar instruction functions | stabilizing | R8 |
| `reduce.tree`, `left`, `chain`, `fold`, `tree_map` | stabilizing | None |
| `order` blocks, `laws`, `reduce.reduce`, `lanes`, `group_*` | experimental | F12: is a law an obligation or a permission |
| Kernels, Metal emitter, launch descriptors | experimental | R9; who owns the host runtime |
| `tensor`, `shape`, `mx` | experimental, and out of `stdlib` | They are `f32`-only, two-dimensional, and exist for one pilot; no Oak file outside `stdlib` imports any of them |
| `rings` | experimental | R5 |
| Assembler units | stabilizing outside the promise | R7 |
| FFI: `c.extern`, conversions, boundary spans, `c.cstr`, `c.out`, `c.const`, `export`, `--header` | stabilizing; header contents frozen only after the C-backend reviewer's header finding is fixed | Header namespace |
| FFI: `Buffer[T, S]` custody, `c.fn_at`, `c.msg_send`, `c.argv_of` | experimental | None |
| AArch64 system surfaces (95–101), MMIO | experimental | F5, F8 |
| Freestanding targets | the object contract stabilizing; everything else experimental | Startup, vectors and MMIO are not designed as a user surface |

## 5. Gaps against a 1.0 user's expectations

| Gap | Evidence | Can it be added after 1.0? |
| --- | --- | --- |
| Threads, tasks, a spawn primitive, thread-local storage | Section 2a, question 1 | Yes, if R3 and R4 are settled now |
| A way to say a global is shared with an interrupt handler (no `volatile`, no critical section) | `$WORK/isr`: plain global polled once, then `b .` | Yes; document today that `Atomic[T]` is the only safe carrier |
| Atomic RMW beyond add and exchange; weak compare-exchange; `Bool`, pointer and machine-word cells | `$WORK/edge/r3.oak`: `atomic_fetch_sub/or/and_*` undefined | Yes, given R1 |
| Native atomics for owned cells | F3 | Yes |
| x86-64 vector lowering; signed and 256-bit vectors | Section 2a, question 3; #111 | Yes |
| A switch for AArch64 code without floating-point or vector registers | The C lane has the path (`-mgeneral-regs-only`, `codegen/aarch64_no_neon_test.go`), the driver has no flag, and the native lane vectorizes with no opt-out (optimizer F4) | Yes |
| Callbacks from C, variadic bindings, system libraries, `errno` | F10; C-backend finding 13 | Yes |
| MMIO outside AArch64; typed register blocks | F8 | Yes, if R6 is not frozen |
| Startup code, exception vector tables and interrupt handlers as documented user surfaces | Vector tables are possible in `.oakasm` (`align` regions, `94` §7); no example or chapter shows a user how; `--link oak-image` hangs on a failed assertion (targets reviewer) | Yes |
| Assembler units in library packages | F7 | Yes, but decide the module format question first |
| A litmus or schedule-exploration tool a user can run on their own lock-free code | Only hand-built Go executions and the herd gate | Yes |

## 6. Debt and maintainability

- **Three sources for one mapping.** The acquire mapping lives in `codegen/memory.go` (macro), in
  the native table of `65` §7a, and in `Oak.AArch64Memory`; F2 is what happens when they are not
  generated from one table. The same holds for the system-register catalog (F15).
- **`94-assembler.md`** (11,185 lines) is a development log. The surface contract is 380 lines.
- **`55-parallelism.md`** mixes one implemented section with nine of intent.
- **Dead code:** `volatileReadC`, `volatileWriteC`, `semir.VolatileEffect` (F8).
- **Tests that cannot fail where they run.** `TestLitmusAArch64OfficialModel` skips without
  `herd7`. The threaded ring tests are not host-gated, `arm64-hosts.yml` runs only host-gated
  tests, and `rings.yml` runs on ubuntu-24.04; I found no arm64 job that runs them. The strong
  ordering of x86-64 hides a missing release or acquire (ThreadSanitizer still sees unordered
  pairs).
- **`no-neon.yml`, `generalization.yml`, `resource-boundaries.yml`** run on pull requests only; a
  direct push to `specification` skips them.
- **Diagnostics.** `Atomic[Bool]` prints the same error twice and a third "invalid type
  annotation"; copying a record with a cell cascades into "undefined variable: i32_bits_u32"; the
  borrow error of F3 is located at `inline:publish:1:7:23`, a compiler-internal position.
- **Examples** are not built in CI (F14, F4).

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion (testable) | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| CS-01 | Complete the language memory model | F1 | `66`–`68` state: happens-before is irreflexive; a read may not observe a write that happens after it, nor one overwritten by a write that happens before the read. `MemoryExecution.Validate` rejects rows 1–4 of `$WORK/gomm/main.go`; new tests `TestLitmusCoherenceSameThread`, `TestLitmusLoadBufferingReleaseAcquireCycleForbidden`; Lean `HappensBefore` carries the same hypotheses; all existing `semir` tests pass | M | P0 | |
| CS-02 | One acquire mapping, stated and enforced | F2 | After the decision: `otool -tv` of `p_acq` on darwin/arm64 and `--cpu cortex_a76` on freestanding show only the admitted load; the gate test runs at `-march=armv8-a`, `-march=armv8.3-a+rcpc` and `-mcpu=apple-m1`; `69` §2, `STATUS.md:191`, `65` §7a and `Oak.AArch64Memory` say the same thing; a litmus pair distinguishes `STLR;LDAR` (`Never`) from `STLR;LDAPR` (`Sometimes`) | S | P0 | Q1 |
| CS-03 | State the 1.0 execution model and reserve the words | R3, R4, F11 | A section in `66` (or `55`): single-threaded; what foreign threads and interrupt handlers may share. `spawn`, `async`, `await`, `yield` rejected as names with a coded error; `65` §1 says a view of cells is reserved | S | P0 | Q2 |
| CS-04 | Namespace or reserve the atomic names | R1 | Either `atomic.load_acquire(cell)` compiles and the flat names are gone from the corpus, or declaring a function named `atomic_*` is a coded error | S | P0 | Q3 |
| CS-05 | Marks and gates for the surfaces of this report | Section 4 table | `STABILITY.md` has rows for atomics, the memory model, volatile and MMIO, `rings`, `tensor`, `shape`, `mx`; the experimental mechanism the language-design reviewer proposes rejects `import("rings")` without the opt-in line | S | P0 | their gate item |
| CS-06 | Refuse an `.oakasm` file outside the root package (or support it) | F7 | `$WORK/asmmod` fails with a coded diagnostic naming `kern/k.arm64.oakasm`; or prints the refutation of the wrong unit | S | P0 | |
| CS-07 | Record machine trust like foreign trust | F5, F6 | `oak vet asmp/p6` lists a coded assumption for the trusted unit and for `system`; `--profile strict` rejects it without an `admit` line; `priv/h3.oak` fails with `OAK-E0101`; `priv/h1.oak` is refused for a hosted target | M | P0 | effects reviewer's items for F7, F8 |
| CS-08 | Derive an assembler unit's effects from its instructions | F6 | `asmp/p8` fails: `effects { }` contradicts `svc` | S | P1 | CS-07 |
| CS-09 | Native atomics for owned cells | F3 | `oak build --verified nat/main.oak` succeeds and the program exits 42; the `rings` README example compiles | M | P1 | standard-library F5 |
| CS-10 | Native litmus checker | Section 2b | A litmus form runs the 11 scalar cases under `oak test` with the same verdicts as herd, under one second in total, on darwin/arm64 and linux/arm64; `Never` verdicts carry a checked certificate; thread bodies are produced by the compiler from Oak source; the herd job moves to a nightly comparison over the upstream scalar catalogue | L | P1 | CS-01, the native instruction description |
| CS-11 | Litmus coverage for what the library uses | Section 2b | Cases for a compare-exchange claim (exclusive pair and LSE), an exchange, a release sequence, and the cyclic load-buffering outcome under seq-cst, each with a language-level twin | S | P1 | CS-01 |
| CS-12 | Threaded ring test on the native lane, on arm64 hosts | F11 | A host-gated test builds `spsc_push`/`spsc_pop` and the MPSC pair with `--native`, runs 200,000 items on pthreads on both arm64 runners, also under ThreadSanitizer | S | P1 | |
| CS-13 | Baseline architecture for freestanding/arm64 | F4 | `oak build --target freestanding/arm64 examples/hypervisor` succeeds with zig 0.16 and no `--cpu`; CI builds every directory under `examples/` | S | P1 | |
| CS-14 | Target-neutral typed MMIO | F8, R6 | A register handle has a writable type usable in parameters and records; the `h4` program builds for `freestanding/riscv64`; `arm64.mmio_*` removed or aliased; the dead volatile helpers are used or deleted | M | P1 | Q6 |
| CS-15 | Fix or delete the stale examples | F14 | `oak vet` passes on every file under `examples/`; all use the frozen declaration shape and a `package` line | S | P1 | |
| CS-16 | Native fallback for the refused vector store | F9 | `oak build --native edge/s5.oak` builds and exits 18 | S | P1 | native-arm64 reviewer's item |
| CS-17 | FFI additions | F10, F13 | `library z` (with a target qualifier) links zlib; a callback form lets `qsort` take an Oak comparator without a C file; `c.errno()` works on darwin and Linux; `c.borrow[T](f(), n)` compiles | M | P2 | |
| CS-18 | x86-64 lowering of `simd.*` | #111 | `count_eq` on `linux/amd64` contains `pcmpeqb` and `pmovmskb`; the three-witness test passes | M | P2 | |
| CS-19 | Small repairs | F15 | `rings.yml` paths name `borrowchecker/**`, `typechecker/**`, `semir/**`; a test compares the register list in `97` §1 with `semir/sysreg.go`; the launch descriptor carries a version and a no-alias note | S | P2 | |

## 8. Open questions for the maintainer

1. **Is Oak's `acquire` the stronger form (`LDAR`) or the C11 form (`LDAPR` allowed)?**
   Recommended: the C11 form. Chapters 66–68 never use the extra ordering, clang already emits
   `LDAPR` on Apple silicon, and the stronger form costs a full `LDAR` on every acquire. Then drop
   the sentence in `69` §2, admit `LDAPR` in the Lean table, and remove the RISC-V strengthening for
   symmetry. If the stronger form is wanted for the privileged profile, map acquire to
   `memory_order_seq_cst` on AArch64 as is done for RISC-V.
2. **Does 1.0 have a thread model?** Recommended: no. State single-threaded execution, the rule for
   foreign threads and interrupt handlers, and reserve the words (CS-03).
3. **Atomics as a library or as flat builtins?** Recommended: a compiler-known `atomic` library.
4. **Is `rings` in the v1 library cut?** Recommended: no; it is the one package whose intended use
   breaks a frozen rule.
5. **Are kernels, the Metal emitter, `tensor`, `shape` and `mx` part of 1.0?** Recommended:
   experimental, and the three packages move out of `stdlib` into a module of their own.
6. **Is MMIO an AArch64 feature or a language feature?** Recommended: a language feature with a
   typed handle; do not freeze `arm64.mmio_*`.
7. **Should a hosted target reject privileged instruction functions?** Recommended: yes, with a
   coded error; they can only fault there.
8. **Does herd7 stay?** Recommended: as a nightly oracle, off the merge path, once CS-10 agrees
   with it on the upstream scalar catalogue.
9. **Issue #108** asks for a protocol and typestate specification; `112-protocols.md` and four
   `STATUS.md` rows now exist. Recommended: close it or narrow it to what the model-checking
   reviewer finds missing.

## Outside my scope

- `oak build --target core/wasm32` on a file that begins with `package main` reports "top-level
  *ast.PackageStatement is outside oak.wasm.scalar.v2" (`$WORK/p_acq`). Owner: Wasm reviewer.
- The emitted C for a unit-returning atomic store is `return atomic_store_explicit(...);` inside a
  `void` function, which ISO C does not allow (clang and gcc accept it). Owner: C-backend reviewer.
