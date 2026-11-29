# RISC-V (RV64) Memory Refinement

Status: implemented as an evidence layer (`codegen/riscv64_memory_refinement_test.go`,
`spec/lean/Oak/RiscVMemory.lean`). The RISC-V counterpart of
`69-aarch64-memory-refinement.md`, for dbs's second target (ask 6,
`docs/notes/dbs-feedback-2026-09.md`).

The same stack, and the same care about what each layer claims:

```text
Oak source atomics
        |
        v
C11 explicit atomics             executable backend mapping (one C for every target)
        |
        v
Clang RV64 assembly              implementation witness
        |
        +----> instruction-family admission checks
        |
Oak language execution model
        +----> SB / MP / LB / IRIW small-state litmus checks (shared)
        |
Lean RVWMO local-order model
        +----> kernel-checked instruction-class capability proofs
```

## 1. What the C11 mapping gives, and what it does not

The ISA's recommended C11 mapping (RISC-V Unprivileged ISA, Appendix A
"Mappings from C/C++ primitives to RISC-V primitives"), as clang emits it
for `-march=rv64gc`:

| C11 operation | RV64 instructions |
| --- | --- |
| load relaxed | `ld` |
| load acquire | `ld; fence r,rw` |
| load seq_cst | `fence rw,rw; ld; fence r,rw` |
| store relaxed | `sd` |
| store release | `fence rw,w; sd` |
| store seq_cst | `fence rw,w; sd; fence rw,rw` (LLVM 20+; clang 18 emits Table A.6's `fence rw,w; sd` — both admitted, `c11_store_seqCst_trailing_fence_optional`) |
| RMW relaxed / acquire / release / acq_rel, seq_cst | `amo*` / `amo*.aq` / `amo*.rl` / `amo*.aqrl` |
| CAS relaxed / acq_rel / seq_cst | `lr; sc` / `lr.aq; sc.rl` / `lr.aqrl; sc.rl` |
| fence acquire / release / acq_rel / seq_cst | `fence r,rw` / `fence rw,w` / `fence.tso` / `fence rw,rw` |

Under RVWMO an `.aq` annotation alone, and the `ld; fence r,rw` sequence,
are **RCpc**: a release store and a later acquire load to another address
may reorder — nothing orders the store before the load. This is the RISC-V
analogue of AArch64's `LDAPR`.

## 2. Oak's RISC-V OS-profile acquire

Oak's OS profile requires RCsc acquire for acquire loads and for every
acquiring read-modify-write (`69-aarch64-memory-refinement.md` §2). On
RISC-V that is:

| Oak operation | Admitted RV64 mapping |
| --- | --- |
| acquire load | the seq_cst load sequence `fence rw,rw; ld; fence r,rw` |
| acquire RMW (`fetch_add`, `exchange`) | `amo*.aqrl` |
| acquire and acq_rel compare-exchange | `lr.aqrl; sc.rl` (the seq_cst pair) |

Everything else keeps the C11 mapping. The strengthening is the smallest
one: the Lean model proves the C11 mapping already meets Oak's requirement
for every other order (`c11_amo_valid_except_acquire`,
`c11_lrsc_valid_except_acquires`, `c11_load_valid_except_acquire`).

The backend emits one C translation unit for every target, so the
selection is a preprocessor fact: the atomics prelude defines
`OAK_ORDER_LOAD_ACQUIRE`, `OAK_ORDER_RMW_ACQUIRE`, `OAK_ORDER_CAS_ACQUIRE`,
and `OAK_ORDER_CAS_ACQ_REL` as `memory_order_seq_cst`,
`memory_order_acq_rel`, `memory_order_seq_cst`, `memory_order_seq_cst`
under `__riscv`. Under `__aarch64__` only the load macro is strengthened,
to `memory_order_seq_cst`, so that an acquire load is `LDAR` and never
`LDAPR` (`69-aarch64-memory-refinement.md` §2, §3a); elsewhere all four are
the plain C11 orders. Acquire loads and
RMWs are spelled through these macros; release, relaxed, and seq_cst
orders are spelled literally.

## 3. Lock-free admission

The RISC-V compile carries the same `_Static_assert(__atomic_always_lock_free(...))`
admission for `u8`, `u16`, `u32`, `u64` as the AArch64 layer, so a build
whose carrier is not lock-free fails in the C compiler rather than pulling a
locked routine from libatomic.

**The A extension.** Every mapping in §1 and §2 is a load or store between
fences, an AMO, or an LR/SC pair. The AMOs and LR/SC are the A extension;
a processor without it has no lock-free read-modify-write, and a C compiler
reports every carrier as not lock-free there (the max lock-free size is 0).
This chapter therefore covers a build only for a processor with A, and the
toolchain's defaults are:

| Target | Default processor | A | A program with an atomic cell |
| --- | --- | --- | --- |
| `linux/riscv64` | the toolchain's baseline, `rv64gc` | yes | builds; atomics are the instructions of §2, no libatomic reference |
| `freestanding/riscv64` | `generic_rv64+m` (RV64IM) | no | refused by Oak (`OAK-R0402`) |
| `freestanding/riscv32` | `generic_rv32+m` (RV32IM) | no | refused by Oak (`OAK-R0402`) |

The refusal is Oak's, not the C compiler's. When the build's processor
(`--cpu`, else `OAKCPU`, else the target's default) is known to lack A, the
C stage reports each atomic cell the program declares storage for — the
program's own before the standard library's, at most eight — against the
word `Atomic` of its declaration, with code `OAK-R0402`:

```text
error[OAK-R0402]: cell.oak:3:7: Atomic[u32] cannot be built for
freestanding/riscv64: RISC-V atomics need the A extension (lr/sc and the
amo instructions), which the processor generic_rv64+m (the default for
freestanding/riscv64) does not have; build with --cpu generic_rv64+m+a
(docs/spec/69-riscv-memory-refinement.md section 3)
```

No C compiler is run and nothing is written; `--emit-c` is refused the same
way. A program that declares no cell builds for these processors as before.

"Known to lack A" is decided only for a processor name that spells its
extensions: a `generic…` name with feature suffixes (`generic_rv64+m`), or
an ISA string (`rv64imc`). For any other named processor (`sifive_u74`) Oak
does not decide, and the static assertion above remains the check. The
processor is Oak's, as it is for the asm lane (`90-backend.md` §2a): a
compiler named by `OAK_CC`, and a GNU cross compiler, are not passed
`-mcpu`, so a build through one of them for a processor with A names it
with `--cpu`.

The audited opt-out of `65-machine-memory.md` §6 lifts the refusal with the
assertion it lifts: `OAK_CC` with `-DOAK_ATOMIC_ACCEPT_LOCKED` in
`OAK_CFLAGS`, under the default profile only. Such a build calls the C
library's locked `__atomic_*` routines, which the build must supply and
which this chapter does not cover: none of §1, §2 or §4 describes it. The
strict profile has no opt-out.

`TestE2EAtomicExtensionRefusedOnRISCVWithoutA` holds the table and the
opt-out for both emitters; `TestE2EAtomicExtensionAgreesWithTheCCompiler`
compiles the same C without A (the C compiler's assertion fails) and with A
(`amoadd.w`, no `__atomic_` reference); `TestBuildRefusesAtomicsOnRISCVWithoutA`
runs `oak build` for the two freestanding defaults.

Whether the freestanding defaults should carry A is not decided here. The
64-bit default is RV64IM because the C the backend emits leans on the
integer multiply and the companion object is soft-float; A changes neither.
It would change the default ISA of a target, which is the owner's decision.

## 4. Formal instruction-class model

`spec/lean/Oak/RiscVMemory.lean` models the local capabilities over the
same `LocalOrdering` (acquire, release, RCsc acquire) as the AArch64 model,
with instruction classes for `fence r,rw`, `fence rw,w`, `fence.tso`,
`fence rw,rw`; loads and stores as an access with fences around it; AMO
annotations `.aq`, `.rl`, `.aqrl`; and LR/SC pairs. Lean proves:

- the C11 acquire load, `amo.aq`, and the `lr.aq; sc.rl` pair do **not**
  satisfy Oak's RCsc acquire (`c11_acquire_load_is_rcpc`,
  `c11_acquire_amo_is_rcpc`, `c11_acqrel_lrsc_is_rcpc`) — the finding that
  set §2;
- Oak's mapping satisfies every required load, store, fence, AMO, and
  LR/SC order (`oak_load_profile_valid`, `oak_store_profile_valid`,
  `oak_fence_profile_valid`, `oak_amo_satisfies_local_order`,
  `oak_lrsc_satisfies_local_order`);
- seq_cst selects the intended classes (`oak_seqCst_amo_is_aqrl`,
  `oak_seqCst_fence_is_full`), and the strengthened spellings are the
  ones the macros select.

These proofs are local, as the AArch64 ones are. `Oak.SequentialConsistency`
remains the separate global-order layer.

**RVWMO instantiated (`spec/lean/Oak/RVWMO.lean`).** The rules of the
RISC-V weak memory model the mapping leans on are stated as an axiomatic
structure over memory events — a global memory order that is irreflexive
and transitive, PPO rule 4 (a FENCE orders every operation its predecessor
set covers before every operation its successor set covers, and PPO is
within the global order), and the load-value axiom's two consequences (a
load that reads another hart's store is globally after it; a load that
reads the initial value is globally before every store to its location).
Under them the two litmus results the OS profile relies on are theorems:
`message_passing` — payload write, `fence rw,w`, flag store on one hart;
`fence rw,rw`, flag load reading that store, `fence r,rw`, payload read on
another — puts the payload write globally before the payload read; and
`store_buffering` — two harts each storing, `fence rw,rw`, and loading the
other's location — cannot both read the initial values. The fences named
are the ones `Oak.RiscVMemory.oakStore`/`oakLoad` emit
(`release_store_fence`, `acquire_load_fences`); the C11 acquire load's
missing leading fence is exactly what the store-buffering argument needs,
the RCpc gap §2 records.

## 5. CI gate

The `RISC-V Memory Refinement` job requires a clang with the riscv64
target (`OAK_REQUIRE_RISCV64_CLANG=1` turns absence into a failure),
compiles the Oak-generated atomics for `riscv64-unknown-none-elf
-march=rv64gc`, and checks the instruction families per function: the full
fence before acquire and seq_cst loads, the release fence before release
stores, `.aqrl` on every acquiring AMO and never `.aq` alone, `lr.aqrl`
with `sc.rl` on acquiring compare-exchanges. Locally the test finds clang
on PATH, Homebrew LLVM's, or `zig cc`, and skips without one.

## 5a. Consumers (landed)

`stdlib/rings.oak`'s SPSC, MPSC, MPMC, and intrusive MPSC rings are the
first lock-free consumers checked under this gate:
`compiler/e2e_rings_targets_test.go` compiles their operations for
`riscv64-unknown-none-elf -march=rv64gc` and requires the fence before
each acquire load and release store, `lr`/`sc` for the compare-exchange
claims, and `amoswap.w.aqrl` for the intrusive push's exchange; the
threaded harness cross-builds for `linux/riscv64` and runs under user-mode
QEMU where present (`67-memory-ordering.md` §11's "rings under RVWMO").

## 6. What this does not yet prove

- That clang's RVWMO lowering of C11 is itself correct; the Sail RISC-V
  golden model is an oracle for the assembler lane (`94-assembler.md` §9),
  not yet for concurrent executions.
- Cycle costs of the strengthened acquire on real cores; the choice is the
  OS profile's simple reviewable rule, as on AArch64, and a weaker RCpc
  source operation stays a separate future contract.
- Anything about the Zacas/Zabha extensions or `amocas`; the model covers
  the `A` extension's AMOs and LR/SC.
