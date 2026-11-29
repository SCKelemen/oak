# The `atomic` package

Status: normative. The qualified namespace, the four added fetch operations,
and the fetch-max and fetch-min compositions are stabilizing. Target
admission is inherited from `65-machine-memory.md` §6 and is a C-build
assertion, not yet a located Oak diagnostic (§9).

## 1. Scope and the decision

`atomic` is the standard library's lowest package: it depends on nothing but
the language, and concurrent packages (`rings` today) sit above it. It is
freestanding and belongs to the pure foundation layer of
`75-standard-library.md` §6.

The package does **not** wrap the atomic primitives in functions, and does
not define a cell type. Both already exist in the language, and Oak cannot
re-express either at zero cost:

- **The cell type is `Atomic[T]`** (`65-machine-memory.md` §1). Non-atomic
  access to a cell is already a type error: a cell cannot be assigned, read
  as a value, matched, used with an operator, copied, passed, or returned. A
  library cell type could add nothing to that and would have to be a record
  around a cell, which the language then forbids nesting in another record.
- **A cell operand is a storage path** — `counter`, `cursor[0].tail`,
  `seqs[i]` — and a function cannot receive one. The one way a cell crosses
  a call is as an element of a writable span (`[*]Atomic[T]`, `[*]Record`).
  A function `load_acquire(cells, i)` would therefore pay a bounds check the
  builtin does not, could not reach a cell that is a record field (every
  cell of `rings.SpscCursor` is one), and in the native backend would be a
  call. That is the indirection `75-standard-library.md` §4 and §10 rule
  out.

So the primitives stay builtins, and the package is three things:

1. **the namespace** (§3): `atomic.<operation>_<order>` *is* the builtin
   `atomic_<operation>_<order>`, resolved before type checking, so the
   qualified spelling emits the same program in every backend;
2. **the missing operations**: `fetch_sub`, `fetch_and`, `fetch_or`, and
   `fetch_xor` join the builtin family at all five orders (§3), because
   every supported target has them as primitives and C11 names them;
3. **the compositions** (§4): `fetch_max` and `fetch_min`, which have no
   primitive on every target and no C11 spelling, written in Oak as strong
   compare-exchange loops over a span-borrowed cell.

Target admission (§6) is a property of declared storage, not of a call, and
stays with the compiler.

## 2. The builtin family below the package

One descriptor table (`semir.LookupAtomicBuiltin`) owns the family; the
checker, the interpreter, and both backends read it.

| Family | Orders | Result |
| --- | --- | --- |
| `load` | relaxed, acquire, seq_cst | the cell's value |
| `store` | relaxed, release, seq_cst | `()` |
| `fetch_add`, `fetch_sub`, `fetch_and`, `fetch_or`, `fetch_xor` | all five | the prior value |
| `exchange` | all five | the prior value |
| `compare_exchange` | the nine `(success, failure)` pairs of `65-machine-memory.md` §3 | the observed value |
| `fence` | acquire, release, acq_rel, seq_cst | `()` |

That is forty-nine builtins. Carriers are `u8`, `u16`, `u32`, `u64`, `i8`,
`i16`, `i32`, `i64` and nothing else.

| Realization | Cells reached | Notes |
| --- | --- | --- |
| Interpreter | every storage path | Sequential value semantics over one `sync/atomic` cell; not a weak-memory oracle. Read-modify-writes wrap at the carrier's width. |
| C backend | every storage path | `_Atomic(T)` storage and the C11 `atomic_*_explicit` primitives; per-carrier lock-free assertion (§6). Every target the C backend reaches. |
| Native AArch64 | span elements and fields of span elements | `ldr`/`ldar`, `str`/`stlr`, `dmb`, and the exclusive loop for every read-modify-write and compare-exchange; a named or local cell is left to the C backend. |
| Native RV64 lane | none | Every atomic is rejected by the lane (`the atomic … on the rv64 lane`) and the function is compiled by the C backend. |
| Core WebAssembly | none | Rejected: `Atomic[T]` is outside the scalar subset of Oak's direct Wasm emitter. WASI builds go through the C backend. |

## 3. The namespace and the operation matrix

```oak
import("atomic")

atomic.load_acquire(cursor[0].tail)
atomic.store_release(cursor[0].tail, tail + u32(1))
atomic.fetch_or_relaxed(flags[i], mask)
atomic.compare_exchange_acq_rel_acquire(cell, expected, desired)
atomic.fence_seq_cst()
```

In a package that imports `atomic` unsealed, a call `atomic.M(...)` where the
package declares no member `M` and `atomic_M` is a builtin of §2 is that
builtin. The module loader substitutes the builtin's identifier during
elaboration (`83-modules.md` §7); the type checker, the interpreter, the
extraction, and the backends see the flat call. Consequences:

- The matrix under the namespace is exactly §2's: there is no
  `atomic.load_release`, no `atomic.fence_relaxed`, no compare-exchange pair
  outside the nine. Such a name is `OAK-M0105` (no such member).
- The builtin's own rules and diagnostics apply unchanged: the first operand
  is a storage path to an `Atomic[T]` cell, values have the carrier's type,
  and the effect is the builtin's (`Memory.AtomicLoad[order]` and the rest,
  `65-machine-memory.md` §5).
- The qualified name is callable only. It is not a function value and cannot
  be passed or bound.
- A sealed import of `atomic` exposes its signature and nothing else; the
  namespace does not widen it.
- The flat spellings remain valid without the import. They are the language
  surface; `atomic.` is the library spelling of the same thing.

**The added operations.** For a cell holding `p` and an operand `v` of the
carrier type, at any of the five orders:

| Builtin | Cell afterwards | Result |
| --- | --- | --- |
| `atomic_fetch_sub_<order>(cell, v)` | `p - v`, wrapping at the carrier's width | `p` |
| `atomic_fetch_and_<order>(cell, v)` | `p & v` | `p` |
| `atomic_fetch_or_<order>(cell, v)` | `p \| v` | `p` |
| `atomic_fetch_xor_<order>(cell, v)` | `p ^ v` | `p` |

Each is one atomic read-modify-write: the same event class, effect
(`Memory.AtomicRMW[order]`), and legality row as `fetch_add`. They lower to
`atomic_fetch_{sub,and,or,xor}_explicit` in C and to the exclusive loop with
`sub`/`and`/`orr`/`eor` in the native AArch64 backend.

## 4. Compositions: fetch-max and fetch-min

```oak
pub fetch_max_u32_relaxed: (cells: [*]Atomic[u32], index: u32, value: u32): u32
pub fetch_max_u32_acq_rel: (cells: [*]Atomic[u32], index: u32, value: u32): u32
pub fetch_max_u32_seq_cst: (cells: [*]Atomic[u32], index: u32, value: u32): u32
```

and the same three for `fetch_min_u32`, `fetch_max_u64`, and `fetch_min_u64`:
twelve functions. The comparison is unsigned.

**Meaning.** The cell `cells[index]` holding `p` afterwards holds
`max(p, value)` (`min` for fetch-min), and the result is `p`. The operation
is linearizable: it takes effect at one successful compare-exchange, or, for
a `_relaxed` call that writes nothing, at the read that observed a value
already at or beyond `value`.

**Orders.** The three forms differ in what they synchronize, and the
difference is deliberate:

- `_relaxed` synchronizes nothing. When the cell already holds the result it
  returns after a relaxed load, or after a failed compare-exchange that
  observed such a value, and performs no write. A high-water mark that is not
  moving costs a load and never takes the cache line exclusive.
- `_acq_rel` and `_seq_cst` complete a compare-exchange at that order on
  **every** call, writing the result even when it equals the prior value.
  Every call is therefore an atomic read-modify-write: it is in the cell's
  modification order, continues its release sequence
  (`67-memory-ordering.md` §2), publishes what its thread did before it, and
  acquires what earlier writers published — what a primitive fetch-max at
  that order would do. The compare-exchange pairs are `acq_rel`/`acquire`
  and `seq_cst`/`seq_cst`. The loop's first read is a relaxed load used only
  as the first expected value; it is not the operation.

Signed carriers, the 8- and 16-bit carriers, and the other two orders are
omitted until a consumer needs them; each is the same eight lines.

## 5. Public contract

For the namespace, each dimension is the builtin's and is stated by
`65-machine-memory.md`; this table states it once for the whole surface and
adds the compositions.

| Dimension | Statement |
| --- | --- |
| Meaning | §2–§4. Loads return the cell's value; stores replace it; the fetch family and exchange return the prior value; compare-exchange returns the observed value, which equals `expected` exactly on success. |
| Failure | No operation has a recoverable failure. Compare-exchange is strong: it does not fail spuriously, and a failed one writes nothing. A composition's `index` outside `cells` traps as any span index does, before any access. Arithmetic wraps; nothing traps on overflow. |
| Storage | The operand is a cell the caller owns, named by storage path (namespace) or borrowed as a writable span for the call (compositions). Nothing is copied, retained, or allocated; a cell is always initialized (zero at declaration). Alignment is the carrier's natural alignment, which `_Atomic(T)` guarantees. |
| Effects | Namespace: `Memory.AtomicLoad`, `AtomicStore`, `AtomicRMW`, `AtomicCompareExchange`, `AtomicFence`, each with its order. Compositions: `Memory.AtomicLoad[relaxed]` and `Memory.AtomicCompareExchange` at the pair of §4. No allocation, I/O, blocking, or syscall. |
| Cost | Namespace: one atomic instruction, or one exclusive loop where the target has no single instruction (§6, §7); no call. Compositions: one relaxed load plus one compare-exchange per attempt; O(1) space. |
| Determinism | Single-threaded, every operation is a function of the cell and its operands, identical on every target and backend. Concurrently, results depend on the schedule within what the memory model (`66`–`68`) allows. |
| Concurrency | Any thread may call any operation on any cell. Orders are as named. Progress is in §6: loads, stores and fences are wait-free; the fetch family, exchange, and compare-exchange are wait-free where the target has the instruction and lock-free where they are an exclusive loop; the compositions are lock-free. No memory is reclaimed. ABA is the caller's concern for compare-exchange on values that can recur. |
| Security | No input limits beyond the index check. No constant-time claim: an exclusive loop's iteration count and the `_relaxed` early return depend on contention and on the values compared. No authority is consumed. |
| Evidence | §8. |

## 6. Target admission and progress

**Admission.** A carrier is admitted on a target when C11 atomics of that
width are always lock-free there. The C backend asserts this for every
carrier the program *declares storage for* (`65-machine-memory.md` §6): a
static assertion per carrier in the generated C, which fails the build
instead of linking a locked `libatomic` fallback. `OAK_ATOMIC_ACCEPT_LOCKED`
on the build line accepts the fallback knowingly; the strict profile removes
that opt-out (`85-discipline.md` §7). The compositions introduce no carrier
of their own: they are admitted exactly when the cell they are given is.

Measured by cross-compiling one program that declares all four widths
(clang 23, `-ffreestanding -Os`), the carriers rejected are:

| Target and processor | 8/16-bit | 32-bit | 64-bit |
| --- | --- | --- | --- |
| AArch64 (ARMv8.0 and later); x86-64 | admitted | admitted | admitted |
| RISC-V 64 with the A extension (`rv64ima`, `rv64gc`) | admitted | admitted | admitted |
| RISC-V 64 without A (`rv64im`, the freestanding default `generic_rv64+m`) | **rejected** | **rejected** | **rejected** |
| Arm Cortex-M3, M4, M7, M33 (ARMv7-M, ARMv8-M Mainline) | admitted | admitted | **rejected** |
| Arm Cortex-M0+ (ARMv6-M) | **rejected** | **rejected** | **rejected** |
| RISC-V 32 with A (`rv32ima`) | admitted | admitted | **rejected** |
| RISC-V 32 without A (`rv32im`, the freestanding default `generic_rv32+m`) | **rejected** | **rejected** | **rejected** |
| wasm32 WASI, with or without the threads feature | admitted | admitted | admitted |
| Core WebAssembly | not supported: `Atomic[T]` is rejected by the emitter (§2) | | |

A rejection today is the C compiler's error on the typedef
`oak_atomic_lock_free_<carrier>`, not a diagnostic at the Oak declaration
(§9). On wasm32 WASI without threads the program is single-threaded and the
C compiler lowers atomics to ordinary accesses; they are admitted and
trivially wait-free.

**Progress.** Per operation, on an admitted carrier:

| Operation | AArch64 with LSE (ARMv8.1) | x86-64 | RISC-V with A | AArch64 ARMv8.0, Arm-M |
| --- | --- | --- | --- | --- |
| `load`, `store`, `fence` | wait-free | wait-free | wait-free | wait-free |
| `fetch_add`, `fetch_sub`, `exchange` | wait-free: `ldadd`, `swp` | wait-free: `lock xadd`, `xchg` | wait-free: `amoadd`, `amoswap` | lock-free: exclusive loop |
| `fetch_and`, `fetch_or`, `fetch_xor` | wait-free: `ldclr`, `ldset`, `ldeor` | lock-free: a `lock cmpxchg` loop when the prior value is used | wait-free: `amoand`, `amoor`, `amoxor` | lock-free: exclusive loop |
| `compare_exchange` | wait-free: `cas` | wait-free: `lock cmpxchg` | lock-free: `lr`/`sc` loop | lock-free: exclusive loop |
| `fetch_max`, `fetch_min` (§4) | lock-free | lock-free | lock-free | lock-free |

The instruction selections are the C compiler's at `-O2` (clang; the AArch64
columns are held by a test, §7; the x86-64 and RISC-V columns were read from
its assembly once and are not gated). An exclusive loop retries until its
store succeeds; a strong compare-exchange over one retries a failed store.

Lock-free means some thread's operation completes in a bounded number of
steps; an individual call can be delayed without bound by other threads'
successful writes to the same cell. It is not a hard-realtime bound
(`65-machine-memory.md` §6). The exclusive loop additionally depends on the
platform's guarantee that an exclusive pair eventually succeeds, which the
architecture leaves to the implementation. The native AArch64 backend always
emits the exclusive loop, including on LSE processors; the C backend emits
what the C compiler selects for the build's processor.

## 7. Cost: the layer is free

The namespace has no representation. The qualified and flat spellings of a
program emit byte-identical C and byte-identical native objects
(`TestE2EStdlibAtomicNamespaceEmitsTheBuiltins`). At `-O2` on AArch64, each
operation through a record field of a span element is the length guard and:

| Operation (seq_cst) | ARMv8.0 (`-mcpu=cortex-a53`) | ARMv8.1 LSE |
| --- | --- | --- |
| load | `ldar` | `ldar` |
| store (release) | `stlr` | `stlr` |
| fetch_add | `ldaxr; add; stlxr; cbnz` | `ldaddal` |
| fetch_sub | `ldaxr; sub; stlxr; cbnz` | `neg; ldaddal` |
| fetch_and | `ldaxr; and; stlxr; cbnz` | `mvn; ldclral` |
| fetch_or | `ldaxr; orr; stlxr; cbnz` | `ldsetal` |
| fetch_xor | `ldaxr; eor; stlxr; cbnz` | `ldeoral` |
| exchange | `ldaxr; stlxr; cbnz` | `swpal` |
| compare_exchange | `ldaxr; cmp; b.ne; stlxr; cbnz` | `casal` |

(`TestE2EStdlibAtomicNamespaceInstructions` holds both columns and requires
the qualified and flat function bodies to be the same instructions.) The
compositions are ordinary functions; the C backend inlines them at `-O2`
(`fetch_max_u64_seq_cst` is `ldr; cmp; csel; casal; cmp; b.ne` with LSE),
and the native backend calls them.

An acquire **load** is `ldar` on every AArch64 processor, as the seq_cst
load is. A C compiler would implement a C11 acquire load as `ldapr` on a
processor with FEAT_LRCPC — the default for Apple silicon builds — and
`69-aarch64-memory-refinement.md` §2 does not admit `ldapr`, so the C
backend spells an Oak acquire load as the seq_cst load on AArch64
(`OAK_ORDER_LOAD_ACQUIRE`). That chapter's §3a gates it on the processors
that have the instruction and on the build path, and §3b records the
measured cost (none visible on an Apple M4 Max).

## 8. Evidence

**Inherited** from the memory-model chapters, unchanged by this package:
order legality and the compare-exchange pair relation proved in Lean
(`Oak.MemoryOrder`); the happens-before, release-sequence, fence and seq-cst
relations specified, implemented and modeled (`66`–`68`); the AArch64 and
RISC-V refinement layers and litmus suites (`69`); the C lock-free admission
block, cross-compile-tested (`65` §6); the strong compare-exchange helper's
refinement proof (`Oak.CompareExchangeRefinement`).

**New** with this chapter:

- **Implemented:** `stdlib/atomic.oak` (twelve compositions over four step
  functions), `stdlib.BuiltinNamespaces` and the loader's substitution, and
  the twenty `atomic_fetch_{sub,and,or,xor}_*` builtins in the descriptor
  table, the checker, the interpreter, the C backend, the native AArch64
  backend, and the assembly verifier's Oak-side lowering.
- **Tested:** `compiler/e2e_stdlib_atomic_package_test.go` executes every
  operation at every order — value results, both paths of all nine
  compare-exchange pairs with the observed value, wraparound of fetch-add
  and fetch-sub at 8, 32 and 64 bits, the raising, equal and no-op paths of
  the compositions, and named, field and span cells — through the
  interpreter, the C backend, and the native AArch64 backend against a
  model; requires the qualified and flat spellings to emit identical C and
  identical native objects; checks the rejections of §3; and runs four
  threads against one cell (flags per thread, an exact counter, exact
  maximum and minimum). `e2e_atomic_wraparound_test.go` pins the carrier
  wrap in the interpreter. `e2e_stdlib_atomic_instructions_test.go` pins
  §7's table.
- **Modeled:** `semir/atomic_litmus_test.go` states §4's order contract as
  executions of the memory model: the always-writing forms publish, the
  relaxed form does not, a relaxed fetch stays inside a release sequence,
  and a plain store in its place is rejected. `Oak.MemoryOrderRefinement`
  lists the forty-nine builtins with the Go pin
  (`semir/memory_refinement_test.go`). `Oak/Stdlib/AtomicExtracted.lean` is
  the extraction of the four step functions, held by the drift test.
- **Proved:** `Oak.MemoryOrderRefinement`: every catalogued builtin is
  legal, names are distinct, the count is forty-nine. `Oak/Stdlib/AtomicLaws.lean`,
  about the extracted step functions: each is total and is the unsigned
  maximum or minimum; when the cell already holds the result the step
  returns the cell's value (the relaxed form's skipped write changes
  nothing); otherwise it returns the operand (the relaxed form's
  compare-exchange writes what the step would); the steps are idempotent
  and commutative, and the 32-bit maximum associative. The assembly verifier
  proves the native lowering of `fetch_add`, `fetch_sub`, `fetch_and`,
  `fetch_or`, `fetch_xor`, `exchange` and `compare_exchange` equal to their
  Oak bodies at the bit level, in its sequential model, at 8, 32 and 64
  bits, for a cell that is a span element.
- **Refined:** not for the new surface. There is no proof that the C11
  `atomic_fetch_*` primitives or the exclusive loops implement the model's
  read-modify-write event beyond what chapter 69 already covers for the
  instruction families.

**Not proved, and not claimed:** the compositions' loops. The extraction
fails closed on atomic operations, so there is no Lean statement that
`fetch_max` returns the prior value and leaves the maximum, nor of its
linearizability or lock-freedom; those rest on the executed tests and on the
argument in §4. The native lowering of the twelve compositions is **not
verified** by the assembly verifier (their merged paths exceed its term
budget) and is trusted under `94-assembler.md` §5, as is any function
containing a fence (`dmb` is outside the verifier) or an atomic on a field
of a multi-field record element.

## 9. Gaps and follow-ups

- **A located admission diagnostic, beyond RISC-V.**
  `75-standard-library.md` §3.1 asks for a located explanation. It exists
  for one case: a RISC-V processor known to lack the A extension is refused
  against each `Atomic[T]` declaration as `OAK-R0402`
  (`compiler/atomic_extension.go`; `69-riscv-memory-refinement.md` §3), in
  both profiles, with the default profile's opt-out read from the build
  environment. The other rejections of §6 — a 64-bit carrier on a 32-bit
  target, any carrier on a Cortex-M0 — still reach the user as the C
  compiler's static assertion, which also remains the backstop for
  processors whose names do not spell their extensions.
- **The freestanding RISC-V defaults admit no atomic.** `generic_rv64+m` and
  `generic_rv32+m` lack the A extension, so every program with a cell is
  refused for the default freestanding RISC-V processor (`OAK-R0402`) until
  `--cpu` names `+a`. Whether those defaults should carry A is an open
  decision (`69-riscv-memory-refinement.md` §3).
- **Weak compare-exchange.** Only strong exists. On exclusive-pair targets a
  loop around a strong compare-exchange nests two loops; a weak form would
  let the compositions and the rings be one.
- **Pointer-sized and pointer carriers.** `usize`, pointers, and `Bool` are
  not carriers; lock-free stacks and lists over raw addresses are not
  expressible.
- **64-bit cells on 32-bit targets** are rejected (§6), by design; a
  sequence-locked or double-word contract would be a distinct type.
- **A spin hint.** There is no `pause`/`yield` operation; a busy-wait cannot
  tell the processor it is one.
- **Cache-line padding.** There is no padded cell type or line-size
  constant: `align:` takes an integer literal and a field's array length a
  literal or the record's own parameter, so a record cannot name a target's
  line size. The
  standard library therefore pads to 128 bytes, the largest line of any
  supported target, by hand, where a measurement or the record's use calls
  for it: `sync.RwMutex`, `sync.Counter`, and `rings.SpscCursor`, whose
  64-byte sides shared a line on Apple silicon and measurably slowed the
  ring (`65-machine-memory.md` §1, "Line size"). The other `rings` cursors
  and `rings.SeqCell` are still 64 bytes: the MPSC cursor measured no
  difference, the others are unmeasured, and `SeqCell` is per slot, so the
  larger line would double a ring's sequence array on every target. A named
  target constant, usable in `align:` and in a field's array length, is the
  language ask that would let each of these be the target's own size.
- **Native lowering.** Named and local cells, LSE instructions, and the
  RV64 lane are outside the native backend's atomics.
- **`rings` has not been respelled** with the qualified names. The respelling
  is behavior-identical by §7, but its sources are pinned by other
  evidence and it is left for its own change.
