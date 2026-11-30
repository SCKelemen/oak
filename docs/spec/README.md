# Oak Language Specification

This directory is the **normative specification** of Oak.

Older top-level design documents remain valuable design history and implementation notes, but they are not authoritative when they disagree with this directory. A legacy document is retired only after its useful decisions have been reconciled here (see [LEGACY_RECONCILIATION.md](LEGACY_RECONCILIATION.md)).

## Language priorities

Oak optimizes for, in order:

1. **Correctness**
2. **Performance**
3. **Simplicity**

Safety and ergonomics are cross-cutting constraints.

The language should have a tight, lightweight, orthogonal surface. Prefer composition from a small number of powerful constructs—records, ADTs/GADT-style refinements, functions, generics, pattern matching, ownership/effects, and ordinary library types—over domain-specific syntax.

## Specification layers

Every feature may have up to five linked layers:

```text
surface syntax
    ↓
static semantics
    ↓
dynamic / machine semantics
    ↓
formal model + theorems
    ↓
implementation correspondence
```

A feature is not called “formally verified” merely because a mathematical model exists. We distinguish specification proof from implementation refinement.

## Verification vocabulary

Use these terms precisely (see [GLOSSARY.md](GLOSSARY.md) for the complete disambiguation of theorem verdicts, native per-body verdicts, and status columns):

- **specified** — normative syntax and semantics exist;
- **implemented** — compiler/runtime behavior exists;
- **tested** — executable implementation tests cover stated properties;
- **modeled** — a machine-checkable formal model exists;
- **proved** — stated theorem/invariant is mechanically checked in the formal model;
- **refined** — an explicit machine-checked correspondence connects implementation representation/operations to the formal model.

## Reading path for Oak programmers

Most Oak programmers need only the 16 core user-facing chapters across Parts 1–4 before diving into target or proof internals:
[10-syntax.md](10-syntax.md), [20-types.md](20-types.md), [25-type-inference.md](25-type-inference.md), [30-adts-patterns.md](30-adts-patterns.md), [35-pattern-analysis.md](35-pattern-analysis.md), [40-records.md](40-records.md), [50-borrowing.md](50-borrowing.md), [60-effects-allocation.md](60-effects-allocation.md), [70-strings.md](70-strings.md), [83-modules.md](83-modules.md), [85-discipline.md](85-discipline.md), [92-ffi.md](92-ffi.md), [110-testing.md](110-testing.md), [112-protocols.md](112-protocols.md), [115-tooling.md](115-tooling.md), and [125-verification.md](125-verification.md).

## Authoritative documents

### Part 1 — Language Reference

Core language rules, types, memory safety, effects, modules, discipline, terminology, and compatibility commitments:

- [00-constitution.md](00-constitution.md) — values, design constraints, and semantic axes
- [05-ergonomics-and-cost.md](05-ergonomics-and-cost.md) — functional ergonomics and systems cost transparency
- [10-syntax.md](10-syntax.md) — lexical, layout, block rules, and canonical punctuation
- [15-diagnostics.md](15-diagnostics.md) — first-class compiler errors, stable code registry, causal labels, notes/help, and UX requirements
- [20-types.md](20-types.md) — type universe, subtyping, joins/meets, nominal identity, machine types, and refinements
- [25-type-inference.md](25-type-inference.md) — layered local inference, literal typing, safe generalization, and explicit module/API contracts
- [30-adts-patterns.md](30-adts-patterns.md) — ADTs, GADT direction, constructors, and core matching semantics
- [35-pattern-analysis.md](35-pattern-analysis.md) — recursive exhaustiveness, redundancy, reachable refinements, unreachable arms, and counterexamples
- [40-records.md](40-records.md) — products, record identity, composition, order, and layout specifications
- [45-representations.md](45-representations.md) — multiple checked representations per semantic type and representation selection
- [50-borrowing.md](50-borrowing.md) — ownership, views (`[]T`), spans (`[*]T`), extent facts, regions, resources, and safe/unsafe boundaries
- [60-effects-allocation.md](60-effects-allocation.md) — effects, `forbids`, effect rows, arenas, slabs, handles, realtime prohibitions, and measured constants
- [80-metadata.md](80-metadata.md) — typed attributes/tags and phantom semantic types
- [82-package-semver.md](82-package-semver.md) — checked public API snapshots and automatic SemVer
- [83-modules.md](83-modules.md) — packages, modules (`oak.mod`), imports, `pub`/`pub(opaque)` visibility, sealed imports, `derive`, and injective internal naming
- [85-discipline.md](85-discipline.md) — discipline profiles (`default`/`strict`), safe tail recursion, bounded loops, and `steady` entry points
- [GLOSSARY.md](GLOSSARY.md) — authoritative definitions of Oak verification, memory, type, effect, module, and protocol terms
- [STABILITY.md](STABILITY.md) — source-surface stability marks (`frozen`, `stabilizing`, `direction`) and change control

### Part 2 — Standard Library, Testing, Protocols & Tooling

Standard-library packages, distributed data structures, testing, protocol declarations, ports, and the `oak` CLI:

- [70-strings.md](70-strings.md) — encoded text, UTF-8 validation, borrowing, and representation
- [71-codecs.md](71-codecs.md) — phantom-typed producer/consumer codecs: formats, encodings, policies, and validation state as erased type parameters
- [72-utf8.md](72-utf8.md) — the UTF-8 leaf: scalar values, widths, counting, and the first ill-formed byte over byte views
- [73-strconv.md](73-strconv.md) — machine integers to and from decimal, hexadecimal, and binary ASCII text in caller-owned storage
- [74-bits.md](74-bits.md) — total bit counting, rotation, reversal, powers of two, and multiword arithmetic on fixed-width unsigned integers
- [75-standard-library.md](75-standard-library.md) — standard-library architecture, package layers, API contracts, proof-directed performance, and the v1 bootstrap boundary
- [76-bytes.md](76-bytes.md) — allocation-free byte ranges, copying, movement, equality, lexicographic `Ordering`, and search over caller-owned views and spans
- [77-bitset.md](77-bitset.md) — bounded allocation-free logical bitsets over caller-owned byte storage
- [78-endian.md](78-endian.md) — explicit fixed-width little- and big-endian integers over caller-owned byte storage
- [79-buffer.md](79-buffer.md) — allocation-free contiguous byte queues and fluent value-state builders over explicit storage
- [81-array-list.md](81-array-list.md) — bounded generic array lists over caller-owned storage, with atomic failures and ordered or constant-time removal
- [84-cmp.md](84-cmp.md) — the core `Ordering` type and the `cmp` package: three-way comparison, minimum, maximum, clamp, and total/partial float orders
- [89-atomic.md](89-atomic.md) — the `atomic` package: qualified namespace of atomic builtins, fetch compositions, and per-target admission and progress table
- [105-causal-frontier.md](105-causal-frontier.md) — bounded causal frontiers for distributed state tracking
- [106-crdt.md](106-crdt.md) — replicated data types (CRDTs), state merges, deltas, and synchronization
- [110-testing.md](110-testing.md) — native testing (`oak test`), generated inputs, shrinking, corpus/replay, libFuzzer export, and deterministic simulation
- [111-test-properties.md](111-test-properties.md) — standard test properties (`testing/laws`, `testing/consistency`) and consistency/isolation checkers over recorded histories
- [112-protocols.md](112-protocols.md) — protocol declarations: state machines, guards, projections, lowering, typestate, and model checking
- [113-literals.md](113-literals.md) — literal sets: the `literals` declaration and the Teddy scanner it projects
- [114-temporal.md](114-temporal.md) — temporal values and ISO 8601 text formatting and parsing
- [115-tooling.md](115-tooling.md) — the `oak` command (`build`, `run`, `install`, `vet`, `test`, `prove`, `fmt`, `mod`, `lsp`), caches, and environment
- [120-io.md](120-io.md) — the `io` port: completion rings over positioned storage, its simulated (`iosim`) and native (`ionative`) realizations
- [121-object-store.md](121-object-store.md) — the object-store port: keyed objects with generation preconditions (`objsim`)
- [122-stream.md](122-stream.md) — byte streams: the transfer contract, freestanding in-memory realization, and bounded `read_full`/`write_all`/copy machines

### Part 3 — Targets, Backends & Machine Memory

Data parallelism, GPU kernels, concurrent memory model, executable lowering, FFI, SIMD, typed assembler, and architecture-specific hardware surfaces:

- [55-parallelism.md](55-parallelism.md) — explicit data parallelism, reduction orders (`order tree | left | bounded`), and `laws`
- [56-kernels.md](56-kernels.md) — kernels: the kernel subset, Metal and C realizations, fault semantics, launch descriptors, and tensors
- [65-machine-memory.md](65-machine-memory.md) — machine memory: atomics, volatile access, and ordering builtins
- [66-memory-model.md](66-memory-model.md) — memory model: executions, happens-before, and data races
- [67-memory-ordering.md](67-memory-ordering.md) — memory ordering: modification order, release sequences, and fences
- [68-sequential-consistency.md](68-sequential-consistency.md) — sequential consistency: one explicit global order
- [69-aarch64-memory-refinement.md](69-aarch64-memory-refinement.md) — AArch64 memory refinement: compiler and machine evidence
- [69-riscv-memory-refinement.md](69-riscv-memory-refinement.md) — RISC-V (RV64) memory refinement
- [90-backend.md](90-backend.md) — executable lowering, C backend, targets, linkage, small helpers, owned arrays, and the optimization system
- [91-wasm.md](91-wasm.md) — experimental Core Wasm scalar profile and explicit verification boundary
- [91-wasm-execution.md](91-wasm-execution.md) — Wasm binary module decoding/linking, scalar type safety, control/call execution, and engine correspondence
- [92-ffi.md](92-ffi.md) — the `c` interface library, `c.extern` bindings, inbound/outbound buffers, and abstract assembly
- [93-simd.md](93-simd.md) — portable SIMD vectors and architecture vector instruction functions
- [94-assembler.md](94-assembler.md) — typed abstract assembly units, register types, and ARM64/RV64 native encoding and checking
- [95-aarch64-barriers.md](95-aarch64-barriers.md) — AArch64 barriers: explicit ordering, completion, and instruction synchronization
- [96-aarch64-mmio.md](96-aarch64-mmio.md) — AArch64 typed MMIO
- [97-aarch64-system-registers.md](97-aarch64-system-registers.md) — AArch64 system-register operations
- [98-aarch64-event-control.md](98-aarch64-event-control.md) — AArch64 event and interrupt control
- [99-el2-cold-guest-prepare.md](99-el2-cold-guest-prepare.md) — cold EL2 guest preparation
- [100-aarch64-control-transfer.md](100-aarch64-control-transfer.md) — AArch64 control transfer
- [101-el2-cold-guest-entry.md](101-el2-cold-guest-entry.md) — EL2 cold guest entry
- [../targets.md](../targets.md) — per-target code generation, formal verification, and optimization maturity

### Part 4 — Verification, Extraction & Proof Evidence

Theorem verification, end-to-end verification chain, Lean extraction, self-hosted object/Wasm/ELF proofs, architecture proof evidence, status coverage, and legacy reconciliation:

- [125-verification.md](125-verification.md) — verification: theorems, models, `oak prove`, and the discharge ladder
- [126-verification-chain.md](126-verification-chain.md) — the verification chain: source to object, per target
- [95-extraction.md](95-extraction.md) — Lean extraction from checked Oak programs
- [STATUS.md](STATUS.md) — implementation and proof coverage matrix
- [LEGACY_RECONCILIATION.md](LEGACY_RECONCILIATION.md) — reconciliation mapping from pre-spec root documents to normative chapters
- [91-selfhost-bitwise-module.md](91-selfhost-bitwise-module.md) — additive Oak bitwise Wasm module producer
- [91-wasm-assembler-proofs.md](91-wasm-assembler-proofs.md) — Wasm assembler and proof parity
- [91-wasm-call-composition.md](91-wasm-call-composition.md) — exact-artifact nested Wasm call composition
- [91-wasm-conditional-source.md](91-wasm-conditional-source.md) — source-linked unsigned conditional execution
- [91-wasm-module-copy-proof.md](91-wasm-module-copy-proof.md) — extracted complete-Wasm writer: exact name copy
- [91-wasm-module-exact-proof.md](91-wasm-module-exact-proof.md) — extracted complete-Wasm writer: universal successful modules
- [91-wasm-module-total-proof.md](91-wasm-module-total-proof.md) — extracted complete-Wasm writer: universal total outcomes
- [94-arm64-condition-provenance.md](94-arm64-condition-provenance.md) — decoded ARM64 CMP/CSET provenance composed with Boolean branch routing
- [94-arm64-control-flow-proofs.md](94-arm64-control-flow-proofs.md) — ARM64 Boolean terminator layout, decoded branch transitions, and source-to-object witnesses
- [94-arm64-edge-copy-proofs.md](94-arm64-edge-copy-proofs.md) — ARM64 SSA edge-copy proofs
- [94-arm64-spill-memory-proofs.md](94-arm64-spill-memory-proofs.md) — ARM64 spill byte-memory proofs
- [94-rv64-call-execution-proofs.md](94-rv64-call-execution-proofs.md) — RV64 relocated call/address execution and indirect-jump register semantics
- [94-rv64-comparison-proofs.md](94-rv64-comparison-proofs.md) — RV64 decoded i64/u64 comparison producers composed with successor routing
- [94-rv64-compressed-control-proofs.md](94-rv64-compressed-control-proofs.md) — RV64 compressed branch/jump encoding proofs and production evidence
- [94-rv64-control-flow-proofs.md](94-rv64-control-flow-proofs.md) — RV64 selector routing certificates and all-state successor correctness
- [94-rv64-direct-control-proofs.md](94-rv64-direct-control-proofs.md) — RV64 direct branch/jump execution, verifier decisions, and compressed fall-through
- [94-rv64-materialization-proofs.md](94-rv64-materialization-proofs.md) — RV64 signed literal expansion, register semantics, and emitted-byte correspondence
- [94-rv64-relaxation-proofs.md](94-rv64-relaxation-proofs.md) — RV64 shrinking layout, range preservation, and relaxation termination proofs
- [94-selfhost-bitwise-elf.md](94-selfhost-bitwise-elf.md) — Oak strict one-function ELF envelope
- [94-selfhost-image-admission.md](94-selfhost-image-admission.md) — raw Oak complete-image admission
- [94-selfhost-linker.md](94-selfhost-linker.md) — Oak-hosted object linker bootstrap
- [native-envelope-total-outcome.md](native-envelope-total-outcome.md) — total outcome of the strict native ELF envelope writer

The files above are introduced incrementally. Until a feature has an authoritative document here, its legacy document remains design input rather than normative law.

## Formal verification layout

```text
spec/
  oak/           # Oak-native law suites and theorems decided by `oak prove`
  lean/          # Lean 4 semantic models, refinement proofs, and extracted libraries (`Oak/`)
  lean-sail/     # Lean–Sail bridge (`OakSailBridge`)
  lean-sail429/  # Pinned Sail-to-Lean AArch64 clock, entry, exit, and image proofs
  lean-sail433/  # Pinned Sail-to-Lean framed dispatch and composition proofs
  sail/          # AArch64 Sail architectural definitions, decoder manifests, and audits
  litmus/        # Memory-model litmus tests (`aarch64/`)
  tla/           # TLA+ protocol and concurrency models (`crdt/`, `filters/`, `sync/`, `uuid/`)
  stateright/    # Stateright model-checking crate for distributed protocols
  tamarin/       # Tamarin cryptographic protocol models (`crypto/`)
  wasm-core/     # Core Wasm Lean audit and numeric certificates
```

Oak-native theorems (`spec/oak/`) are decided directly by `oak prove`'s discharge ladder. Lean 4 (`spec/lean/`, `spec/lean-sail*`, `spec/wasm-core/`) checks algebraic, semantic, and refinement proofs over extracted models and Sail architectural definitions (`spec/sail/`). TLA+ (`spec/tla/`), Stateright (`spec/stateright/`), and Tamarin (`spec/tamarin/`) model temporal, concurrent, distributed, and cryptographic protocol properties.

## Proof/code relationship

The default maturity path is:

```text
normative spec
    ↓
formal model + proofs (Oak / Lean / TLA+ / Sail)
    ↓
implementation property tests against the same laws
    ↓
explicit refinement for load-bearing compiler/runtime components
```

The first refinement targets are small and foundational: the type lattice, delimited parser cursor contract, borrow-state transitions, effect subsumption, exact source-span conversions, and first-class diagnostic structure.
