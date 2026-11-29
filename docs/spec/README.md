# Oak Language Specification

This directory is the **normative specification** of Oak.

Older top-level design documents remain valuable design history and implementation notes, but they are not authoritative when they disagree with this directory. A legacy document is retired only after its useful decisions have been reconciled here.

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

Use these terms precisely:

- **specified** — normative syntax and semantics exist;
- **implemented** — compiler/runtime behavior exists;
- **tested** — executable implementation tests cover stated properties;
- **modeled** — a machine-checkable formal model exists;
- **proved** — stated theorem/invariant is mechanically checked in the formal model;
- **refined** — an explicit machine-checked correspondence connects implementation representation/operations to the formal model.

## Authoritative documents

- `00-constitution.md` — values, design constraints, semantic axes
- `05-ergonomics-and-cost.md` — functional ergonomics and systems cost transparency
- `10-syntax.md` — lexical/layout/block rules and canonical punctuation
- `15-diagnostics.md` — first-class compiler errors, stable codes, causal labels, notes/help, and UX requirements
- `20-types.md` — type universe, subtyping, joins/meets, nominal identity
- `25-type-inference.md` — layered local inference, safe generalization, explicit module/API contracts
- `30-adts-patterns.md` — ADTs, GADT direction, constructors, and core matching semantics
- `35-pattern-analysis.md` — recursive exhaustiveness, redundancy, reachable refinements, unreachable arms, and counterexamples
- `40-records.md` — products, record identity, composition, order, layout separation
- `45-representations.md` — multiple checked representations per semantic type and representation selection
- `50-borrowing.md` — ownership, views, spans, safe/unsafe boundaries
- `56-kernels.md` — kernels: the kernel subset, its Metal and C realizations, fault semantics, launch descriptors
- `60-effects-allocation.md` — effects, arenas, slabs, handles, realtime prohibitions
- `70-strings.md` — encoded text, validation, borrowing and representation
- `72-utf8.md` — the UTF-8 leaf: scalar values, widths, counting, and the first ill-formed byte over byte views
- `73-strconv.md` — machine integers to and from decimal, hexadecimal, and binary ASCII text in caller-owned storage, with exact failure causes and scan positions
- `74-bits.md` — total bit counting, rotation, reversal, powers of two, and carry/borrow/double-width arithmetic on fixed-width unsigned integers; the import-free leaf of the standard library
- `75-standard-library.md` — standard-library architecture, package layers, API contracts, proof-directed performance, and the v1 bootstrap boundary
- `76-bytes.md` — allocation-free byte ranges, copying, movement, equality, lexicographic `Ordering`, and search over caller-owned views and spans
- `77-bitset.md` — bounded allocation-free logical bitsets over caller-owned byte storage
- `78-endian.md` — explicit fixed-width little- and big-endian integers over caller-owned byte storage
- `79-buffer.md` — allocation-free contiguous byte queues and fluent value-state builders over explicit storage
- `80-metadata.md` — typed attributes/tags and phantom semantic types
- `81-array-list.md` — bounded generic array lists over caller-owned storage, with atomic failures and ordered or constant-time removal
- `82-package-semver.md` — checked public API snapshots and automatic SemVer
- `83-modules.md` — packages, modules (`oak.mod`), imports, `pub`/`pub(opaque)` visibility, sealed imports, injective internal naming
- `84-cmp.md` — the core `Ordering` type and the `cmp` package: three-way comparison, minimum, maximum, and clamp over machine integers, the `Ordering` algebra, and the explicit total and partial floating-point orders
- `89-atomic.md` — the `atomic` package: the qualified namespace of the atomic builtins, the fetch family, fetch-max/fetch-min compositions, and the per-target admission and progress table
- `71-codecs.md` — phantom-typed producer/consumer codecs: formats, encodings, policies, and validation state as erased type parameters (normative design)
- `90-backend.md` — executable lowering and C-backend requirements
- `91-wasm.md` — experimental Core Wasm scalar profile and explicit verification boundary
- `91-wasm-execution.md` — binary module decoding/linking, scalar type safety, control/call execution, assembler composition and engine correspondence
- `92-ffi.md` — the `c` interface library, extern bindings, and the abstract assembly interface
- `93-simd.md` — portable SIMD vectors and architecture vector instruction functions
- `94-assembler.md` — typed abstract assembly units and register types (normative design)
- [94-arm64-control-flow-proofs.md](94-arm64-control-flow-proofs.md) — Boolean terminator layout, decoded branch transitions, and source-to-object witnesses
- [94-arm64-condition-provenance.md](94-arm64-condition-provenance.md) — decoded CMP/CSET provenance composed with Boolean branch routing
- [ARM64 SSA edge-copy proofs](94-arm64-edge-copy-proofs.md)
- [ARM64 spill byte-memory proofs](94-arm64-spill-memory-proofs.md)
- [94-rv64-compressed-control-proofs.md](94-rv64-compressed-control-proofs.md) — compressed RV64 branch/jump encoding proofs and production evidence
- [94-rv64-relaxation-proofs.md](94-rv64-relaxation-proofs.md) — shrinking layout, range preservation, and relaxation termination proofs
- [94-rv64-materialization-proofs.md](94-rv64-materialization-proofs.md) — signed literal expansion, register semantics, and emitted-byte correspondence
- [94-rv64-call-execution-proofs.md](94-rv64-call-execution-proofs.md) — relocated call/address execution and indirect-jump register semantics
- [94-rv64-direct-control-proofs.md](94-rv64-direct-control-proofs.md) — direct branch/jump execution, verifier decisions, and compressed fall-through
- [94-rv64-control-flow-proofs.md](94-rv64-control-flow-proofs.md) — selector routing certificates and all-state successor correctness
- [94-rv64-comparison-proofs.md](94-rv64-comparison-proofs.md) — decoded i64/u64 comparison producers composed with successor routing
- `112-protocols.md` — protocol declarations: machines, guards, projections, lowering, typestate, model checking
- `113-literals.md` — literal sets: the `literals` declaration and the Teddy scanner it projects
- `120-io.md` — the `io` port: completion rings over positioned storage, its simulated and native realizations, and how the port path resolves
- `121-object-store.md` — the object-store port: keyed objects with generation preconditions
- `122-stream.md` — byte streams: the transfer contract, the freestanding in-memory realization, and the bounded `read_full`, `write_all` and copy machines
- `STATUS.md` — implementation and proof coverage matrix
- `../targets.md` — per-target code generation, formal verification and optimization maturity

The files above are introduced incrementally. Until a feature has an authoritative document here, its legacy document remains design input rather than normative law.

## Formal verification layout

```text
spec/
  lean/
    Oak/
      TypeLattice.lean
      Effects.lean
      Borrowing.lean
      Diagnostics.lean
      ...
  tla/
    ...
```

Lean is the primary proof layer for local algebraic and semantic laws: type lattices, refinements, effect subsumption, bounds, ownership facts, representation-independent compiler invariants, and structural diagnostic invariants.

TLA+ (or another explicit state-machine model checker) is appropriate when the property is fundamentally temporal/concurrent: ownership transfer across actors, asynchronous protocols, scheduler/queue interaction, or other behavior over traces.

## Proof/code relationship

The default maturity path is:

```text
normative spec
    ↓
Lean/TLA+ model + proofs
    ↓
implementation property tests against the same laws
    ↓
explicit refinement for load-bearing compiler/runtime components
```

The first refinement targets should be small and foundational: the type lattice, delimited parser cursor contract, borrow-state transitions, effect subsumption, exact source-span conversions, and first-class diagnostic structure.


- [Native testing and simulation](110-testing.md): `oak test`, generated inputs,
  shrinking, corpus/replay, libFuzzer export, and bounded virtual-time events.
- [Standard test properties](111-test-properties.md): ready-made laws
  (algebraic, lattice, case analysis, operation idempotency, atomicity,
  durability, convergence) and consistency-model and isolation checkers over
  recorded histories.
- [The oak command](115-tooling.md): one binary with the shape of the Go tool —
  `build`, `run`, `install`, `vet`, `test`, `list`, `env`, `version`, `clean`, and
  `oak mod init|download|tidy|edit|graph|why` plus the semver commands.
