# Oak Specification Glossary

This glossary is the authoritative terminology reference for the Oak
specification. Where a word has more than one technical meaning across tools
(for example `proved` vs. `proven`, or `module` vs. `nested module`), this
document states each sense explicitly and names the normative chapter that
governs it.

## Disambiguation at a glance

| Easily confused terms | Distinction |
| --- | --- |
| `decided` / `refuted` / `proved` / `open` | Theorem verdicts reported by `oak prove` ([125-verification.md](125-verification.md) §4). |
| `proven` / `witnessed` / `trusted` | Native assembler per-body verdicts reported by the translation validator ([94-assembler.md](94-assembler.md), [126-verification-chain.md](126-verification-chain.md)). Distinct from the theorem verdict `proved`. |
| `--verified` | Build policy requiring every body in the compiled unit and its transitive callees to hold a `proven` verdict with no unverified system effects ([115-tooling.md](115-tooling.md), [126-verification-chain.md](126-verification-chain.md)). |
| `STATUS.md` `S / I / T / M / P / R` | Feature-matrix coverage columns: specified, implemented, tested, modeled, proved in model, refined to implementation ([STATUS.md](STATUS.md)). |
| `owned array` / `view` / `span` / `subslice` | `[N]T` owns storage; `[]T` (view) and `[*]T` (span) are non-owning borrows; `subslice` (slicing) is the operation that derives a narrower view or span ([50-borrowing.md](50-borrowing.md)). |
| `struct` / `semantic record` | `struct { ... }` is a nominal, ordered storage type; `{ ... }` is an order-free structural shape ([20-types.md](20-types.md) §5–§6, [40-records.md](40-records.md)). |
| `effect` / `capability` / `authority` | An **effect** is a static `Namespace.Name` operation class; a **capability** is an explicit host/storage value or port passed to code; **authority** is borrow exclusivity or resource custody ([60-effects-allocation.md](60-effects-allocation.md), [50-borrowing.md](50-borrowing.md) §9, [75-standard-library.md](75-standard-library.md)). |
| `module` / `package` / `nested module` | A **module** is a versioned `oak.mod` tree; a **package** is a directory of `.oak` files; a **nested module** (`module name { ... }`) is an inline package inside a file ([83-modules.md](83-modules.md)). |
| `Option[T]` / `Optional[T]` | Two spellings for the same two-variant sum type (`Some: T \| None`); `Option[T]` is the established library spelling and `Optional[T]` is the architecture alias ([30-adts-patterns.md](30-adts-patterns.md), [75-standard-library.md](75-standard-library.md)). |

---

## Proof and verification verdicts

- **decided** — Theorem verdict from `oak prove`: the compiler's own discharge
  ladder settled the theorem on every input of its domain — by exhaustive
  interpretation, bit-level BDD/SAT decision, or replayable LRAT certificate —
  with no counterexample and no reachable trap ([125-verification.md](125-verification.md) §4).
- **refuted** — Theorem verdict from `oak prove`: a decider found a concrete
  counterexample assignment or reachable trap that falsifies the theorem
  ([125-verification.md](125-verification.md) §4).
- **proved** — Theorem verdict from `oak prove --lean --check`: an external
  proof checker (currently Lean 4 over the extracted program) checked the
  theorem's statement without errors or disallowed axioms. The compiler never
  awards `proved` on its own; distinct from the native per-body verdict
  `proven` ([125-verification.md](125-verification.md) §4–§5).
- **open** — Theorem verdict from `oak prove`: no decider or external proof
  discharged the theorem yet. Always carries the reason (for example an
  unbounded domain, node budget, or missing proof); never silently treated as
  passing ([125-verification.md](125-verification.md) §4).
- **proven** — Native per-body verification verdict (`asm.VerdictProven`): the
  translation validator confirmed that the canonical normal form of a natively
  lowered machine body agrees with its checked Oak source body, relative to
  summarized callees and named spelling rules ([94-assembler.md](94-assembler.md) §8,
  [126-verification-chain.md](126-verification-chain.md)). Distinct from the theorem
  verdict `proved`.
- **witnessed** (`witness-checked`) — Native per-body verdict
  (`asm.VerdictWitnessed`): concrete witness inputs agreed between machine and
  source, without constituting a universal proof ([94-assembler.md](94-assembler.md)).
- **trusted** — Native per-body verdict (`asm.VerdictTrusted`): the body was
  not verified by the native verifier (for example an explicit assembly or
  system boundary) and is accepted only on trust per
  [94-assembler.md](94-assembler.md) §5.
- **`--verified` build policy** — Strict native build gate (`oak build --verified`)
  that requires every lowered body in the unit and its transitive callees to
  hold a `proven` verdict with no unverified system effects, and refuses targets
  whose verification chain is incomplete ([115-tooling.md](115-tooling.md),
  [126-verification-chain.md](126-verification-chain.md)).
- **`STATUS.md` `S / I / T / M / P / R` columns** — The six evidence dimensions
  of the feature coverage matrix in [STATUS.md](STATUS.md):
  **S** (normatively specified in `docs/spec/`),
  **I** (implemented),
  **T** (executable implementation tests cover stated laws),
  **M** (machine-checkable formal model exists),
  **P** (stated formal properties are mechanically proved or model-checked in
  the model), and
  **R** (machine-checked correspondence/refinement connects implementation
  representation or operations to the formal model).
- **discharge ladder** — The ordered sequence of verification engines used by
  `oak prove`: exhaustive finite evaluation, bit-level BDD/SAT solving with
  LRAT certificates, and external proof checking over extracted statements
  ([125-verification.md](125-verification.md)).
- **recorded assumption** — An explicit, non-fatal boundary record
  (`OAK-B0110`) emitted whenever `unsafe` code (such as `c.borrow`,
  `c.borrow_mut`, or `c.borrow_string`) asserts a foreign memory contract that
  the compiler cannot prove statically ([50-borrowing.md](50-borrowing.md),
  [92-ffi.md](92-ffi.md) §2.7).

---

## Memory and borrowing

- **owned array** (`[N]T`) — Fixed-size contiguous value storage of `N`
  elements of type `T`. Owned arrays have explicit value semantics (passed,
  assigned, and returned by copy) and serve as the owning storage from which
  views and spans are borrowed ([50-borrowing.md](50-borrowing.md) §1,
  [90-backend.md](90-backend.md) §12a).
- **view** (`[]T`) — Non-owning, read-only borrowed window (pointer + length)
  into contiguous elements owned by another binding or aggregate. Multiple
  shared views of the same owner may coexist while no writable span is live
  ([50-borrowing.md](50-borrowing.md) §1–§3).
- **span** (`[*]T`) — Non-owning, exclusive writable borrowed window (pointer +
  length) into contiguous elements owned by another binding or aggregate. While
  a span is live (`UniqueWrite`), conflicting reads or writes through the owner
  or sibling borrows are rejected ([50-borrowing.md](50-borrowing.md) §1–§3).
- **subslice** — Operation (`v[lo:hi]` or `subslice(v, lo, hi)`) that derives a
  narrower view or span over a bounds-checked range of an existing array, view,
  or span while preserving its provenance (`OwnerOf(subslice(v)) = OwnerOf(v)`)
  and access mode. In Oak terminology, *slice* / *subslice* names this
  operation; the borrowed types are *view* (`[]T`) and *span* (`[*]T`)
  ([50-borrowing.md](50-borrowing.md) §2, §7).
- **reborrow** — A borrow derived from an existing borrow — such as `view(s)`
  from a span, `subslice(s, lo, hi)`, `view(&s[i].field)`, or a region-indexed
  return — that traces back to the parent borrow's owner and suspends
  conflicting uses of the parent until the reborrow ends
  ([50-borrowing.md](50-borrowing.md) §2, §7, §8c).
- **region** — An erased compile-time lifetime parameter `R` on `View[T, R]`,
  `Span[T, R]`, or a region-carrying record/ADT that links the provenance of a
  returned borrow to one or more parameter owners without runtime overhead
  ([50-borrowing.md](50-borrowing.md) §8c).
- **extent fact** — A lexically scoped length or bounds proposition established
  by static array lengths, loop/conditional guards, or refinement types, used
  to discharge bounds checks statically ([50-borrowing.md](50-borrowing.md) §8a).
- **`Buffer[T]`** (`Buffer[T, S]`) — Custody-tracked buffer handle used across
  host and foreign/device boundaries, parameterized by element type `T` and
  protocol custody state `S` (for example `CpuOwned` vs. `DeviceOwned`)
  ([92-ffi.md](92-ffi.md) §2.8, [112-protocols.md](112-protocols.md) §5a).
- **`unsafe`** — A lexically scoped block marking a trust boundary where
  low-level operations with unchecked preconditions (such as `c.borrow` /
  `c.borrow_mut` over foreign pointers) are admitted. `unsafe` never disables
  normal type checking or borrow scoping; it records explicit assumptions
  ([10-syntax.md](10-syntax.md) §10, [92-ffi.md](92-ffi.md) §2.7).
- **owner** — The storage-bearing binding or aggregate whose lifetime bounds
  every view, span, or reborrow derived from it ([50-borrowing.md](50-borrowing.md) §2).
- **consumption** — Permanent transfer and invalidation of a unique resource
  value and its dependent aliases, distinct from temporary `UniqueWrite`
  borrowing which returns authority to the owner when the borrow ends
  ([50-borrowing.md](50-borrowing.md) §3, §9).

---

## Types and data

- **`struct`** — Representation-bearing nominal product type
  (`Name: type = struct { ... }`) selecting concrete ordered storage layout.
  Two distinct `struct` declarations are never interchangeable even if their
  fields match ([20-types.md](20-types.md) §5.1, §6, [40-records.md](40-records.md) §4).
- **semantic record** — Order-free structural product shape
  (`Name: type = { ... }`) describing member names and semantic types without
  committing to byte offsets, padding, or ABI layout; used directly as a
  generic field-shape constraint or module signature ([20-types.md](20-types.md) §5,
  [40-records.md](40-records.md) §1–§3).
- **`no_padding`** — Declared struct layout constraint (`struct(no_padding)`)
  that uses natural ordered alignment and rejects the declaration at compile
  time if any internal or tail padding byte would be inserted, providing dense
  wire bytes with natural field alignment ([40-records.md](40-records.md) §6a).
- **`packed`** — Declared struct layout policy (`struct(packed)`) placing every
  field at the running sum of preceding field sizes with alignment 1. Forbids
  atomic members and restricts borrows of misaligned array fields
  ([40-records.md](40-records.md) §6a).
- **sum type / ADT** — Nominal tagged sum type (`Name: type = | A: T | B`)
  enumerating a closed set of constructors with optional typed payloads,
  eliminated via exhaustive pattern matching ([20-types.md](20-types.md) §4,
  [30-adts-patterns.md](30-adts-patterns.md), [35-pattern-analysis.md](35-pattern-analysis.md)).
- **`Option[T]`** — Canonical optional-value sum type (`| Some: T | None`).
  `Optional[T]` is accepted as an alias denoting the same value during standard
  library migration ([30-adts-patterns.md](30-adts-patterns.md),
  [75-standard-library.md](75-standard-library.md)).
- **`Result[T, E]`** — Canonical fallible-operation sum type
  (`| Ok: T | Err: E`), composable via `try` error propagation
  ([10-syntax.md](10-syntax.md) §2d, [75-standard-library.md](75-standard-library.md)).
- **refinement** — Nominal constrained integer type
  (`Name: type = Base where pred`) whose values satisfy a `Bool` predicate over
  `value`. Values enter a refinement only through checked construction
  `Name(v)` or a compile-time discharged literal, and supply `pred` as an
  extent fact wherever in scope ([20-types.md](20-types.md) §12).
- **phantom type** — A type parameter that never appears in a value-storage
  position, distinguishing semantic identities (such as encodings, units, or
  protocol states) at compile time with zero runtime representation
  ([20-types.md](20-types.md) §9, [80-metadata.md](80-metadata.md)).
- **typestate** — Static state-machine encoding on a resource handle
  (`Handle[State]`) using phantom state marker structs projected from a
  `protocol` declaration and enforced on `via` transitions
  ([112-protocols.md](112-protocols.md) §5a).
- **`string`** — Validated UTF-8 text value (conceptually `Str[Utf8]` in
  [70-strings.md](70-strings.md)), carrying zero-allocation validation backed
  by `utf8.valid` (`Oak.Utf8Blocks.program_valid`) and preserving source
  borrowing provenance ([70-strings.md](70-strings.md), [72-utf8.md](72-utf8.md)).
- **`measured`** — A top-level integer constant declared with
  `(measured: lo, hi)` whose pinned default may be overridden within `[lo, hi]`
  for a machine or target while verification treats the constant universally
  across the declared range ([60-effects-allocation.md](60-effects-allocation.md) §10b).
- **const parameter** — A compile-time integer constant parameter (such as
  `[N: u32]`) on a generic record, refinement, or package template, specialized
  prior to lowering ([20-types.md](20-types.md) §11.0, §12.1).
- **representation** — Concrete memory layout, packing, or ABI realization of a
  semantic type, decoupled from semantic identity so multiple checked
  representations may exist ([45-representations.md](45-representations.md)).

---

## Effects and discipline

- **effect** — A declared `Namespace.Name` operation class (such as
  `Memory.Allocate`, `Thread.Block`, `Os.Syscall`, `Mmio`, or `Io`) naming
  observable runtime behavior checked statically over the call graph
  ([60-effects-allocation.md](60-effects-allocation.md) §1–§2).
- **effect row** — The `effects { ... }` clause attached to a function type or
  record field (for example `(u32) -> u32 effects { }`), bounding the effects
  that indirect calls through that function value may perform
  ([60-effects-allocation.md](60-effects-allocation.md) §2a).
- **`forbids`** — Function clause (`forbids { E, ... }`) statically rejecting
  any transitive call path that performs `E` (`OAK-E0101`), declares `E`
  directly (`OAK-E0102`), or reaches an unannotated extern or unrowed function
  value whose effects are unknown (`OAK-E0103`)
  ([60-effects-allocation.md](60-effects-allocation.md) §2).
- **capability** — An explicit value or port (such as a completion-ring
  storage/IO port, allocator handle, or time source) passed into code to grant
  host or storage interaction instead of ambient global access
  ([75-standard-library.md](75-standard-library.md), [120-io.md](120-io.md)).
- **authority** — Static ownership, borrow exclusivity (`SharedRead` vs.
  `UniqueWrite`), or resource custody (`borrowed`, `borrowed-mut`, `consumed`)
  enforced by the borrow and resource checkers; distinct from effect classes
  and runtime capabilities ([50-borrowing.md](50-borrowing.md) §9).
- **resource** — A non-duplicable handle type with explicit custody,
  consumption, and optional protocol-governed state transitions
  ([50-borrowing.md](50-borrowing.md) §9, [112-protocols.md](112-protocols.md) §5).
- **strict profile** — Build or per-module discipline profile
  (`--profile strict` or `profile strict` in `oak.mod`) that enforces all rules
  of [85-discipline.md](85-discipline.md) and turns warnings into build
  rejections ([85-discipline.md](85-discipline.md) §1).
- **`steady`** — Manifest directive (`steady <package-path> <function>`)
  designating a steady-state entry point that must satisfy realtime /
  no-allocation discipline requirements ([85-discipline.md](85-discipline.md) §4).
- **bounded loop** — A loop whose termination bound is statically evident to
  discipline analysis (for example a monotonic counter checked against a fixed
  or invariant ceiling), required without warning under the strict profile
  ([85-discipline.md](85-discipline.md) §3).
- **tail recursion** — Self- or mutually-recursive calls in tail position whose
  call-graph SCC certificate guarantees statically bounded stack depth and
  which the compiler lowers to constant-stack loops or trampolines
  ([85-discipline.md](85-discipline.md) §2).
- **trampoline** — Compiler-generated state-tagged loop engine lowering a
  mutually tail-recursive cycle of functions into constant stack space without
  relying on downstream C tail-call optimization
  ([85-discipline.md](85-discipline.md) §2).

---

## Modules and tooling

- **module** — A versioned tree of packages rooted at an `oak.mod` manifest;
  the unit of SemVer versioning, dependency resolution, `replace` directives,
  and per-module discipline profiles ([83-modules.md](83-modules.md) §4).
- **package** — A directory of `.oak` files sharing one `package <name>` clause
  and one package scope; the unit of namespacing and import
  ([83-modules.md](83-modules.md) §2).
- **nested module** — An inline sub-package declared inside a source file with
  `module name { ... }`. Note that the keyword `module` here declares an inline
  package rather than a separate `oak.mod` module tree
  ([83-modules.md](83-modules.md) §3.5).
- **`pub`** — Explicit visibility modifier exporting a declaration to
  importers. Unmarked declarations are private; Oak never infers visibility
  from capitalization ([83-modules.md](83-modules.md) §1, §6).
- **`pub(opaque)`** — Explicit visibility modifier exporting a type's name
  while keeping its definition and representation private to its declaring
  package ([83-modules.md](83-modules.md) §1, §6.3,
  [82-package-semver.md](82-package-semver.md) §2).
- **sealed import** — An import constrained by a record-shape signature
  (`{ ... }`) restricting the importing package to only the members and
  abstract types listed in that signature, enabling snapshot-only upgrade
  checks ([83-modules.md](83-modules.md) §1, §3.2,
  [82-package-semver.md](82-package-semver.md) §8).
- **API snapshot** — Deterministic JSON summary of a package or module's
  exported declarations (`oak mod api`), produced by the compiler after
  elaboration for compatibility and SemVer verification
  ([82-package-semver.md](82-package-semver.md) §5–§6).
- **exact-bump rule** — Automatic SemVer rule requiring the declared version
  increment between a published snapshot and a candidate snapshot to match the
  exact change classification (major, minor, or patch) computed from the API
  diff ([82-package-semver.md](82-package-semver.md) §3, §7).
- **overlay** — In-memory map of unsaved file contents supplied via
  `Compilation.WithOverlay` (used by `oak lsp`) so the compiler checks editor
  buffers without writing temporary files to disk
  ([115-tooling.md](115-tooling.md) §5).
- **build cache** — Content-addressed cache of compiled executables and objects
  stored under `$OAKCACHE/build/` ([115-tooling.md](115-tooling.md) §3.1).
- **proof cache** — Persistent cache under `$OAKPROOFCACHE` (default
  `$OAKCACHE/proof/`) storing built solver binaries (`solver/`) and cached
  native verification verdicts (`verdict/`) ([115-tooling.md](115-tooling.md) §3.2).
- **verdict cache** — The `$OAKPROOFCACHE/verdict/` store caching per-body
  native verification verdicts keyed by source, callee dependencies, and
  lowering inputs; bypassed with `--verify-fresh`
  ([115-tooling.md](115-tooling.md) §3.2).

---

## Protocols and laws

- **`protocol`** — Source declaration (`Name: protocol = { ... }`) defining a
  finite control graph, optional `data`/`init` state, guarded transitions with
  effects, and optional `resource` bindings from which executable state-machine
  code, typed test commands, typestate handles, and TLA+ models are derived
  ([112-protocols.md](112-protocols.md) §1).
- **invariant** — A `Bool` state predicate over a protocol's reachable states
  (or an inductive invariant synthesized over transitions) checked by
  `oak prove` and projected as `Invariant_<name>` for model checking
  ([112-protocols.md](112-protocols.md) §4, [125-verification.md](125-verification.md) §2a).
- **guard exclusivity** — Advisory check verifying that multiple transition
  lines for the same action from the same state have pairwise disjoint guards,
  ensuring the executable first-match reading agrees with the nondeterministic
  model-checking relation ([112-protocols.md](112-protocols.md),
  [125-verification.md](125-verification.md) §2a).
- **liveness** — Temporal property asserting that a target state or transition
  must eventually occur along every fair execution trace
  ([112-protocols.md](112-protocols.md) §4, [125-verification.md](125-verification.md) §2b).
- **`eventually`** — Protocol liveness clause (`eventually Target` or
  `eventually From -> To`) evaluated over reachable traces under declared
  weak or strong fairness assumptions ([112-protocols.md](112-protocols.md),
  [125-verification.md](125-verification.md) §2b).
- **law** — Algebraic property declared on a function or operator via
  `laws { associative, commutative, identity(z) }`, enabling checked regrouping
  in `order bounded` blocks and algebraic law verification
  ([10-syntax.md](10-syntax.md) §14a, [55-parallelism.md](55-parallelism.md) §4).
- **`order bounded` / `order tree` / `order left`** — Lexical reduction-order
  blocks governing `reduce.reduce(xs, zero, f)`: `order tree` (the default)
  selects the exact binary-counter tree, `order left` selects the sequential
  left fold, and `order bounded` grants permission to regroup when `f` declares
  `laws { associative }` with proved floating-point error bounds
  ([55-parallelism.md](55-parallelism.md) §4).
- **stability mark** — Compatibility classification (`frozen`, `stabilizing`,
  or `direction`) assigned to each source surface in [STABILITY.md](STABILITY.md).
