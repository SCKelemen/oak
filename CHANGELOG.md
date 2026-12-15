# Changelog

All notable changes to Oak are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and Oak follows [Semantic Versioning](https://semver.org/spec/v2.0.0.html) with
the surface stability commitments defined in
[docs/spec/STABILITY.md](docs/spec/STABILITY.md) and
[docs/RELEASING.md](docs/RELEASING.md).

## [1.0.0]

Oak v1.0.0 establishes the 1.x compatibility baseline. See
[docs/releases/v1.0.0.md](docs/releases/v1.0.0.md) for the full release notes.

### Added

- **Language & type system:**
  - Nominal records, algebraic data types, exhaustive pattern matching,
    monomorphized generic functions, generic ADTs, refinement types, phantom
    types, structural tags, and explicit narrowing conversions (`_trunc_`,
    `_saturating_`, `_checked_`, `_bits_`).
  - Region-indexed borrowed returns, `view_as[U]` / `span_as[U]`, resource
    parameter authority, `via` typestate handles, `Buffer[T, S]` custody,
    effect/forbids clauses, discipline profiles (`default` / `strict`),
    `kernel` declarations, `order` blocks, and measured constants.
  - `protocol` declarations with safety invariants, liveness (`fair` /
    `eventually`), TLA+ projection (`oak protocol --tla`), and refinement
    conformance checking (`oak protocol --conform`).
- **Backends & targets:**
  - C backend with `#line` / DWARF `--debug`, sanitizers (`--sanitize`
    including Oak's `elision` mode), and C header generation (`--header`).
  - Native ARM64 (`darwin/arm64`, `linux/arm64`, `freestanding/arm64`) and
    RISC-V 64 (`linux/riscv64`, `freestanding/riscv64`) lowering, assembler,
    per-body semantic verification, Oak linker (`--link oak`, `--link oak-image`),
    ad-hoc signed `darwin/arm64` Mach-O executables, and `--verified` admission.
  - WASI preview 1 target (`wasip1/wasm32`) via `zig cc` or Clang + wasi-libc
    and execution under Wasmtime (`oak run` and `oak test`).
  - Experimental direct Core WebAssembly backend (`core/wasm32`) with bounded
    byte/type validator and local browser playground.
  - Metal Shading Language emission (`--metal` / `--metal-check`) for kernels.
- **Verification & theorem proving:**
  - `oak prove` with finite enumeration, bit-level solver (`prove/solver`
    written in Oak, including WASI `--solver wasm`), checked SAT/LRAT
    certificates (`--solver sat`), Lean 4 projection and checking (`--lean` /
    `--check`), replayable evidence (`--certify` / `--replay`), inductive
    protocol strengthening (`--synthesize`), and structured JSON output with
    source spans (`--json`).
  - Scalar function `laws` checking in `prove/laws.go` and fail-closed
    quantifier witness budgets in both the Go and Oak solvers.
- **Standard library & networking:**
  - Qualified freestanding and capability packages (`bits`, `bytes`, `bitset`,
    `utf8`, `endian`, `strconv`, `buffer`, `array_list`, `cmp`, `atomic`,
    `stream`, `json`, `time`, `math`, `float`, `hash`, `io`, `host`,
    `testing/*`, and more).
  - High-precision float parsing (Clinger + Eisel-Lemire) and shortest
    formatting (Schubfach) in `stdlib/float.oak`, verified against Lean models.
  - Networking SDK (`net/http`, `net/grpc`, `net/tcp`, `net/udp`, `net/quic`,
    and `httptest`/`grpctest`/`nettest`) plus `oakcurl`.
- **Developer tooling & IDE:**
  - Unified `oak` CLI (`build`, `run`, `install`, `vet`, `test`, `prove`,
    `protocol`, `list`, `doc`, `fmt`, `env`, `version`, `clean`,
    `autocomplete`, `repl`, `lsp`, and 15 `oak mod` subcommands).
  - Full-featured LSP server (`oak lsp --stdio`) with typed hover and doc
    comments, cross-package/field/variant go-to-definition, references,
    signature help, context-aware completion, nested document symbols, semantic
    tokens, formatting, proof CodeLens (`oak.proveFile` / `oak.proveTheorem`),
    unopened workspace diagnostics, and watched-file synchronization.
  - Hardened VS Code extension (`editors/vscode/`) with TextMate grammars for
    `.oak`, `oak.mod`, and `.oak.asm`, workspace-trust settings, and editor
    setup guide (`docs/editors.md`).
- **Documentation:**
  - Compiled 12-chapter [Tour of Oak](docs/tour/README.md) with automated
    compile/run/prove test gate.
  - [Proving with Oak](docs/proving/README.md) guide with live-proved theorem
    gate.
  - [Installation guide](docs/install.md), [CLI manual](docs/cli/README.md)
    with command/flag drift gate, [Glossary](docs/spec/GLOSSARY.md), and
    [Contributing guide](CONTRIBUTING.md).

### Changed

- **Module snapshots & compatibility:** API snapshots (`oak mod api` / `diff` /
  `bump` / `compat`) now record full struct layouts, effects/forbids clauses,
  refinements, tags, protocols, theorems, measured ranges, and scalar `laws`;
  `oak mod download` fails closed on unpinned requirements and verifies
  transitive dependencies first; `oak mod pack` rejects unresolved `replace`
  directives.
- **CLI library builds & discovery:** `oak build ./...` checks library packages
  without failing on missing `main`; `oak list std` and `oak doc <stdlib>` work
  from any working directory; `oak fmt` verifies canonical-whitespace parse
  preservation before writing.
- **Networking effects:** `stdlib/net` and `httptest`/`grpctest`/`nettest`
  `extern` declarations declare honest host effects instead of pure signatures.

### Fixed

- Hardened borrow-checker global/aggregate resource retention, recursive type
  and generic bound checking, declaration ordering, diverging function bodies,
  discipline and effect soundness, byte-pack wrapping, direct self-tail-call
  lowering at `--opt 0`, ADT C emission, 32-bit default `int` consistency,
  atomic `normalize` failure handling, and gRPC EOF status isolation.
- Hardened LSP server lifecycle with panic recovery, FIFO/device/size guards,
  clean model eviction on `didClose`, layout-aware parsing, and multi-file
  `OAK-M0105` diagnostics with related information.
- Fixed WASI linking fail-closed checks and Clang/GNU/Zig cross-compiler flag
  selection.

### Performance

- Added a fail-closed front-end build cache (`buildcache/frontend.go`) yielding
  large speedups on warm builds (62x faster warm `import(std)` builds; ~20 ms
  warm `import("host")` hello-world builds).
- Added compositional native call-chain validation summaries and Merkle
  verdict-cache keys (>100x–400x faster on deep native call chains).
- Eliminated quadratic compiler passes in `discipline.InlineHelperShape`,
  reverse-indexed inlining, and `codegen/sequence.go` (2.1x–5.6x faster on
  8,000-function modules).
- Replaced `stdlib/float.oak` parsing and formatting with Clinger +
  Eisel-Lemire + Schubfach (21x–3,698x faster) and added Two-Way search and
  ASCII fast paths in text/normalization routines.

### Migration notes

- Prefer qualified standard library imports (`import("bytes")`,
  `import("utf8")`, `import("time")`, `import("host")`) over the flat
  `import(std)` bootstrap compatibility surface.
- Single-dash long CLI flags (`-target`, `-emit-c`) are rejected with exit code
  `2`; always use double-dash forms (`--target`, `--emit-c`).
- `oak mod download` requires digest-pinned entries in `oak.mod`; unpinned
  requirements are refused.
- In Oak's current C/native data model, `int` and `uint` are 32-bit even on
  64-bit targets; use `i64`/`u64` for 64-bit integers and `ptr`/`uptr` for
  pointer-width values.
