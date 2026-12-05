# Stability marks

The specification branch moves at roughly a hundred commits a day. That is
the language being built, not the language being unstable — but a project
choosing Oak for a multi-year system needs to know which surfaces it may
build on today and which are still being designed. This document marks
each source-level surface, and states what a mark commits the project to.
STATUS.md tracks *what exists*; this document tracks *what will stay*.

## The three marks

| Mark | Commitment |
| --- | --- |
| **frozen** | The surface changes only with a migration note in `CHANGELOG.md` (and in the owning spec file when appropriate), and never within a minor version of a module that depends on it. Programs written against it keep compiling. |
| **stabilizing** | The shape is settled; details (spelling of a keyword, a diagnostic code, a bound) may still move. Changes are announced in `CHANGELOG.md` and the owning spec file, and existing programs are migrated in the same change. |
| **direction** | Specified as intent only, or implemented as a first increment whose surface is expected to change. Build against it knowingly. |

A mark applies to a source surface — what a program can write — not to the
compiler's internals, which move freely.

## Marks by surface

| Surface | Spec | Mark | Notes |
| --- | --- | --- | --- |
| Declaration shape `name: (params): T = body`, block bodies, `pub`, `pub(opaque)` | `10-syntax.md` §3, `83-modules.md` §6 | frozen | |
| `?` conditionals and match expressions; no `if`/`else` | `10-syntax.md` §3a, `30-adts-patterns.md` | frozen | |
| Fixed-width integers: total wrapping `+ - * / %`, explicit narrowing (`_trunc_`, `_saturating_`, `_checked_`, `_bits_`), one-signedness comparisons | `20-types.md` §11.1 | frozen | checked/trapping arithmetic forms (`#110`) join as stabilizing when merged |
| Records and structs, layout introspection, `static_assert` | `40-records.md` | frozen | |
| Sum types, generic ADTs, monomorphized generic functions | `30-adts-patterns.md`, `20-types.md` §11.2 | frozen | |
| Views and spans, lexical v1 lifetimes, `view(&x)`/`span(&x)`, call-local exclusivity | `50-borrowing.md` §1–§7 | frozen | |
| Region-indexed borrowed returns | `50-borrowing.md` §8c | stabilizing | first increment landed 2026-09-10 |
| Modules: `package`, `import`, `oak.mod`, semver at module granularity, per-module profiles | `83-modules.md`, `82-package-semver.md`, `85-discipline.md` §1 | stabilizing | qualified stdlib package views are new |
| Strings and UTF-8 validity | `70-strings.md` | frozen | |
| Standard-library architecture: package layers, explicit storage/effects, public contract, proof-directed optimization | `75-standard-library.md` | stabilizing | The exact v1 package cut and `Option` to `Optional` migration are direction |
| Qualified `bits`: counting, rotation, reversal, powers of two, and multiword arithmetic at explicit `u8`..`u64` widths | `74-bits.md` | stabilizing | Total import-free definitions with no flat `import(std)` spelling; a `umulh` realization of the 64-bit product and native-lane idiom selection are direction |
| Qualified `bytes`: ranges, copying/movement, equality, ordering, and search | `76-bytes.md` | stabilizing | Implemented as a freestanding allocation-free package; the `bytes_*` flat compatibility names and `Option` spelling are direction |
| Qualified `bitset`: `storage_bytes`, `contains`, `set`, `count_ones`, `Error` | `77-bitset.md` | stabilizing | Implemented as a freestanding allocation-free package; `BitSetError` and the `bitset_*` flat compatibility names are direction |
| Qualified `utf8`: scalar values, widths, counting, first ill-formed byte, and the vector validator | `72-utf8.md` | stabilizing | Scalar reference operations and the proved vector validator; `decode`/`encode` have not moved from `strings` (`72-utf8.md` §5) and the `utf8_pkg_*` flat names are direction |
| Qualified `endian`: concrete `u16`/`u32`/`u64` reads and writes in both byte orders | `78-endian.md` | stabilizing | Scalar freestanding implementation; target load/store refinements and the `bytes_read/write_*` flat names are direction |
| Qualified `strconv`: explicit-width integer formatting, parsing, and scanning in decimal, hexadecimal, and binary | `73-strconv.md` | stabilizing | Freestanding implementation depending on the core only; the package name, fixed-width padded forms, and the `strconv_*` flat compatibility names are direction |
| Qualified `buffer`: contiguous byte queue cursor and value-state builder | `79-buffer.md` | stabilizing | Implemented without allocation over caller storage, including region-indexed read-only views; the flat compatibility names are direction |
| Qualified `atomic`: the builtin namespace, `fetch_sub`/`fetch_and`/`fetch_or`/`fetch_xor`, and fetch-max/fetch-min compositions | `89-atomic.md` | stabilizing | The namespace is the builtins of `65-machine-memory.md`; a located admission diagnostic, weak compare-exchange, pointer carriers, a spin hint, and padded cells are direction |
| Qualified `array_list`: bounded generic vectors over caller storage | `81-array-list.md` | stabilizing | Implemented without allocation; resource-valued elements, owning/growing elevations, and the flat compatibility names are direction |
| Core `Ordering` and qualified `cmp`: three-way comparison, `min`/`max`/`clamp`, the `Ordering` algebra, total and partial float orders | `84-cmp.md` | stabilizing | Freestanding and total; integer templates reject float operands through a literal binding until the language has a named integer constraint; branch-free three-way comparison in the native backend is direction |
| Derived declarations (`derive.equal/hash/compare/format`) | `83-modules.md` §6.6 | stabilizing | |
| CLI (`oak build`, `run`, `test`, `vet`, `prove`, `fmt`, `mod`, caches, exit codes) | `115-tooling.md` §1–§4 | stabilizing | subcommand shapes, caches, and exit status contracts |
| `import(testing)` testing library, assertions, and generator/simulation hooks | `110-testing.md` | stabilizing | bootstrap testing prelude alongside `oak test` |
| `oak lsp` language server and editor support (`editors/vscode`) | `115-tooling.md` §5 | stabilizing | stdio JSON-RPC server with overlay compilation; cross-package go-to-definition is direction |
| Data model and emitted C dialect (LP64/ILP32 targets, C99/C11) | `90-backend.md` §2a–§2b | stabilizing | target widths for machine-sized integers and generated C dialect |
| Typed test commands (`derive.test_generate/encode/decode`), `oak test` flags, artifact and campaign formats | `110-testing.md` | stabilizing | artifact schema is versioned; the runner rejects other versions |
| Simulated storage, crashes, scheduling adapters (`SimDisk`, `SimProcess`, `SimSched`) | `110-testing.md` | stabilizing | landed 2026-09-10 |
| Effect clauses `effects { }` / `forbids { }`, effect rows on function types and record fields | `60-effects-allocation.md` §2, §2a | stabilizing | v1 surface; parameterized effects are direction |
| Protocol declarations `Name: protocol = { ... }`, record payloads, array and record data, quantifier forms, `fair`/`eventually`, invariant theorems | `112-protocols.md` | stabilizing | the TLA+ projection, `--conform`, and the TLC refinement fallback are tools over it |
| Discipline profiles (`default`/`strict`), safe recursion, bounded loops, located assertions | `85-discipline.md` | stabilizing | |
| C FFI: `c.extern`, scalar and span boundaries, generated headers | `92-ffi.md` | stabilizing | |
| Portable SIMD (`simd.*` 128-bit unsigned, `F32x4`/`F64x2`), `arm64` library | `93-simd.md` | stabilizing | wider, signed, and x86-64 vectors are direction (`#111`) |
| Assembler units and the AArch64 surfaces | `94-assembler.md`, `95`–`101` | stabilizing | verification-driven; instruction coverage grows |
| Attributes other than the clauses above (layout `struct(packed)`, section names) | `40-records.md` §6b, `65-machine-memory.md` | stabilizing | no general attribute syntax exists; none is planned before the effect and protocol clauses settle |
| Typestate-indexed handles, `via` parameter modes, `Buffer[T, S]` custody and Buffer fields in records | `112-protocols.md` §5a, `92-ffi.md` §2.8 | stabilizing | landed 2026-09-12 |
| Parameterized effects | `60-effects-allocation.md` | direction | |
| Kernels (`kernel` declarations, launch descriptors, `reduce.group_tree`), the `tensor` and `reduce` packages | `56-kernels.md`, `55-parallelism.md` §4 | stabilizing | the Metal emitter's subset grows; the descriptor line is versioned by its shape; a host asks for a kernel by the name the descriptor gives it, and the identifiers of the emitted text are the emitter's own and no interface (`56-kernels.md` §5) |
| `order tree \| left \| bounded { }` blocks and `reduce.reduce` | `55-parallelism.md` §4 | direction | first increment 2026-09-12; `any` became `bounded` and laws reached plain functions 2026-09-13 |
| Measured constants (`(measured: lo, hi)`) | `60-effects-allocation.md` §10b | direction | first increment 2026-09-13; the hook's name and the environment spelling are the surface |
| `view_as[U]` / `span_as[U]` scalar views of record views | `50-borrowing.md` §8d | stabilizing | |
| `Launch` test targets and `test_launch` | `110-testing.md` | direction | first increment 2026-09-12; the sidecar format is the runner's own |
| Standard test properties (`testing/laws`, `testing/consistency`) | `111-test-properties.md` | direction | first increment 2026-11-29; the consistency checkers share `testing/simulation`'s `Op` and `History` |
| IO port: caller-owned completion rings, `open`/`close`/`pread`/`pwrite`/`fsync`/`fdatasync`/`fsyncdir`, `replace io => iosim\|ionative` | `120-io.md` §8 increments 2–3 | stabilizing | `#106`; `iosim` and the portable `ionative` landed 2026-09-11 with `Oak.IoPort`; the ring shape is fixed by the io_uring increment to come |
| Qualified `stream`: byte-stream transfers, in-memory reader and writer, `read_limited`, `read_full`/`write_all`, progress and copy machines, `copy`/`copy_run` | `122-stream.md` | direction | First increment (2026-11-29): the status set, the in-memory state as one `u32`, and the helper spellings may change; the copy driver uses fixed caller storage. Callbacks can capture borrowed plain-data records (§5) |
| IO surface beyond the port (io_uring realization, registered buffers, sockets) | `120-io.md` §8 increment 4 | direction | `#106`; designed, no realization yet |
| Floating point beyond `f32`/`f64` arithmetic and the two float vectors | `20-types.md` §11.3 | stabilizing | |

## How marks change

A surface moves from direction to stabilizing when its spec section is
normative and an implementation exists; from stabilizing to frozen when it
has been used by a second project (the OS and the database count) for a
release without a change to its shape. A frozen surface is unfrozen only by
a `CHANGELOG.md` entry that says why and what the migration is. Marks are
reviewed whenever STATUS.md gains a row.
