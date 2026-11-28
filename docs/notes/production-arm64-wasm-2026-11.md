# Production readiness: darwin/arm64, linux/arm64 and Wasm

Opened 2026-11-28. This note sets the bar Oak must meet to be called
production ready on three targets, records where each target stands, and
orders the work. It complements [STATUS](../spec/STATUS.md) (what exists),
[STABILITY](../spec/STABILITY.md) (what will stay) and the
[target matrix](../targets.md); the Wasm-specific milestones stay in the
[Wasm/WASI/browser roadmap](wasm-wasi-browser-2026-09.md).

The three targets are darwin/arm64 and linux/arm64 native executables, and
WebAssembly: WASI preview 1 command modules for servers and CLIs, and core
modules for embedding. amd64, RV64, the freestanding boards and the Component
Model are out of scope for this bar; they keep their current status.

## The bar

A target is production ready when every gate below holds for it.

| Gate | Requirement |
| --- | --- |
| G1 Target CI | Tests run on the target's own hardware or engine on every push to `specification`, and a test gated to that target cannot pass by skipping there. |
| G2 Agreement | The lane matrix (`tools/lanes`) runs in CI, and every lane that runs a corpus program agrees with the C reference lane. |
| G3 Known failures | Every known failure or excluded test is listed with its reason (`tools/hosttests`), and the list is empty for a release. |
| G4 Releases | Semver tags, release notes, and checksummed `oak` binaries for darwin/arm64 and linux/arm64 built from the tag; `oak version` reports the tag. |
| G5 Compatibility | A written policy covering the frozen language surfaces, the CLI, the standard library API and the `oak.mod` format; each release records its promotions and breaking changes, with a migration note for every breaking change ([STABILITY](../spec/STABILITY.md) §"The three marks"). |
| G6 Hosted runtime | What a CLI or service needs: arguments, environment, exit status, stdio, files, clocks, randomness, and memory beyond caller buffers, on all three targets (through WASI preview 1 on Wasm). |
| G7 Standard library | A frozen, documented v1 package cut ([75-standard-library](../spec/75-standard-library.md)). |
| G8 Diagnostics and tooling | Stable codes for parser, type and effect diagnostics; DWARF line tables for native executables; the language server's basic features ([115-tooling](../spec/115-tooling.md) §4). |
| G9 Performance | Benchmarks on target hardware with regression thresholds in CI. |

The verified native profile is Oak's distinguishing evidence, not a gate:
production means the default build is correct, tested and supported on the
target. Verified-profile coverage keeps growing on its own track
([94-assembler](../spec/94-assembler.md) §9).

## Where each target stands (2026-11-28)

| Target | Backends | CI on the target | Largest gaps |
| --- | --- | --- | --- |
| darwin/arm64 | C through the host compiler; native AArch64 with C fallback; Oak-linked Mach-O executables (#805) | None until `arm64-hosts.yml`; the checkpoint example is qualified on `macos-15` (`checkpoint.yml`) | G1, G4–G9 |
| linux/arm64 | C; native AArch64; Oak-linked static ELF | One `ubuntu-24.04-arm` job runs three tests; other ARM64 coverage is QEMU on x86-64 | G1, G4–G9 |
| Wasm | Direct core/wasm32 emitter (scalar profile v2, 46 of 80 corpus programs, no linear memory); C backend compiled to wasm32-wasi by Zig (the solver and the checkpoint example) | Node runs the direct emitter's modules; Wasmtime and Node run the WASI builds | WASI is not a registered target; no linear memory in the direct emitter; G4–G9 |

## Work, in order

| # | Workstream | First deliverable | Gates | State |
| --- | --- | --- | --- | --- |
| P0 | Test on the targets | `arm64-hosts.yml` runs every host-gated test on `ubuntu-24.04-arm` and `macos-15`, failing on a skip where the gates hold; the BLAKE3 update proof runs on both hosts, and the native self-hosted solver build remains excluded | G1, G3 | In progress |
| P1 | Release engineering | Version from build information; a release workflow that builds and checksums darwin/arm64 and linux/arm64 binaries on a tag; release notes; the first 0.x tag | G4, G5 | Open |
| P2 | WASI as a target | Register `wasip1/wasm32` through the C backend and a wasi-libc toolchain, and run the end-to-end corpus under Wasmtime and Node in CI; `checkpoint.yml` and `tools/solver-wasi` show the path works | G1, G2, G6 | In progress: the target, `oak run` through Wasmtime, the `wasip1` lane and the `WASI preview 1 target` CI job |
| P3 | Linear memory in the direct emitter | Roadmap W3: arrays, spans and strings, the cause of 21 of the 34 remaining refusals | G2 | Open |
| P4 | Hosted runtime | An allocator over OS pages (`mmap`, `memory.grow`); arguments, environment and process exit; clocks; randomness ([120-io](../spec/120-io.md)) | G6 | In progress: `hostinput` reads arguments, environment and standard input on every hosted target and WASI; the allocator and entropy remain |
| P5 | Standard library v1 | The package cut and the `Option` to `Optional` migration; API documentation | G7 | Open |
| P6 | Frontend soundness | The type-system audit items T1–T6 ([audit](../type-system-v1-audit.md)); parser and type checker fuzzing in CI | G3 | Open |
| P7 | Diagnostics and tooling | Stable codes, DWARF line tables, language server completion | G8 | Open |
| P8 | Performance gates | An arm64 benchmark job with thresholds | G9 | Open |

P0 comes first because no other gate can be checked without it. P1 starts the
compatibility clock: STABILITY.md requires a surface to survive a release
before it is frozen, and no release exists yet. P2 is the shortest path to
production Wasm because it reuses the C backend that already runs the solver
and the checkpoint example under WASI; P3 replaces it with the direct emitter
as linear memory lands.

Update the State column as work lands, with the commit or PR that moved it.
